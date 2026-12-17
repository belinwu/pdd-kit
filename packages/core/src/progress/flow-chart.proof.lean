import «flow-chart.def»
import «flow-chart.spec»

set_option velvet.semantics.termination "total"

open FlowChart

prove_correct noPart by
  velvet_vcgen [noPart] with (expose_names; try finish)
  all_goals (simp [Pure.noPart])

prove_correct rowEnd by
  velvet_vcgen [rowEnd] with (expose_names; try finish)
  all_goals (rw [Pure.rowEnd])

prove_correct orderedFrom by
  velvet_vcgen [orderedFrom] with (expose_names; try finish)

prove_correct ordered by
  velvet_vcgen [ordered] with (expose_names; try finish)

prove_correct samePart by
  velvet_vcgen [samePart] with (expose_names; try finish)

prove_correct pairedFrom by
  velvet_vcgen [pairedFrom] with (expose_names; try finish)

prove_correct paired by
  velvet_vcgen [paired] with (expose_names; try finish)

prove_correct wellRow by
  velvet_vcgen [wellRow] with (expose_names; try finish)

prove_correct partAt by
  velvet_vcgen [partAt] with (expose_names; try finish)

prove_correct rowAt by
  velvet_vcgen [rowAt] with (expose_names; try finish)

prove_correct quietFrom by
  velvet_vcgen [quietFrom] with (expose_names; try finish)

prove_correct showsFrom by
  velvet_vcgen [showsFrom] with (expose_names; try finish)

prove_correct halfLength by
  velvet_vcgen [halfLength] with (expose_names; try finish)

prove_correct markText by
  velvet_vcgen [markText] with (expose_names; try finish)

prove_correct isStatus by
  velvet_vcgen [isStatus] with (expose_names; try finish)

prove_correct shortName by
  velvet_vcgen [shortName] with (expose_names; try finish)

prove_correct isQuestion by
  velvet_vcgen [isQuestion] with (expose_names; try finish)
  all_goals (simp [Pure.isQuestion])

prove_correct boxName by
  velvet_vcgen [boxName] with (expose_names; try finish)

prove_correct boxLength by
  velvet_vcgen [boxLength] with (expose_names; try finish)
  all_goals
    intro h
    unfold Pure.isStatus at h
    simp only [decide_eq_true_eq] at h
    unfold Pure.boxLength Pure.markText
    rcases h with h | h | h | h <;> simp [h] <;> cases ascii <;> simp <;> iom

prove_correct jumpWord by
  velvet_vcgen [jumpWord] with (expose_names; try finish)

prove_correct jumpLabelLength by
  velvet_vcgen [jumpLabelLength] with (expose_names; try finish)
  all_goals (unfold Pure.jumpLabelLength Pure.jumpWord; split_ifs <;> simp_all <;> iom)

prove_correct foldWords by
  velvet_vcgen [foldWords] with (expose_names; try finish)

prove_correct repairWords by
  velvet_vcgen [repairWords] with (expose_names; try finish)
  all_goals (unfold Pure.repairWords; split_ifs <;> simp_all)

prove_correct armAt by
  velvet_vcgen [armAt] with (expose_names; try finish)
  all_goals (unfold Pure.armAt)
  all_goals first
    | rfl
    | (have := armColumn_spec axis right (if (" " ++ Pure.repairWords repairs ++ " ").length > 11 then (" " ++ Pure.repairWords repairs ++ " ").length else 11)
       generalize (" " ++ Pure.repairWords repairs ++ " ").length = L at *
       split_ifs at * <;> iom)

prove_correct put by
  velvet_vcgen [put] with (expose_names; try finish)
  all_goals first
    | rfl
    | (simp only [put_size, put_get_last, put_rowEnd]; done)
    | (intro k hk _; exact put_get_lt _ _ _ _ _ _ k hk)
    | (intro h; exact put_ordered _ _ _ _ _ _ h require_1 require_2)

prove_correct put2 by
  velvet_vcgen [put2] with (expose_names; try finish)
  all_goals first
    | rfl
    | (simp only [put2_u, put2_a, put_size, put_get_last, put_rowEnd]; done)
    | (intro k hk _; simp only [put2_u, put2_a]; exact put_get_lt _ _ _ _ _ _ k hk)
    | (simp only [put2_u, put2_a, put_get_last]; simp; done)
    | (intro h; exact wellRow_put2 _ _ _ _ _ _ _ _ h require_1 require_2 require_3 require_4 require_5)

prove_correct word2 by
  velvet_vcgen [word2] with (expose_names; try finish)
  all_goals (rw [word2_eq])
  all_goals first
    | rfl
    | (simp only [put2_u, put2_a, put_size, put_get_last, put_rowEnd]; done)
    | (intro k hk _; simp only [put2_u, put2_a]; exact put_get_lt _ _ _ _ _ _ k hk)
    | (simp only [put2_u, put2_a, put_get_last]; simp; done)
    | (exact wellRow_put2 _ _ _ _ _ _ _ _ require_1 (le_refl _) (rowEnd_nonneg _ (wellRow_ordered_u _ require_1)) (le_refl _) (rowEnd_nonneg _ (wellRow_ordered_a _ require_1)) (Or.inr rfl))

prove_correct symbol2 by
  velvet_vcgen [symbol2] with (expose_names; try finish)
  all_goals (rw [symbol2_eq])
  all_goals first
    | rfl
    | (simp only [put2_u, put2_a, put_size, put_get_last, put_rowEnd]; done)
    | (intro k hk _; simp only [put2_u, put2_a]; exact put_get_lt _ _ _ _ _ _ k hk)
    | (simp only [put2_u, put2_a, put_get_last]; simp; done)
    | (exact wellRow_put2 _ _ _ _ _ _ _ _ require_1 (le_refl _) (rowEnd_nonneg _ (wellRow_ordered_u _ require_1)) (le_refl _) (rowEnd_nonneg _ (wellRow_ordered_a _ require_1)) (Or.inl rfl))

prove_correct emptyRow by
  velvet_vcgen [emptyRow] with (expose_names; try finish)
  all_goals (simp [Pure.emptyRow])
  all_goals (exact wellRow_empty)

prove_correct isControl by
  velvet_vcgen [isControl] with (expose_names; try finish)

prove_correct cleanText by
  velvet_vcgen [cleanText] with (expose_names; try finish)
  all_goals (try simp only [← natCast_form] at *)
  all_goals first
    | (simp; done)
    | omega
    | (rw [String.length_append, slice_one_len text k (by omega)]; omega)
    | (intro q hq
       simp only [String.length_append] at hq
       have h1 := slice_one_len text k (by omega)
       by_cases hql : q < out.length
       · rw [slice_append_left _ _ q hql]; exact invariant_3 q hql
       · have : q = out.length := by iom
         subst this
         rw [slice_append_last _ _ h1]
         unfold Pure.isControl
         simp at if_cond ⊢
         refine ⟨if_cond.1, fun hle => ?_⟩
         rcases if_cond.2 with h | h
         · exact absurd h hle
         · exact h)

prove_correct trimmed by
  velvet_vcgen [trimmed] with (expose_names; try finish)
  all_goals (have := slice_length_le text 0 n; omega)

prove_correct glyph by
  velvet_vcgen [glyph] with (expose_names; try finish)
  all_goals (intro h; subst h; simp [Pure.glyph])

prove_correct repeated by
  velvet_vcgen [repeated] with (expose_names; try finish)
  all_goals (intros; simp_all [String.length_append]; try omega)

prove_correct line by
  velvet_vcgen [line] with (expose_names; try finish)
  all_goals (intro h; cases solid <;> cases ascii <;> simp_all)

prove_correct exitWords by
  velvet_vcgen [exitWords] with (expose_names; try finish)
  all_goals (unfold Pure.exitWords; split_ifs <;> simp_all)

prove_correct nameTone by
  velvet_vcgen [nameTone] with (expose_names; try finish)
  all_goals (unfold Pure.nameTone; split_ifs <;> simp_all)

prove_correct narrowMark by
  velvet_vcgen [narrowMark] with (expose_names; try finish)
  all_goals (unfold Pure.narrowMark; split_ifs <;> simp_all)

prove_correct shortestName by
  velvet_vcgen [shortestName] with (expose_names; try finish)
  all_goals
    intro h0 h8
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp [Pure.shortestName, Pure.shortName] <;> decide

prove_correct nameOf by
  velvet_vcgen [nameOf] with (expose_names; try finish)
  all_goals (unfold Pure.nameOf Pure.boxName; rw [milestoneShortName_spec]; unfold Pure.shortName; simp [Pure.isQuestion])

prove_correct markOf by
  velvet_vcgen [markOf] with (expose_names; try finish)
  all_goals
    unfold Pure.isStatus at require_1
    simp only [decide_eq_true_eq] at require_1
    unfold Pure.markOf Pure.markText
    have hs := statusMarkOf_spec status ascii
    rcases require_1 with h | h | h | h <;> simp_all

prove_correct stoppedIn by
  velvet_vcgen [stoppedIn] with (expose_names; try finish)
  all_goals (simp [Pure.stoppedIn])

prove_correct boxPicked by
  velvet_vcgen [boxPicked] with (expose_names; try finish)
  all_goals (simp [Pure.boxPicked])

set_option maxHeartbeats 1000000 in
prove_correct putBox by
  velvet_vcgen [putBox] with (expose_names; try finish)
  all_goals (try simp only [← natCast_form] at *)
  all_goals (try simp only [*] at ⊢)
  all_goals (have hst : b.status ≠ "selected" := by (unfold Pure.isStatus at require_6; simp only [decide_eq_true_eq] at require_6; rcases require_6 with h | h | h | h <;> (rw [h]; decide)))
  all_goals first
    | (simp only [withPart_size]; done)
    | (rw [partAt_get _ _ (by omega) (by simp only [withPart_size]; omega)]; dig; done)
    | (intro k hk _; dig; done)
    | (simp only [withPart_rowEnd, Pure.boxLength]; split_ifs <;> simp <;> iom)
    | (rw [partAt_get _ _ (by omega) (by simp only [withPart_size]; omega)]
       dig
       (try simp only [withPart_rowEnd])
       (try split_ifs) <;> simp [Pure.withPart, hst, Pure.noPart])
    | (intro k h1 h2 h3
       simp only [withPart_size] at h2
       have hk : k = row.u.size ∨ k = row.u.size + 1 ∨ k = row.u.size + 2 ∨ k = row.u.size + 3 ∨ k = row.u.size + 4 := by omega
       rcases hk with hk | hk | hk | hk | hk <;> subst hk <;> (try omega) <;> dig <;> (try simp only [withPart_rowEnd]) <;> (try split_ifs) <;> simp [Pure.withPart, hst, Pure.noPart])

prove_correct bareBox by
  velvet_vcgen [bareBox] with (expose_names; try finish)

prove_correct stageTag by
  velvet_vcgen [stageTag] with (expose_names; try finish)

prove_correct textFrom by
  velvet_vcgen [textFrom] with (expose_names; try finish)

prove_correct noteText by
  velvet_vcgen [noteText] with (expose_names; try finish)

prove_correct putNote by
  velvet_vcgen [putNote] with (expose_names; try finish)

prove_correct putStamp by
  velvet_vcgen [putStamp] with (expose_names; try finish)

prove_correct jumpLabel by
  velvet_vcgen [jumpLabel] with (expose_names; try finish)

prove_correct foldLabel by
  velvet_vcgen [foldLabel] with (expose_names; try finish)

prove_correct putPiece by
  velvet_vcgen [putPiece] with (expose_names; try finish)

prove_correct widestLabel by
  velvet_vcgen [widestLabel] with (expose_names; try finish)

prove_correct widestBox by
  velvet_vcgen [widestBox] with (expose_names; try finish)

prove_correct railsFit by
  velvet_vcgen [railsFit] with (expose_names; try finish)

prove_correct railsOf by
  velvet_vcgen [railsOf] with (expose_names; try finish)

prove_correct hasRail by
  velvet_vcgen [hasRail] with (expose_names; try finish)
  all_goals (simp [Pure.hasRail])

prove_correct railPasses by
  velvet_vcgen [railPasses] with (expose_names; try finish)
  all_goals (simp [Pure.railPasses, Pure.hasRail, and_assoc])

prove_correct belowAt by
  velvet_vcgen [belowAt] with (expose_names; try finish)
  all_goals (simp [Pure.belowAt])

prove_correct railAt by
  velvet_vcgen [railAt] with (expose_names; try finish)
  all_goals (simp [Pure.railAt, Pure.belowAt])

prove_correct railsGrow by
  velvet_vcgen [railsGrow] with (expose_names; try finish)

prove_correct putRails by
  velvet_vcgen [putRails] with (expose_names; try finish)

prove_correct geometryFits by
  velvet_vcgen [geometryFits] with (expose_names; try finish)

prove_correct halfOf by
  velvet_vcgen [halfOf] with (expose_names; try finish)
  all_goals
    have hb := halfLength_bounds len.toNat len rfl (by omega)
    iom

prove_correct geometryOf by
  velvet_vcgen [geometryOf] with (expose_names; try finish)

prove_correct boxStart by
  velvet_vcgen [boxStart] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.boxStart]; done)
    | (simp only [Pure.boxStart]; have := boxLeft_spec axis len half free ⟨require_1, require_2⟩; omega)

prove_correct arrowRun by
  velvet_vcgen [arrowRun] with (expose_names; try finish)
  all_goals (simp only [Pure.arrowRun]; have := arrowLength_spec rail left require_1; omega)

prove_correct fillRun by
  velvet_vcgen [fillRun] with (expose_names; try finish)
  all_goals (simp only [Pure.fillRun]; have := jumpFill_spec axis free labelLen require_1; omega)

prove_correct shapeChoice by
  velvet_vcgen [shapeChoice] with (expose_names; try finish)
  all_goals (simp only [Pure.shapeChoice]; have := shapeIndex_spec width lengths asciiLengths ⟨require_1, require_2⟩; iom)

prove_correct acrossText by
  velvet_vcgen [acrossText] with (expose_names; try finish)

prove_correct boxLeftAt by
  velvet_vcgen [boxLeftAt] with (expose_names; try finish)

prove_correct armOf by
  velvet_vcgen [armOf] with (expose_names; try finish)
  all_goals (simp [Pure.armOf])

prove_correct columnsFit by
  velvet_vcgen [columnsFit] with (expose_names; try finish)

prove_correct boxClear by
  velvet_vcgen [boxClear] with (expose_names; try finish)

prove_correct boxFits by
  velvet_vcgen [boxFits] with (expose_names; try finish)

prove_correct headRow by
  velvet_vcgen [headRow] with (expose_names; try finish)

prove_correct putArm by
  velvet_vcgen [putArm] with (expose_names; try finish)

prove_correct foldRow by
  velvet_vcgen [foldRow] with (expose_names; try finish)

prove_correct jumpFits by
  velvet_vcgen [jumpFits] with (expose_names; try finish)

prove_correct jumpRow by
  velvet_vcgen [jumpRow] with (expose_names; try finish)

prove_correct stopOne by
  velvet_vcgen [stopOne] with (expose_names; try finish)

prove_correct stopRows by
  velvet_vcgen [stopRows] with (expose_names; try finish)

prove_correct spineRow by
  velvet_vcgen [spineRow] with (expose_names; try finish)

prove_correct foldPicked by
  velvet_vcgen [foldPicked] with (expose_names; try finish)

prove_correct jumpPicked by
  velvet_vcgen [jumpPicked] with (expose_names; try finish)

prove_correct pickedIn by
  velvet_vcgen [pickedIn] with (expose_names; try finish)

prove_correct jumpOk by
  velvet_vcgen [jumpOk] with (expose_names; try finish)

prove_correct wideSection by
  velvet_vcgen [wideSection] with (expose_names; try finish)

prove_correct jumpsBefore by
  velvet_vcgen [jumpsBefore] with (expose_names; try finish)

prove_correct leadAndWords by
  velvet_vcgen [leadAndWords] with (expose_names; try finish)

prove_correct jumpShapes by
  velvet_vcgen [jumpShapes] with (expose_names; try finish)

prove_correct shortestNameOf by
  velvet_vcgen [shortestNameOf] with (expose_names; try finish)

prove_correct foldShapes by
  velvet_vcgen [foldShapes] with (expose_names; try finish)

prove_correct repairShapes by
  velvet_vcgen [repairShapes] with (expose_names; try finish)

prove_correct stopShapes by
  velvet_vcgen [stopShapes] with (expose_names; try finish)

prove_correct narrowSection by
  velvet_vcgen [narrowSection] with (expose_names; try finish)

prove_correct lengthsOf by
  velvet_vcgen [lengthsOf] with (expose_names; try finish)

prove_correct lengthsOfRows by
  velvet_vcgen [lengthsOfRows] with (expose_names; try finish)

prove_correct showsSelection by
  velvet_vcgen [showsSelection] with (expose_names; try finish)

prove_correct cutRow by
  velvet_vcgen [cutRow] with (expose_names; try finish)

prove_correct shapeAt by
  velvet_vcgen [shapeAt] with (expose_names; try finish)

prove_correct railsOfJumps by
  velvet_vcgen [railsOfJumps] with (expose_names; try finish)

prove_correct wideChart by
  velvet_vcgen [wideChart] with (expose_names; try finish)

prove_correct narrowChart by
  velvet_vcgen [narrowChart] with (expose_names; try finish)

prove_correct styleRows by
  velvet_vcgen [styleRows] with (expose_names; try finish)

prove_correct cleanBox by
  velvet_vcgen [cleanBox] with (expose_names; try finish)

prove_correct cleanJump by
  velvet_vcgen [cleanJump] with (expose_names; try finish)

prove_correct flowChart by
  velvet_vcgen [flowChart] with (expose_names; try finish)
