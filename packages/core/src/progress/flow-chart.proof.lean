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
  all_goals first
    | (unfold Pure.boxLength; rfl)
    | (intro h
       unfold Pure.isStatus at h
       simp only [decide_eq_true_eq] at h
       unfold Pure.boxLength Pure.markText
       rcases h with h | h | h | h <;> simp [h] <;> cases ascii <;> simp <;> iom)

prove_correct jumpWord by
  velvet_vcgen [jumpWord] with (expose_names; try finish)

prove_correct jumpLabelLength by
  velvet_vcgen [jumpLabelLength] with (expose_names; try finish)
  all_goals (unfold Pure.jumpLabelLength Pure.jumpWord; split_ifs <;> simp_all <;> iom)

prove_correct foldWords by
  velvet_vcgen [foldWords] with (expose_names; try finish)
  all_goals (unfold Pure.foldWords; rfl)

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

prove_correct withPart by
  velvet_vcgen [withPart] with (expose_names; try finish)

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

prove_correct noParts by
  velvet_vcgen [noParts] with (expose_names; try finish)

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
  all_goals first
    | (intro q hq
       by_cases h : q < j
       · have := invariant_7 q h; iom
       · have hqj : q = j := by omega
         subst hqj
         have e := jumpLabelLength_eq jumps[q]!.from jumps[q]!.clock ascii
         iom)
    | (intro q hq hf
       by_cases h : q < k
       · have := invariant_3 q h hf; iom
       · have hqk : q = k := by omega
         subst hqk
         unfold Pure.foldWords
         rw [← ensures_1]
         iom)

prove_correct widestBox by
  velvet_vcgen [widestBox] with (expose_names; try finish)
  all_goals (intro q hq
             by_cases h : q < k
             · have := invariant_3 q h; omega
             · have hqk : q = k := by omega
               subst hqk
               unfold Pure.boxLength
               iom)

prove_correct railsFit by
  velvet_vcgen [railsFit] with (expose_names; try finish)

set_option maxHeartbeats 2000000 in
prove_correct railsOf by
  velvet_vcgen [railsOf] with (expose_names)
  all_goals (try iom)
  all_goals first
    | (simp; done)
    | (simp only [Array.size_push]; omega)
    | rfl
    | (intro t ht; exact absurd ht (Nat.not_lt_zero _))
    | (intro t k ht; exact absurd ht (Nat.not_lt_zero _))
    | (have hm : m = 8 := by omega
       subst hm
       first
         | (simp only [Pure.railsFit, decide_eq_true_eq]; exact ⟨by omega, by omega, invariant_4⟩)
         | exact invariant_6
         | exact invariant_7
         | exact invariant_8
         | exact invariant_9)
    | (rw [push_get_lt below _ 0 (by omega)]; exact invariant_4)
    | (rw [push_get_eq below _ (m + 1) (by omega)])
    | (intro t ht
       by_cases h : t < m
       · rw [push_get_lt below _ (t + 1) (by omega), push_get_lt below _ t (by omega), push_get_lt last _ t (by omega)]
         exact invariant_6 t h
       · have htm : t = m := by omega
         subst htm
         rw [push_get_eq below _ (t + 1) (by omega), push_get_lt below _ t (by omega), push_get_eq last _ t (by omega), invariant_5]
         split_ifs <;> omega)
    | (intro t ht
       by_cases h : t < m
       · rw [push_get_lt last _ t (by omega)]
         exact invariant_7 t h
       · have htm : t = m := by omega
         subst htm
         rw [push_get_eq last _ t (by omega)]
         constructor <;> iom)
    | (intro t ht
       by_cases h : t < m
       · rw [push_get_lt last _ t (by omega)]
         exact invariant_8 t h
       · have htm : t = m := by omega
         subst htm
         rw [push_get_eq last _ t (by omega)]
         exact invariant_13)
    | (intro t k1 ht hk hto
       by_cases h : t < m
       · rw [push_get_lt last _ t (by omega)]
         exact invariant_9 t k1 h hk hto
       · have htm : t = m := by omega
         subst htm
         rw [push_get_eq last _ t (by omega)]
         exact invariant_14 k1 (by omega) hto)
    | (intro _; simp only [Int.toNat_natCast]; exact if_cond)
    | (intro q hq _; iom)
    | (intro q hq hto
       by_cases h : q < k
       · exact invariant_14 q h hto
       · have hqk : q = k := by omega
         subst hqk
         exact absurd hto if_cond)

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
  · simp [Pure.geometryFits, Pure.belowAt, ensures_1]
  · intro k hk
    rw [ensures_1_3]
    exact halfLength_mono _ _ (ensures_2_1 k hk)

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
  all_goals (simp [Pure.foldPicked])

prove_correct jumpPicked by
  velvet_vcgen [jumpPicked] with (expose_names; try finish)
  all_goals (simp [Pure.jumpPicked])

prove_correct pickedIn by
  velvet_vcgen [pickedIn] with (expose_names; try finish)

prove_correct onePick by
  velvet_vcgen [onePick] with (expose_names; try finish)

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

prove_correct stageRow by
  velvet_vcgen [stageRow] with (expose_names; try finish)

prove_correct boxRow by
  velvet_vcgen [boxRow] with (expose_names; try finish)

prove_correct noteRow by
  velvet_vcgen [noteRow] with (expose_names; try finish)

prove_correct foldRowOf by
  velvet_vcgen [foldRowOf] with (expose_names; try finish)

prove_correct narrowHead by
  velvet_vcgen [narrowHead] with (expose_names; try finish)

prove_correct jumpTally by
  velvet_vcgen [jumpTally] with (expose_names)
  all_goals iom

set_option maxHeartbeats 4000000 in
prove_correct narrowTail by
  velvet_vcgen [narrowTail] with (expose_names)
  all_goals (try (have f := require_3; simp only [Pure.boxFits, decide_eq_true_eq] at f; omega))
  all_goals
    intro r hr
    simp only [Array.size_push, push_get_ite, List.size_toArray, List.length_nil, List.length_cons] at hr ⊢
    (try split_ifs) <;> (try omega)
  all_goals first
    | (exact ⟨by rw [ensures_1]; omega, fun k hk => ensures_2 k (by rw [ensures_1] at hk; omega)⟩)
    | (exact ⟨by rw [ensures_1_1]; omega, fun k hk => ensures_2_1 k (by rw [ensures_1_1] at hk; omega)⟩)
    | (exact ⟨by rw [ensures_1_2]; omega, fun k hk => ensures_2_2 k (by rw [ensures_1_2] at hk; omega)⟩)
    | (refine ⟨by simp, fun k hk => ?_⟩
       have hk0 : k = 0 := by simp at hk; omega
       subst hk0
       simp only [List.getElem!_toArray, List.getElem!_cons_zero]
       first
         | (refine ⟨by assumption, by assumption, quiet_of_tones _ (fun p hp => ?_)⟩
            obtain ⟨ht, -⟩ := (‹∀ k < a_3.u.size, _ ∧ _›) p hp
            rw [ht]; split <;> decide)
         | (refine ⟨by assumption, by assumption, quiet_of_tones _ (fun p hp => ?_)⟩
            obtain ⟨ht, -⟩ := (‹∀ k < a_6.u.size, _ ∧ _›) p hp
            rw [ht]; split <;> decide))

set_option maxHeartbeats 8000000 in
prove_correct narrowSection by
  velvet_vcgen [narrowSection] with (expose_names)
  all_goals (try (have hB1 : (if ¬boxes[i.toNat]!.stage = "" then 1 else 0) ≤ 1 := by split <;> omega))
  all_goals (try (generalize (if ¬boxes[i.toNat]!.stage = "" then 1 else 0) = B at *))
  all_goals (try assumption)
  all_goals (try omega)
  -- what is picked, said with the picks' own words
  all_goals (try (have hb : (Pure.boxPicked pick i = true) = (a_1 = true) := by rw [ensures_1_1]; simp [Pure.boxPicked]))
  all_goals (try (have hf : (Pure.foldPicked pick i = true) = (a_2 = true) := by rw [ensures_1_2]; simp [Pure.foldPicked]))
  -- the jump's row
  all_goals (try (have hj : (Pure.jumpPicked pick ↑j = true) = (a_4 = true) := by rw [ensures_1_4]; simp [Pure.jumpPicked]))
  all_goals first
    -- narrowHead's requires: the name and the fold are not both picked
    | (rintro ⟨h1, h2⟩
       rw [ensures_1_1] at h1; rw [ensures_1_2] at h2
       simp only [Pure.onePick, decide_eq_true_eq] at require_4
       omega)
    -- jumpShapes's requires: the jump goes back to an earlier milestone
    | (have ok := require_6 j h_loop
       simp only [Pure.jumpOk, decide_eq_true_eq, Int.toNat_natCast] at ok
       have fits := require_3
       simp only [Pure.boxFits, decide_eq_true_eq] at fits
       omega)
    -- the loop starts with the rows narrowHead made
    | (rw [ensures_12, hb, hf]
       constructor
       · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
       · rintro (h | h | ⟨q, hq, _⟩); exact Or.inl h; exact Or.inr h; exact absurd hq (Nat.not_lt_zero _))
    -- the jumps' loop ends with every jump looked at
    | (have hj' : j = jumps.size := by omega
       subst hj'
       rw [pickedIn_iff pick boxes jumps i require_1 require_2]
       exact invariant_13)
    -- a jump of another box adds no row
    | (rw [invariant_13]
       constructor
       · rintro (h | h | ⟨q, hq, h⟩); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨q, by omega, h⟩)
       · rintro (h | h | ⟨q, hq, h⟩)
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · by_cases hqj : q < j
           · exact Or.inr (Or.inr ⟨q, hqj, h⟩)
           · have : q = j := by omega
             subst this
             exact absurd h.2 if_cond)
    -- a pushed row leaves the rows before it as they were
    | (simp only [Array.size_push]; omega)
    | (rw [push_get_lt rows _ B (by omega)]; assumption)
    | (intro k hk; rw [push_get_lt rows _ B (by omega)]; exact invariant_6 k hk)
    | (intro k hk; rw [push_get_lt rows _ B (by omega)]; exact invariant_19 k hk)
    -- the jump's row: its shapes
    | (intro r hr
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h]; exact invariant_3 r h
       · rw [push_get_eq rows _ r (by omega)]
         exact ⟨by show 1 ≤ a_5.size; omega, fun k hk => ensures_2_2 k hk⟩)
    | (intro r k hr hk hc
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h] at hk hc ⊢; exact invariant_10 r k h hk hc
       · rw [push_get_eq rows _ r (by omega)] at hk ⊢; exact ensures_5_1 k hk)
    | (intro r k hr hk
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h] at hk ⊢; exact invariant_11 r k h hk
       · rw [push_get_eq rows _ r (by omega)] at hk ⊢
         show (Pure.showsFrom a_5[0]!.u 0 = true → Pure.showsFrom a_5[k]!.u 0 = true) ∧ (¬Pure.showsFrom a_5[0]!.u 0 = true → Pure.quietFrom a_5[k]!.u 0 = true)
         by_cases ha : a_4 = true
         · exact ⟨fun _ => (ensures_6_1 k hk).1 ha, fun h0 => absurd ((ensures_6_1 0 (by omega)).1 ha) h0⟩
         · refine ⟨fun h0 => ?_, fun _ => (ensures_6_1 k hk).2 ha⟩
           have := quiet_not_shows _ ((ensures_6_1 0 (by omega)).2 ha)
           rw [this] at h0; exact absurd h0 (by decide))
    | (intro r q hr hq hsr hsq
       simp only [Array.size_push] at hr hq
       have newShows : Pure.showsFrom a_5[0]!.u 0 = true → a_4 = true := by
         intro h0; by_contra ha
         have := quiet_not_shows _ ((ensures_6_1 0 (by omega)).2 ha)
         rw [this] at h0; exact absurd h0 (by decide)
       have oldQuiet : a_4 = true → ∀ s < rows.size, ¬ Pure.showsFrom rows[s]!.shapes[0]!.u 0 = true := by
         intro ha s hs h0
         have pj : 0 ≤ pick.jump ∧ pick.jump = ↑j := by rw [← ensures_1_4]; exact ha
         exact only_jump pick i j _ _ require_4 pj (invariant_13.mp ⟨s, hs, h0⟩)
       by_cases h1 : r < rows.size <;> by_cases h2 : q < rows.size
       · rw [push_get_lt rows _ r h1] at hsr; rw [push_get_lt rows _ q h2] at hsq
         exact invariant_12 r q h1 h2 hsr hsq
       · rw [push_get_lt rows _ r h1] at hsr; rw [push_get_eq rows _ q (by omega)] at hsq
         exact absurd hsr (oldQuiet (newShows hsq) r h1)
       · rw [push_get_eq rows _ r (by omega)] at hsr; rw [push_get_lt rows _ q h2] at hsq
         exact absurd hsq (oldQuiet (newShows hsr) q h2)
       · omega)
    | (constructor
       · rintro ⟨r, hr, h0⟩
         simp only [Array.size_push] at hr
         by_cases h : r < rows.size
         · rw [push_get_lt rows _ r h] at h0
           rcases invariant_13.mp ⟨r, h, h0⟩ with h | h | ⟨q, hq, h⟩
           · exact Or.inl h
           · exact Or.inr (Or.inl h)
           · exact Or.inr (Or.inr ⟨q, by omega, h⟩)
         · rw [push_get_eq rows _ r (by omega)] at h0
           have ha : a_4 = true := by
             by_contra ha
             have := quiet_not_shows _ ((ensures_6_1 0 (by omega)).2 ha)
             rw [this] at h0; exact absurd h0 (by decide)
           exact Or.inr (Or.inr ⟨j, by omega, by rw [hj]; exact ha, if_cond⟩)
       · rintro (h | h | ⟨q, hq, h⟩)
         · obtain ⟨r, hr, h0⟩ := invariant_13.mpr (Or.inl h)
           exact ⟨r, by simp; omega, by rw [push_get_lt rows _ r hr]; exact h0⟩
         · obtain ⟨r, hr, h0⟩ := invariant_13.mpr (Or.inr (Or.inl h))
           exact ⟨r, by simp; omega, by rw [push_get_lt rows _ r hr]; exact h0⟩
         · by_cases hqj : q < j
           · obtain ⟨r, hr, h0⟩ := invariant_13.mpr (Or.inr (Or.inr ⟨q, hqj, h⟩))
             exact ⟨r, by simp; omega, by rw [push_get_lt rows _ r hr]; exact h0⟩
           · have : q = j := by omega
             subst this
             have ha : a_4 = true := by rw [← hj]; exact h.1
             exact ⟨rows.size, by simp, by rw [push_get_eq rows _ _ rfl]; exact (ensures_6_1 0 (by omega)).1 ha⟩)
    -- the tail's rows: none shows the selection
    | (intro r hr
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h]; exact invariant_16 r h
       · rw [push_get_eq rows _ r (by omega)]
         exact ⟨(ensures_1_4 t h_loop).1, fun k hk => ⟨((ensures_1_4 t h_loop).2 k hk).1, ((ensures_1_4 t h_loop).2 k hk).2.1⟩⟩)
    | (intro r k hr hk hc
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h] at hk hc ⊢; exact invariant_23 r k h hk hc
       · rw [push_get_eq rows _ r (by omega)] at hk hc
         rcases hc with hc | hc
         · omega
         · have := quiet_not_shows _ (((ensures_1_4 t h_loop).2 0 (by have := (ensures_1_4 t h_loop).1; omega)).2.2)
           rw [this] at hc; exact absurd hc (by decide))
    | (intro r k hr hk
       simp only [Array.size_push] at hr
       by_cases h : r < rows.size
       · rw [push_get_lt rows _ r h] at hk ⊢; exact invariant_24 r k h hk
       · rw [push_get_eq rows _ r (by omega)] at hk ⊢
         refine ⟨fun h0 => ?_, fun _ => ((ensures_1_4 t h_loop).2 k hk).2.2⟩
         have := quiet_not_shows _ (((ensures_1_4 t h_loop).2 0 (by have := (ensures_1_4 t h_loop).1; omega)).2.2)
         rw [this] at h0; exact absurd h0 (by decide))
    | (have tq : ¬ Pure.showsFrom a_4[t]!.shapes[0]!.u 0 = true := by
         have := quiet_not_shows _ (((ensures_1_4 t h_loop).2 0 (by have := (ensures_1_4 t h_loop).1; omega)).2.2)
         rw [this]; decide
       first
         | (intro r q hr hq hsr hsq
            simp only [Array.size_push] at hr hq
            by_cases h1 : r < rows.size <;> by_cases h2 : q < rows.size
            · rw [push_get_lt rows _ r h1] at hsr; rw [push_get_lt rows _ q h2] at hsq
              exact invariant_25 r q h1 h2 hsr hsq
            · rw [push_get_eq rows _ q (by omega)] at hsq; exact absurd hsq tq
            · rw [push_get_eq rows _ r (by omega)] at hsr; exact absurd hsr tq
            · omega)
         | (rw [← invariant_26]
            constructor
            · rintro ⟨r, hr, h0⟩
              simp only [Array.size_push] at hr
              by_cases h : r < rows.size
              · rw [push_get_lt rows _ r h] at h0; exact ⟨r, h, h0⟩
              · rw [push_get_eq rows _ r (by omega)] at h0; exact absurd h0 tq
            · rintro ⟨r, hr, h0⟩
              exact ⟨r, by simp; omega, by rw [push_get_lt rows _ r hr]; exact h0⟩))

prove_correct lengthsOf by
  velvet_vcgen [lengthsOf] with (expose_names; try finish)
  all_goals (intro q hq
             by_cases h : q < k
             · rw [push_get_lt _ _ _ (by omega)]; exact invariant_3 q h
             · have hqk : q = k := by omega
               subst hqk
               rw [push_get_eq _ _ _ (by omega)]
               cases ascii <;> simp [ensures_1, ensures_1_1, Pure.rowEnd])

prove_correct lengthsOfRows by
  velvet_vcgen [lengthsOfRows] with (expose_names; try finish)

prove_correct showsSelection by
  velvet_vcgen [showsSelection] with (expose_names; try finish)
  all_goals first
    | (rw [showsFrom_end _ _ (le_refl _)])
    | (rw [showsFrom_step _ _ (by omega), show k - 1 + 1 = k by omega, ← invariant_2]; simp [if_cond])

prove_correct startsClear by
  velvet_vcgen [startsClear] with (expose_names; try finish)

prove_correct cutRow by
  velvet_vcgen [cutRow] with (expose_names; try finish)

prove_correct shapeAt by
  velvet_vcgen [shapeAt] with (expose_names; try finish)

prove_correct railsOfJumps by
  velvet_vcgen [railsOfJumps] with (expose_names; try finish)

set_option maxHeartbeats 4000000 in
prove_correct wideChart by
  velvet_vcgen [wideChart] with (expose_names; try finish)
  case require_7 =>
    intro h
    have := (require_2 (i + 1) (by iom)).1
    simp only [Pure.boxFits, decide_eq_true_eq] at this
    simpa [show (↑i + 1 : Int).toNat = i + 1 by omega] using this.2.2.2.1
  case require_9 =>
    intro j hj
    have := (require_4 j hj).2
    simp only [Pure.railsOfJumps, decide_eq_true_eq, Int.toNat_natCast] at this
    iom
  all_goals (try (have hr : r = a_2.rows.size := by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h_done_with; omega))
  case invariant_4 =>
    intro k hk
    by_cases h : k < i
    · have := invariant_18 k h; iom
    · have hki : k = i := by omega
      subst hki
      rw [invariant_17]; iom
  case invariant_7 =>
    intro k hk
    by_cases h : k < i
    · exact invariant_22 k h
    · have hki : k = i := by omega
      subst hki
      have e0 : rows[rows_1.size]! = a_2.rows[0]! := by
        have := invariant_21 0 (by omega)
        rw [invariant_17] at this
        simpa using this
      rw [invariant_17]
      simp only [Int.toNat_natCast]
      rw [e0]
      simpa [Int.toNat_natCast] using ensures_5
  case invariant_10 =>
    have hp : picked < 0 := by
      by_contra hc
      obtain ⟨q, hq, hpq⟩ := invariant_12.mp (by omega)
      have := pickedIn_unique pick boxes jumps q i require_3 hpq (ensures_11.mp if_cond)
      omega
    intro q hq hne
    exact invariant_25 q hq (by iom) (Or.inr hne)
  case invariant_11 =>
    intro h
    have e := invariant_21 a_2.picked.toNat (by iom)
    rw [invariant_17] at e
    rw [show (↑rows_1.size + a_2.picked).toNat = (↑rows_1.size + ↑a_2.picked.toNat : Int).toNat by omega, e]
    exact ensures_10 if_cond
  case invariant_12 =>
    constructor
    · intro _
      exact ⟨i, by omega, ensures_11.mp if_cond⟩
    · intro _; omega
  case invariant_4 =>
    intro k hk
    by_cases h : k < i
    · have := invariant_18 k h; iom
    · have hki : k = i := by omega
      subst hki
      rw [invariant_17]; iom
  case invariant_7 =>
    intro k hk
    by_cases h : k < i
    · exact invariant_22 k h
    · have hki : k = i := by omega
      subst hki
      have e0 : rows[rows_1.size]! = a_2.rows[0]! := by
        have := invariant_21 0 (by omega)
        rw [invariant_17] at this
        simpa using this
      rw [invariant_17]
      simp only [Int.toNat_natCast]
      rw [e0]
      simpa [Int.toNat_natCast] using ensures_5
  case invariant_12 =>
    rw [invariant_12]
    constructor
    · rintro ⟨q, hq, hpq⟩; exact ⟨q, by omega, hpq⟩
    · rintro ⟨q, hq, hpq⟩
      by_cases h : q < i
      · exact ⟨q, h, hpq⟩
      · have hqi : q = i := by omega
        subst hqi
        exact absurd (ensures_11.mpr hpq) if_cond
  case invariant_20 =>
    intro q hq
    simp only [Array.size_push] at hq
    by_cases h : q < rows.size
    · rw [push_get_lt rows _ q h]; exact invariant_20 q h
    · rw [push_get_eq rows _ q (by omega)]; exact ensures_4 r (by simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega)
  case invariant_21 =>
    intro q hq
    have hidx : ((↑rows_1.size : Int) + ↑q).toNat = rows_1.size + q := by omega
    rw [invariant_17, hidx]
    by_cases h : q < r
    · have e := invariant_21 q h
      rw [invariant_17, hidx] at e
      rw [push_get_lt rows _ (rows_1.size + q) (by omega)]; exact e
    · have hqr : q = r := by omega
      subst hqr
      rw [push_get_eq rows _ (rows_1.size + q) (by omega)]
  case invariant_22 =>
    intro k hk
    have hlt : ((boxRows.push ↑rows_1.size)[k]!).toNat < rows.size := by have := invariant_18 k hk; iom
    rw [push_get_lt rows _ _ hlt]
    exact invariant_22 k hk
  case invariant_25 =>
    intro q hq hne hor
    simp only [Array.size_push] at hq
    by_cases h : q < rows.size
    · rw [push_get_lt rows _ q h]; exact invariant_25 q h hne hor
    · rw [push_get_eq rows _ q (by omega)]
      exact ensures_9 r (by simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega) (by iom)
  case invariant_26 =>
    intro h
    rw [push_get_lt rows _ picked.toNat (by iom)]
    exact invariant_26 h

set_option maxHeartbeats 4000000 in
prove_correct narrowChart by
  velvet_vcgen [narrowChart] with (expose_names; try finish)
  case require_5 =>
    intro h
    have := require_3 (i + 1) (by iom)
    simp only [Pure.boxFits, decide_eq_true_eq] at this
    simpa [show (↑i + 1 : Int).toNat = i + 1 by iom] using this.2.2.2.1
  all_goals (try simp only [Int.toNat_natCast] at *)
  all_goals (try (have hoff1 : (if ¬boxes[i]!.stage = "" then 1 else 0) ≤ 1 := by split <;> iom))
  all_goals (try (generalize (if ¬boxes[i]!.stage = "" then 1 else 0) = off at *))
  -- the shape chosen for the row, and whether the cut row shows the selection
  all_goals (try (have hklt : a_4.toNat < a_1[q]!.shapes.size := by have := ensures_2_3; rw [ensures_1_2] at this; iom))
  all_goals (try (have h5 : a_5 = a_1[q]!.shapes[a_4.toNat]! := ensures_1_5 ensures_1_4 (by iom)))
  all_goals try
    have hsh : Pure.showsFrom a_6.u 0 = true ↔ Pure.showsFrom a_1[q]!.shapes[0]!.u 0 = true := by
      constructor
      · intro h6
        by_contra h0
        have u := (ensures_10 q a_4.toNat h_loop_1 hklt).2 h0
        rw [← h5] at u
        have := quiet_not_shows _ (ensures_12_1 u)
        rw [this] at h6
        exact absurd h6 (by decide)
      · intro h0
        have u := (ensures_10 q a_4.toNat h_loop_1 hklt).1 h0
        rw [← h5] at u
        rcases ensures_3_1 with hlast | ⟨hfu, hfa⟩
        · have hc : Pure.startsClear a_5 = true := by rw [h5]; exact ensures_5 q a_4.toNat h_loop_1 hklt (Or.inr h0)
          exact ensures_11_1 u hc
        · have e2 := ensures_2_1 a_4.toNat hklt
          have e3 := ensures_2_2 a_4.toNat hklt
          simp only [Bool.false_eq_true, ↓reduceIte] at e2 e3
          have hsame : a_6 = a_5 := ensures_4_1 (by rw [h5]; iom) (by rw [h5]; iom)
          rw [hsame]; exact u
  all_goals (try (have h6s : Pure.showsFrom a_6.u 0 = true := by rw [← ensures_1_7]; exact if_cond))
  all_goals (try (have h6n : ¬ Pure.showsFrom a_6.u 0 = true := by rw [← ensures_1_7]; exact if_cond))
  all_goals try
    have hp : picked < 0 := by
      have hs : Pure.showsFrom a_1[q]!.shapes[0]!.u 0 = true := hsh.mp h6s
      by_contra hc
      by_cases hb : picked < ↑rows_1.size
      · obtain ⟨q', hq', hpq⟩ := (invariant_27 hb).mp (by iom)
        have := pickedIn_unique pick boxes jumps q' i require_4 hpq (ensures_12.mp ⟨q, h_loop_1, hs⟩)
        iom
      · obtain ⟨s, hs', hss, _⟩ := invariant_28 (by iom)
        have := ensures_11 s q (by iom) h_loop_1 hss hs
        iom
  case invariant_4 =>
    intro k hk
    by_cases h : k < i
    · have := invariant_18 k h; iom
    · have hki : k = i := by iom
      subst hki
      rw [invariant_17]; iom
  case invariant_7 =>
    intro k hk
    by_cases h : k < i
    · exact invariant_21 k h
    · have hki : k = i := by iom
      subst hki
      exact invariant_22 (by iom)
  case invariant_12 =>
    have hq_end : q = a_1.size := by iom
    constructor
    · intro h
      by_cases hb : picked < ↑rows_1.size
      · obtain ⟨q', hq', hpq⟩ := (invariant_27 hb).mp (by iom)
        exact ⟨q', by iom, hpq⟩
      · obtain ⟨s, hs, hss, _⟩ := invariant_28 (by iom)
        exact ⟨i, by iom, ensures_12.mp ⟨s, by iom, hss⟩⟩
    · rintro ⟨q', hq', hpq⟩
      by_cases h : q' < i
      · by_cases hb : picked < ↑rows_1.size
        · exact (invariant_27 hb).mpr ⟨q', h, hpq⟩
        · iom
      · have hqi : q' = i := by iom
        subst hqi
        obtain ⟨s, hs, hss⟩ := ensures_12.mpr hpq
        have := invariant_29 s (by iom) hss
        iom
  -- the row that shows the selection
  case invariant_20 =>
    intro r hr
    simp only [Array.size_push] at hr
    by_cases h : r < rows.size
    · rw [push_get_lt rows _ r h]; exact invariant_20 r h
    · rw [push_get_eq rows _ r (by iom)]; exact ⟨ensures_1_6, ensures_2_4, ensures_3_2⟩
  case invariant_21 =>
    intro k hk
    have hlt : ((boxRows.push ↑(rows_1.size + off))[k]!).toNat < rows.size := by have := invariant_18 k hk; iom
    rw [push_get_lt rows _ _ hlt]
    obtain ⟨p, hp1, hp2, hb, hs, ht⟩ := invariant_21 k hk
    refine ⟨p, hp1, hp2, hb, hs, ?_⟩
    rcases ht with ht | ⟨_, he⟩
    · exact Or.inl ht
    · have := invariant_18 k hk; iom
  case invariant_22 =>
    intro hq
    rw [invariant_17]
    by_cases hq' : off < q
    · have old := invariant_22 (by iom)
      rw [invariant_17] at old
      have hlt : (↑(rows_1.size + off) : Int).toNat < rows.size := by iom
      rw [push_get_lt rows _ _ hlt]
      obtain ⟨p, hp1, hp2, hb, hs, ht⟩ := old
      refine ⟨p, hp1, hp2, hb, hs, ?_⟩
      rcases ht with ht | ⟨_, he⟩
      · exact Or.inl ht
      · iom
    · have hqo : q = off := by iom
      subst hqo
      rw [push_get_eq rows _ _ (by simp; iom)]
      rcases ensures_3_1 with hlast | ⟨hfu, hfa⟩
      · have hk2 : a_4.toNat = 2 := by rw [ensures_1_2, ensures_4] at hlast; iom
        have hc : Pure.startsClear a_5 = true := by
          rw [h5]; exact ensures_5 q a_4.toNat h_loop_1 hklt (Or.inl rfl)
        rw [hk2] at h5
        refine ⟨0, by have := ensures_5_1 hc; iom, by have := wellRow_sizes _ ensures_1_6; have := ensures_5_1 hc; iom, ?_, ?_, ?_⟩
        · rw [ensures_6_1 hc, h5, ensures_7]
        · rw [ensures_7_1 hc, h5, ensures_8]
        · rcases ensures_8_1 hc with t | t
          · exact Or.inl (by rw [t, h5, ensures_9])
          · exact Or.inr ⟨t, by iom⟩
      · have hk3 : a_4.toNat < 3 := by rw [← ensures_4]; exact hklt
        have e2 := ensures_2_1 a_4.toNat hklt
        have e3 := ensures_2_2 a_4.toNat hklt
        simp only [Bool.false_eq_true, ↓reduceIte] at e2 e3
        have hsame : a_6 = a_5 := ensures_4_1 (by rw [h5]; iom) (by rw [h5]; iom)
        rw [hsame, h5]
        obtain ⟨p, hp1, hb, hs, ht⟩ := ensures_6 a_4.toNat hk3
        have hw := wellRow_sizes _ ((ensures_2 q h_loop_1).2 a_4.toNat hklt).1
        exact ⟨p, hp1, by iom, hb, hs, Or.inl ht⟩
  case invariant_25 =>
    intro r hr hne
    simp only [Array.size_push] at hr
    have h : r < rows.size := by iom
    rw [push_get_lt rows _ r h]
    exact invariant_25 r h (by iom)
  case invariant_26 =>
    intro _
    rw [push_get_eq rows _ _ (by simp)]
    exact h6s
  case invariant_28 =>
    intro _
    exact ⟨q, by iom, hsh.mp h6s, by iom⟩
  case invariant_29 =>
    intro s hs h0
    have := ensures_11 s q (by iom) h_loop_1 h0 (hsh.mp h6s)
    iom
  case invariant_20 =>
    intro r hr
    simp only [Array.size_push] at hr
    by_cases h : r < rows.size
    · rw [push_get_lt rows _ r h]; exact invariant_20 r h
    · rw [push_get_eq rows _ r (by iom)]; exact ⟨ensures_1_6, ensures_2_4, ensures_3_2⟩
  case invariant_21 =>
    intro k hk
    have hlt : ((boxRows.push ↑(rows_1.size + off))[k]!).toNat < rows.size := by have := invariant_18 k hk; iom
    rw [push_get_lt rows _ _ hlt]
    exact invariant_21 k hk
  case invariant_22 =>
    intro hq
    rw [invariant_17]
    by_cases hq' : off < q
    · have old := invariant_22 (by iom)
      rw [invariant_17] at old
      have hlt : (↑(rows_1.size + off) : Int).toNat < rows.size := by iom
      rw [push_get_lt rows _ _ hlt]
      exact old
    · have hqo : q = off := by iom
      subst hqo
      rw [push_get_eq rows _ _ (by simp; iom)]
      rcases ensures_3_1 with hlast | ⟨hfu, hfa⟩
      · have hk2 : a_4.toNat = 2 := by rw [ensures_1_2, ensures_4] at hlast; iom
        have hc : Pure.startsClear a_5 = true := by
          rw [h5]; exact ensures_5 q a_4.toNat h_loop_1 hklt (Or.inl rfl)
        rw [hk2] at h5
        refine ⟨0, by have := ensures_5_1 hc; iom, by have := wellRow_sizes _ ensures_1_6; have := ensures_5_1 hc; iom, ?_, ?_, ?_⟩
        · rw [ensures_6_1 hc, h5, ensures_7]
        · rw [ensures_7_1 hc, h5, ensures_8]
        · rcases ensures_8_1 hc with t | t
          · exact Or.inl (by rw [t, h5, ensures_9])
          · exact absurd (shows_of_part _ 0 (by have := ensures_5_1 hc; iom) t) h6n
      · have hk3 : a_4.toNat < 3 := by rw [← ensures_4]; exact hklt
        have e2 := ensures_2_1 a_4.toNat hklt
        have e3 := ensures_2_2 a_4.toNat hklt
        simp only [Bool.false_eq_true, ↓reduceIte] at e2 e3
        have hsame : a_6 = a_5 := ensures_4_1 (by rw [h5]; iom) (by rw [h5]; iom)
        rw [hsame, h5]
        obtain ⟨p, hp1, hb, hs, ht⟩ := ensures_6 a_4.toNat hk3
        have hw := wellRow_sizes _ ((ensures_2 q h_loop_1).2 a_4.toNat hklt).1
        exact ⟨p, hp1, by iom, hb, hs, Or.inl ht⟩
  case invariant_25 =>
    intro r hr hne
    simp only [Array.size_push] at hr
    by_cases h : r < rows.size
    · rw [push_get_lt rows _ r h]; exact invariant_25 r h hne
    · rw [push_get_eq rows _ r (by iom)]; exact not_shows_quiet _ h6n
  case invariant_26 =>
    intro h
    rw [push_get_lt rows _ picked.toNat (by iom)]
    exact invariant_26 h
  case invariant_28 =>
    intro h
    obtain ⟨s, hs, h1, h2⟩ := invariant_28 h
    exact ⟨s, by iom, h1, h2⟩
  all_goals first
    | (intro _; exact invariant_12)
    | (intro _; iom)
    | exact invariant_27

prove_correct styleRows by
  velvet_vcgen [styleRows] with (expose_names; try finish)

prove_correct cleanBox by
  velvet_vcgen [cleanBox] with (expose_names; try finish)

prove_correct cleanJump by
  velvet_vcgen [cleanJump] with (expose_names; try finish)

set_option maxHeartbeats 4000000 in
prove_correct flowChart by
  velvet_vcgen [flowChart] with (expose_names; try finish)
  all_goals (have hbs : boxes.size = «given».size := by omega)
  all_goals (have hjs : jumps.size = givenJumps.size := by omega)
  case require_2 =>
    intro k hk
    have e := invariant_3 k (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [boxFits_congr _ («given»[k]!) _ e.1 e.2.1 e.2.2.2.2.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2]
      exact require_4 k (by omega)
    · unfold Pure.boxClear; simp only [decide_eq_true_eq]
      refine ⟨ensures_6 k hk, ?_⟩
      by_cases hf : boxes[k]!.folded ≤ 0
      · exact Or.inl hf
      · exact Or.inr (ensures_4_1 k hk (by omega))
    · unfold Pure.boxClear; simp only [decide_eq_true_eq]
      refine ⟨ensures_6_1 k hk, ?_⟩
      by_cases hf : boxes[k]!.folded ≤ 0
      · exact Or.inl hf
      · exact Or.inr (ensures_4_2 k hk (by omega))
  case require_4 =>
    intro j hj
    have ok : Pure.jumpOk boxes jumps ↑j = true := by
      rw [jumpOk_congr boxes «given» jumps givenJumps _ hbs hjs (fun q hq => invariant_6 q (by omega))]
      exact require_5 j (by omega)
    refine ⟨ok, ?_⟩
    unfold Pure.jumpOk at ok
    simp only [decide_eq_true_eq, Int.toNat_natCast] at ok
    unfold Pure.railsOfJumps
    simp only [decide_eq_true_eq, Int.toNat_natCast]
    have hf := ensures_1
    unfold Pure.railsFit at hf
    simp only [decide_eq_true_eq] at hf
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ok
    have hto : (jumps[j]!.to).toNat < 8 := by omega
    refine ⟨by omega, by omega, by omega, by omega, hf.2.1, ?_⟩
    have := ensures_5 ((jumps[j]!.to).toNat) j hto hj (by iom)
    exact this
  case require_6 =>
    have g0 : a.below[1]! = a.below[0]! + (if 0 ≤ a.last[0]! then 1 else 0) := ensures_2 0 (by omega)
    have g1 : a.below[2]! = a.below[1]! + (if 0 ≤ a.last[1]! then 1 else 0) := ensures_2 1 (by omega)
    have g2 : a.below[3]! = a.below[2]! + (if 0 ≤ a.last[2]! then 1 else 0) := ensures_2 2 (by omega)
    have g3 : a.below[4]! = a.below[3]! + (if 0 ≤ a.last[3]! then 1 else 0) := ensures_2 3 (by omega)
    have g4 : a.below[5]! = a.below[4]! + (if 0 ≤ a.last[4]! then 1 else 0) := ensures_2 4 (by omega)
    have g5 : a.below[6]! = a.below[5]! + (if 0 ≤ a.last[5]! then 1 else 0) := ensures_2 5 (by omega)
    have g6 : a.below[7]! = a.below[6]! + (if 0 ≤ a.last[6]! then 1 else 0) := ensures_2 6 (by omega)
    have g7 : a.below[8]! = a.below[7]! + (if 0 ≤ a.last[7]! then 1 else 0) := ensures_2 7 (by omega)
    unfold Pure.railsGrow
    simp only [decide_eq_true_eq]
    exact ⟨ensures_1, g0, g1, g2, g3, g4, g5, g6, g7⟩
  case require_7 =>
    have g := ensures_1_1
    unfold Pure.geometryFits at g
    simp only [decide_eq_true_eq] at g
    have s := spineColumn_spec (spineBand width false) a_1.free a_1.widest a_1.half
    rw [← g.2.1] at s
    unfold Pure.columnsFit
    simp only [decide_eq_true_eq]
    exact ⟨g.1, by omega, by omega, ensures_2_1, ensures_3_1, g.2.2⟩
  case require_8 =>
    have g := ensures_1_2
    unfold Pure.geometryFits at g
    simp only [decide_eq_true_eq] at g
    have s := spineColumn_spec (spineBand width true) a_2.free a_2.widest a_2.half
    rw [← g.2.1] at s
    unfold Pure.columnsFit
    simp only [decide_eq_true_eq]
    exact ⟨g.1, by omega, by omega, ensures_2_2, ensures_3_2, g.2.2⟩
  case ensures_3 =>
    intro r hr
    rw [ensures_2_4 r (by omega), ensures_2_5 r (by omega)]
    have w := ensures_5_3 r (by omega)
    unfold Pure.wellRow at w
    simp only [decide_eq_true_eq] at w
    simpa using w.2.2
  case ensures_4 =>
    intro r hr
    have f := wideFits_spec width a_6 a_7
    rw [ensures_2_4 r (by omega), ensures_2_5 r (by omega)]
    have h6 := f.1 if_cond r (by omega)
    have h7 := f.2.1 if_cond r (by omega)
    rw [ensures_2_6 r (by omega)] at h6
    rw [ensures_2_7 r (by omega)] at h7
    simp only [Bool.false_eq_true, ↓reduceIte] at h6 h7 ⊢
    exact ⟨h6, h7⟩
  case ensures_5 =>
    intro r hr
    rw [ensures_2_4 r (by omega), ensures_2_5 r (by omega)]
    have w := ensures_5_3 r (by omega)
    unfold Pure.wellRow at w
    simp only [decide_eq_true_eq] at w
    simpa using ⟨w.1, w.2.1⟩
  case ensures_9 =>
    intro k hk
    have e := invariant_3 k (by omega)
    obtain ⟨p, hp, hpa, h1, h2, h3, h4, -⟩ := ensures_6_2 k (by omega)
    have hr := ensures_3_3 k (by omega)
    have hb4 : a_3.boxRows[k]! < (a_4.size : Int) := by have := ensures_1_4; iom
    have hn : a_3.boxRows[k]!.toNat < a_3.rows.size := by omega
    rw [rowAt_get a_4 (a_3.boxRows[k]!) hr.1 hb4, ensures_2_4 _ hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨p, hp, ?_⟩
    rw [partAt_nat _ _ hp]
    exact ⟨h1, h2, Or.inl (by rw [h4, e.2.1])⟩
  case ensures_13 =>
    intro h
    have hb4 : a_3.picked < (a_4.size : Int) := by have := ensures_1_4; iom
    have hn : a_3.picked.toNat < a_3.rows.size := by omega
    rw [rowAt_get a_4 a_3.picked h hb4, ensures_2_4 _ hn]
    simpa using ensures_10 h
  case ensures_14 =>
    rw [ensures_11]
    constructor
    · rintro ⟨i, hi, hp⟩
      refine ⟨i, by omega, ?_⟩
      rw [← pickedIn_congr pick boxes «given» jumps givenJumps _ hbs (fun q hq => (invariant_3 q (by omega)).2.2.2.2.2.2) hjs (fun q hq => (invariant_6 q (by omega)).1)]
      exact hp
    · rintro ⟨i, hi, hp⟩
      refine ⟨i, by omega, ?_⟩
      rw [pickedIn_congr pick boxes «given» jumps givenJumps _ hbs (fun q hq => (invariant_3 q (by omega)).2.2.2.2.2.2) hjs (fun q hq => (invariant_6 q (by omega)).1)]
      exact hp
  case ensures_15 =>
    have f := wideFits_spec width a_6 a_7
    simp only [true_iff]
    refine ⟨f.2.2.1 if_cond, ?_, ?_⟩
    · intro r hr
      have h6 := f.1 if_cond r (by omega)
      rw [ensures_2_6 r (by omega)] at h6
      rw [ensures_2_4 r (by omega)]
      simpa using h6
    · intro r hr
      have h7 := f.2.1 if_cond r (by omega)
      rw [ensures_2_7 r (by omega)] at h7
      rw [ensures_2_5 r (by omega)]
      simpa using h7
  case ensures_17 =>
    intro _ k hk
    have e := invariant_3 k (by omega)
    obtain ⟨p, hp, hpa, h1, h2, h3, h4, h5, h6, h7⟩ := ensures_6_2 k (by omega)
    have hr := ensures_3_3 k (by omega)
    have hb4 : a_3.boxRows[k]! < (a_4.size : Int) := by have := ensures_1_4; iom
    have hb5 : a_3.boxRows[k]! < (a_5.size : Int) := by have := ensures_1_5; iom
    have hn : a_3.boxRows[k]!.toNat < a_3.rows.size := by omega
    rw [rowAt_get a_4 (a_3.boxRows[k]!) hr.1 hb4, rowAt_get a_5 (a_3.boxRows[k]!) hr.1 hb5, ensures_2_4 _ hn, ensures_2_5 _ hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨p, hp, ?_⟩
    rw [partAt_nat _ _ hp, partAt_nat _ _ hpa]
    refine ⟨h1, ?_, ?_⟩
    · rw [h5, boxLeftAt_congr _ _ _ _ e.1 e.2.1]
    · rw [h7, boxLeftAt_congr _ _ _ _ e.1 e.2.1]
  case require_3 =>
    intro k hk
    have e := invariant_3 k (by omega)
    rw [boxFits_congr _ («given»[k]!) _ e.1 e.2.1 e.2.2.2.2.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2]
    exact require_4 k (by omega)
  case require_5 =>
    intro j hj
    rw [jumpOk_congr boxes «given» jumps givenJumps _ hbs hjs (fun q hq => invariant_6 q (by omega))]
    exact require_5 j (by omega)
  case ensures_3 =>
    intro r hr
    rw [ensures_2_9 r (by omega), ensures_2_10 r (by omega)]
    have w := (ensures_5_4 r (by omega)).1
    unfold Pure.wellRow at w
    simp only [decide_eq_true_eq] at w
    simpa using w.2.2
  case ensures_4 =>
    intro r hr
    rw [ensures_2_9 r (by omega), ensures_2_10 r (by omega)]
    have w := ensures_5_4 r (by omega)
    simpa using w.2
  case ensures_5 =>
    intro r hr
    rw [ensures_2_9 r (by omega), ensures_2_10 r (by omega)]
    have w := (ensures_5_4 r (by omega)).1
    unfold Pure.wellRow at w
    simp only [decide_eq_true_eq] at w
    simpa using ⟨w.1, w.2.1⟩
  case ensures_9 =>
    intro k hk
    have e := invariant_3 k (by omega)
    obtain ⟨p, hp, hpa, h1, h2, h3⟩ := ensures_6_3 k (by omega)
    have hr := ensures_3_4 k (by omega)
    have hb9 : a_8.boxRows[k]! < (a_9.size : Int) := by have := ensures_1_9; iom
    have hn : a_8.boxRows[k]!.toNat < a_8.rows.size := by omega
    rw [rowAt_get a_9 (a_8.boxRows[k]!) hr.1 hb9, ensures_2_9 _ hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨p, hp, ?_⟩
    rw [partAt_nat _ _ hp]
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (by rw [h3, e.2.1])
    · exact Or.inr h3
  case ensures_13 =>
    intro h
    have hb9 : a_8.picked < (a_9.size : Int) := by have := ensures_1_9; iom
    have hn : a_8.picked.toNat < a_8.rows.size := by omega
    rw [rowAt_get a_9 a_8.picked h hb9, ensures_2_9 _ hn]
    simpa using ensures_10_1 h
  case ensures_14 =>
    rw [ensures_11_1]
    constructor
    · rintro ⟨i, hi, hp⟩
      refine ⟨i, by omega, ?_⟩
      rw [← pickedIn_congr pick boxes «given» jumps givenJumps _ hbs (fun q hq => (invariant_3 q (by omega)).2.2.2.2.2.2) hjs (fun q hq => (invariant_6 q (by omega)).1)]
      exact hp
    · rintro ⟨i, hi, hp⟩
      refine ⟨i, by omega, ?_⟩
      rw [pickedIn_congr pick boxes «given» jumps givenJumps _ hbs (fun q hq => (invariant_3 q (by omega)).2.2.2.2.2.2) hjs (fun q hq => (invariant_6 q (by omega)).1)]
      exact hp
  case ensures_15 =>
    have f := wideFits_spec width a_6 a_7
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hw h4 h5
    apply if_cond
    apply f.2.2.2 hw
    · intro r hr
      rw [ensures_2_6 r (by omega)]
      have := h4 r (by omega)
      rw [ensures_2_4 r (by omega)] at this
      simpa using this
    · intro r hr
      rw [ensures_2_7 r (by omega)]
      have := h5 r (by omega)
      rw [ensures_2_5 r (by omega)] at this
      simpa using this
