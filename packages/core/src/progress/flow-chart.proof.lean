import «flow-chart.def»
import «flow-chart.spec»

set_option velvet.semantics.termination "total"

open FlowChart

/-- Closes a goal that each shape of a literal list of shapes is in order. -/
macro "flow_list" : tactic => `(tactic| (intro r hr; rcases r with (_ | _ | _ | _ | _ | _ | _ | r) <;> (try simp_all [ordered_empty]) <;> omega))

/-- Closes a goal that a row, or every row of rows built by pushes, is in order, from the facts each put and push gives. -/
macro "flow_ordered" : tactic => `(tactic| (repeat' apply push_ordered) <;> first
  | exact empty_ordered
  | assumption
  | solve_by_elim (maxDepth := 16) [ordered_empty])

prove_correct noPart by
  velvet_vcgen [noPart] with (expose_names; try finish)

prove_correct rowEnd by
  velvet_vcgen [rowEnd] with (expose_names; try finish)

prove_correct orderedFrom by
  velvet_vcgen [orderedFrom] with (expose_names; try finish)

prove_correct ordered by
  velvet_vcgen [ordered] with (expose_names; try finish)

prove_correct put by
  velvet_vcgen [put] with (expose_names; try finish)
  all_goals first
    | (intro h; exact put_ordered _ _ _ _ _ _ h)
    | (intro h1 h2; exact put_rowEnd _ _ _ _ _ _ h1 h2)
    | (intro h; unfold Pure.put; simp [h])

prove_correct putPiece by
  velvet_vcgen [putPiece] with (expose_names; try finish)

prove_correct cat by
  velvet_vcgen [cat] with (expose_names; try finish)
  all_goals first
    | (intro h; exact cat_ordered _ _ _ _ _ h)
    | (intro h; exact cat_rowEnd _ _ _ _ _ h)

prove_correct blank by
  velvet_vcgen [blank] with (expose_names; try finish)

prove_correct trimmed by
  velvet_vcgen [trimmed] with (expose_names; try finish)
  all_goals (have := slice_length_le text 0 n; omega)

prove_correct flatText by
  velvet_vcgen [flatText] with (expose_names; try finish)

prove_correct halfOfText by
  velvet_vcgen [halfOfText] with (expose_names; try finish)

prove_correct glyph by
  velvet_vcgen [glyph] with (expose_names; try finish)

prove_correct repeated by
  velvet_vcgen [repeated] with (expose_names; try finish)

prove_correct line by
  velvet_vcgen [line] with (expose_names; try finish)

prove_correct isQuestion by
  velvet_vcgen [isQuestion] with (expose_names; try finish)

prove_correct exitWords by
  velvet_vcgen [exitWords] with (expose_names; try finish)

prove_correct toneOf by
  velvet_vcgen [toneOf] with (expose_names; try finish)

prove_correct nameTone by
  velvet_vcgen [nameTone] with (expose_names; try finish)

prove_correct narrowMark by
  velvet_vcgen [narrowMark] with (expose_names; try finish)

prove_correct shortestName by
  velvet_vcgen [shortestName] with (expose_names; try finish)

prove_correct security by
  velvet_vcgen [security] with (expose_names; try finish)

prove_correct boxPiece by
  velvet_vcgen [boxPiece] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct bareBoxPiece by
  velvet_vcgen [bareBoxPiece] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct stagePiece by
  velvet_vcgen [stagePiece] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct notePiece by
  velvet_vcgen [notePiece] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct jumpWord by
  velvet_vcgen [jumpWord] with (expose_names; try finish)

prove_correct stampText by
  velvet_vcgen [stampText] with (expose_names; try finish)

prove_correct clockText by
  velvet_vcgen [clockText] with (expose_names; try finish)

prove_correct repairWords by
  velvet_vcgen [repairWords] with (expose_names; try finish)

prove_correct stoppedIn by
  velvet_vcgen [stoppedIn] with (expose_names; try finish)

prove_correct jumpLabel by
  velvet_vcgen [jumpLabel] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct foldLabel by
  velvet_vcgen [foldLabel] with (expose_names; try finish)
  all_goals (simp_all [ordered_empty])

prove_correct pieceLength by
  velvet_vcgen [pieceLength] with (expose_names; try finish)

prove_correct widestLabel by
  velvet_vcgen [widestLabel] with (expose_names; try finish)

prove_correct widestBox by
  velvet_vcgen [widestBox] with (expose_names; try finish)

prove_correct targetsOf by
  velvet_vcgen [targetsOf] with (expose_names; try finish)

prove_correct lastInto by
  velvet_vcgen [lastInto] with (expose_names; try finish)

prove_correct rankOf by
  velvet_vcgen [rankOf] with (expose_names; try finish)

prove_correct passing by
  velvet_vcgen [passing] with (expose_names; try finish)

prove_correct putRails by
  velvet_vcgen [putRails] with (expose_names; try finish)

prove_correct geometryOf by
  velvet_vcgen [geometryOf] with (expose_names; try finish)

prove_correct acrossText by
  velvet_vcgen [acrossText] with (expose_names; try finish)

prove_correct without by
  velvet_vcgen [without] with (expose_names; try finish)

prove_correct leftOf by
  velvet_vcgen [leftOf] with (expose_names; try finish)

prove_correct boxPlace by
  velvet_vcgen [boxPlace] with (expose_names; try finish)

prove_correct headRow by
  velvet_vcgen [headRow] with (expose_names; try finish)
  all_goals flow_ordered

prove_correct foldRow by
  velvet_vcgen [foldRow] with (expose_names; try finish)
  all_goals flow_ordered

prove_correct jumpRow by
  velvet_vcgen [jumpRow] with (expose_names; try finish)
  all_goals flow_ordered

prove_correct stopRows by
  velvet_vcgen [stopRows] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | flow_list
    | simp_all

prove_correct spineRow by
  velvet_vcgen [spineRow] with (expose_names; try finish)
  all_goals flow_ordered

set_option maxHeartbeats 1000000 in
prove_correct wideSection by
  velvet_vcgen [wideSection] with (expose_names; try finish)
  all_goals flow_ordered

prove_correct jumpsBefore by
  velvet_vcgen [jumpsBefore] with (expose_names; try finish)

prove_correct shapesOf by
  velvet_vcgen [shapesOf] with (expose_names; try finish)
  all_goals (simp_all [Pure.shapesOf])

prove_correct stageShapes by
  velvet_vcgen [stageShapes] with (expose_names; try finish)

prove_correct boxShapes by
  velvet_vcgen [boxShapes] with (expose_names; try finish)

prove_correct foldShapes by
  velvet_vcgen [foldShapes] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | flow_list
    | simp_all

prove_correct jumpShapes by
  velvet_vcgen [jumpShapes] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | flow_list
    | simp_all

prove_correct single by
  velvet_vcgen [single] with (expose_names; try finish)
  all_goals first
    | (rw [ensures_2 ordered_empty]; simp [Pure.rowEnd])
    | (simp_all [ordered_empty])

prove_correct repairShapes by
  velvet_vcgen [repairShapes] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | flow_list
    | simp_all

prove_correct stopShapes by
  velvet_vcgen [stopShapes] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | flow_list
    | simp_all

set_option maxHeartbeats 4000000 in
prove_correct narrowSection by
  velvet_vcgen [narrowSection] with (expose_names; try finish)
  all_goals done

prove_correct lengthsOf by
  velvet_vcgen [lengthsOf] with (expose_names; try finish)

prove_correct keptText by
  velvet_vcgen [keptText] with (expose_names; try finish)
  all_goals (
    intro hn
    have h1 := slice_prefix_le text n hn
    have h2 : ((a.length : Nat) : Int) ≤ ((JSString.slice text 0 n).length : Int) := by exact_mod_cast ensures_1
    exact le_trans h2 h1)

prove_correct catEnd by
  velvet_vcgen [catEnd] with (expose_names; try finish)
  all_goals first
    | exact cat_ordered _ _ _ _ _ require_1
    | exact cat_rowEnd _ _ _ _ _ require_1
    | (simp only [Pure.catEnd]; exact cat_ordered _ _ _ _ _ require_1)
    | (simp only [Pure.catEnd]; exact cat_rowEnd _ _ _ _ _ require_1)

prove_correct prefixOf by
  velvet_vcgen [prefixOf] with (expose_names; try finish)
  all_goals first
    | exact ordered_empty
    | (simp only [rowEnd_empty]; omega)
    | (simp [Pure.rowEnd]; omega)
    | omega
    | flow_ordered
    | ((try dsimp only at *)
       have h2 := ensures_2 invariant_2
       have hs := slice_prefix_le shape[k]!.text (if left < ↑shape[k]!.text.length then left else ↑shape[k]!.text.length) (by split_ifs <;> omega)
       (try simp only [natCast_form] at *)
       split_ifs at * <;> (try omega) <;> done)

prove_correct showsSelection by
  velvet_vcgen [showsSelection] with (expose_names; try finish)

prove_correct lastRunStart by
  velvet_vcgen [lastRunStart] with (expose_names; try finish)

set_option maxHeartbeats 2000000 in
prove_correct cutShape by
  velvet_vcgen [cutShape] with (expose_names; try finish)
  all_goals (try intro hord)
  all_goals first
    | exact ordered_empty
    | (simp [Pure.rowEnd]; omega)
    | flow_ordered
    | ((try simp only [natCast_form] at *)
       have hE1 : (NatCast.natCast (if ascii = true then "..." else "…").length : Int) ≥ 1 := by cases ascii <;> decide
       generalize (NatCast.natCast (if ascii = true then "..." else "…").length : Int) = E at *
       subst ensures_1
       have hk := keptChars_spec (Pure.rowEnd shape) width E ⟨by omega, by omega, hE1⟩
       generalize keptChars (Pure.rowEnd shape) width E = K at *
       obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
       have hc : (Pure.rowEnd shape ≤ width ∧ K = Pure.rowEnd shape) ∨ (Pure.rowEnd shape > width ∧ width > E ∧ K = width - E)
           ∨ (Pure.rowEnd shape > width ∧ width ≤ E ∧ K = width) := by
         by_cases h1 : Pure.rowEnd shape ≤ width
         · exact Or.inl ⟨h1, hk2 h1⟩
         · have h1' : Pure.rowEnd shape > width := by omega
           by_cases h2 : width ≤ E
           · exact Or.inr (Or.inr ⟨h1', h2, hk4 h1' h2⟩)
           · have h2' : width > E := by omega
             exact Or.inr (Or.inl ⟨h1', h2', hk3 h1' h2'⟩)
       have hK : 0 ≤ K := by omega
       clear hk1 hk2 hk3 hk4
       (try split_ifs at *) <;> (try contradiction) <;> (try (simp only [natCast_norm] at *)) <;> (try omega) <;> done)

prove_correct shapeAt by
  velvet_vcgen [shapeAt] with (expose_names; try finish)

set_option maxHeartbeats 4000000 in
prove_correct flowChart by
  velvet_vcgen [flowChart] with (expose_names; try finish)
  all_goals first
    | flow_ordered
    | (apply push_rowEnd_le <;> assumption)
    | omega
    | done
