import «metro-rules.def»
import «metro-rules.spec»

set_option velvet.semantics.termination "total"

open MetroRules

prove_correct perRowChoice by
  velvet_vcgen [perRowChoice] with finish

prove_correct stationsPerRow by
  velvet_vcgen [stationsPerRow] with (expose_names; try finish)
  all_goals first
    | exact chosen_most fits chosen found «at» j h_done_with invariant_5 invariant_6
    | exact chosen_fits fits chosen found «at» j invariant_1 invariant_5 invariant_6
    | exact chosen_first fits found j a chosen if_cond invariant_5 ensures_1
    | (subst_vars; unfold Pure.perRowChoice perRowChoices at *; split_ifs <;> omega)

prove_correct rowLength by
  velvet_vcgen [rowLength] with (expose_names; try finish)
  all_goals (unfold Pure.rowLength; split_ifs <;> omega)

prove_correct runsLeft by
  velvet_vcgen [runsLeft] with (expose_names; try finish)
  all_goals (unfold Pure.runsLeft; simp)

prove_correct slotColumn by
  velvet_vcgen [slotColumn] with finish

prove_correct column by
  velvet_vcgen [column] with (expose_names; try finish)
  all_goals (unfold Pure.column Pure.slotColumn margin gap at *; split <;> omega)

prove_correct labelRoom by
  velvet_vcgen [labelRoom] with (expose_names; try finish)
  all_goals (unfold Pure.labelRoom margin gap; split_ifs <;> omega)

prove_correct stubRoom by
  velvet_vcgen [stubRoom] with (expose_names; try finish)
  all_goals (unfold Pure.stubRoom margin; split_ifs <;> omega)

prove_correct widestEnd by
  velvet_vcgen [widestEnd] with finish

prove_correct turnColumn by
  velvet_vcgen [turnColumn] with (expose_names; try finish)
  all_goals first
    | exact (widestEnd_zero ends).symm
    | (rw [widestEnd_succ ends k h_loop, ← invariant_2]; simp [if_cond])

prove_correct fitsWidth by
  velvet_vcgen [fitsWidth] with (expose_names; try finish)
  all_goals (unfold Pure.fitsWidth; simp)

prove_correct turnAt by
  velvet_vcgen [turnAt] with (expose_names; try finish)
  all_goals (unfold Pure.turnAt; split_ifs <;> omega)

prove_correct tagShowsCount by
  velvet_vcgen [tagShowsCount] with (expose_names; try finish)
  all_goals (unfold Pure.tagShowsCount; simp)

prove_correct trackLabelWidth by
  velvet_vcgen [trackLabelWidth] with (expose_names; try finish)
  all_goals (unfold Pure.trackLabelWidth; split_ifs <;> omega)

prove_correct trackLabelStart by
  velvet_vcgen [trackLabelStart] with (expose_names; try finish)
  all_goals (have h := trackLabelStart_facts a spare; first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2 | omega)

prove_correct cutKeep by
  velvet_vcgen [cutKeep] with (expose_names; try finish)
  all_goals (unfold Pure.cutKeep; split_ifs <;> omega)

prove_correct shownWidth by
  velvet_vcgen [shownWidth] with (expose_names; try finish)
  all_goals (unfold Pure.shownWidth; split_ifs <;> omega)

prove_correct spotEightFit by
  velvet_vcgen [spotEightFit] with (expose_names; try finish)
  all_goals first
    | decide
    | (have h0 := ensures_4 0 (by decide)
       have h1 := ensures_4 1 (by decide)
       have h2 := ensures_4 2 (by decide)
       have h3 := ensures_4 3 (by decide)
       have h4 := ensures_4 4 (by decide)
       have h5 := ensures_4 5 (by decide)
       have h6 := ensures_4 6 (by decide)
       simp only [perRowChoice_eq, perRowChoices] at h0 h1 h2 h3 h4 h5 h6
       rcases ensures_5 with h | ⟨i, hi, hf, hc⟩
       · simp at h0 h1 h2 h3 h4 h5 h6; omega
       · have hs : i < 7 := by simpa using hi
         have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp [perRowChoice_eq, perRowChoices] at hf hc h0 h1 h2 h3 h4 h5 h6 <;> omega)

prove_correct spotSevenSkipped by
  velvet_vcgen [spotSevenSkipped] with (expose_names; try finish)
  all_goals first
    | decide
    | (have h0 := ensures_4 0 (by decide)
       have h1 := ensures_4 1 (by decide)
       have h2 := ensures_4 2 (by decide)
       have h3 := ensures_4 3 (by decide)
       have h4 := ensures_4 4 (by decide)
       have h5 := ensures_4 5 (by decide)
       have h6 := ensures_4 6 (by decide)
       simp only [perRowChoice_eq, perRowChoices] at h0 h1 h2 h3 h4 h5 h6
       rcases ensures_5 with h | ⟨i, hi, hf, hc⟩
       · simp at h0 h1 h2 h3 h4 h5 h6; omega
       · have hs : i < 7 := by simpa using hi
         have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp [perRowChoice_eq, perRowChoices] at hf hc h0 h1 h2 h3 h4 h5 h6 <;> omega)

prove_correct spotFourFit by
  velvet_vcgen [spotFourFit] with (expose_names; try finish)
  all_goals first
    | decide
    | (have h0 := ensures_4 0 (by decide)
       have h1 := ensures_4 1 (by decide)
       have h2 := ensures_4 2 (by decide)
       have h3 := ensures_4 3 (by decide)
       have h4 := ensures_4 4 (by decide)
       have h5 := ensures_4 5 (by decide)
       have h6 := ensures_4 6 (by decide)
       simp only [perRowChoice_eq, perRowChoices] at h0 h1 h2 h3 h4 h5 h6
       rcases ensures_5 with h | ⟨i, hi, hf, hc⟩
       · simp at h0 h1 h2 h3 h4 h5 h6; omega
       · have hs : i < 7 := by simpa using hi
         have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp [perRowChoice_eq, perRowChoices] at hf hc h0 h1 h2 h3 h4 h5 h6 <;> omega)

prove_correct spotNothingFits by
  velvet_vcgen [spotNothingFits] with (expose_names; try finish)
  all_goals first
    | decide
    | (have h0 := ensures_4 0 (by decide)
       have h1 := ensures_4 1 (by decide)
       have h2 := ensures_4 2 (by decide)
       have h3 := ensures_4 3 (by decide)
       have h4 := ensures_4 4 (by decide)
       have h5 := ensures_4 5 (by decide)
       have h6 := ensures_4 6 (by decide)
       simp only [perRowChoice_eq, perRowChoices] at h0 h1 h2 h3 h4 h5 h6
       rcases ensures_5 with h | ⟨i, hi, hf, hc⟩
       · simp at h0 h1 h2 h3 h4 h5 h6; omega
       · have hs : i < 7 := by simpa using hi
         have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp [perRowChoice_eq, perRowChoices] at hf hc h0 h1 h2 h3 h4 h5 h6 <;> omega)

prove_correct spotLeftwardColumn by
  velvet_vcgen [spotLeftwardColumn] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLeftwardColumn, Pure.column, Pure.slotColumn, margin, gap]; decide)

prove_correct spotShortLastRow by
  velvet_vcgen [spotShortLastRow] with (expose_names; try finish)
  all_goals (simp only [Pure.spotShortLastRow, Pure.rowLength]; decide)

prove_correct spotTurnAtRight by
  velvet_vcgen [spotTurnAtRight] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTurnAtRight, Pure.turnAt]; decide)

prove_correct spotTurnPastWidest by
  velvet_vcgen [spotTurnPastWidest] with (expose_names; try finish)
  all_goals first
    | decide
    | (rw [ensures_2]
       simp only [show ({ toList := [10, 46, 35, 22] } : Array Int).size = 3 + 1 from rfl]
       rw [widestEnd_succ _ 3 (by decide), widestEnd_succ _ 2 (by decide), widestEnd_succ _ 1 (by decide),
         widestEnd_succ _ 0 (by decide), widestEnd_zero]
       decide)

prove_correct spotTrackLabelCentred by
  velvet_vcgen [spotTrackLabelCentred] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTrackLabelCentred, Pure.trackLabelStart]; decide)

prove_correct spotNarrowLabelRoom by
  velvet_vcgen [spotNarrowLabelRoom] with (expose_names; try finish)
  all_goals (simp only [Pure.spotNarrowLabelRoom, Pure.labelRoom, margin, gap]; decide)

prove_correct spotTagDropsCount by
  velvet_vcgen [spotTagDropsCount] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTagDropsCount, Pure.tagShowsCount]; decide)
