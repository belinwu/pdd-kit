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

prove_correct column by
  velvet_vcgen [column] with (expose_names; try finish)
  all_goals (unfold Pure.column margin gap at *; split <;> (try intro k hk1 hk2 hk3) <;> omega)

prove_correct narrowMap by
  velvet_vcgen [narrowMap] with (expose_names; try finish)
  all_goals (unfold Pure.narrowMap margin; simp)

prove_correct labelRoom by
  velvet_vcgen [labelRoom] with (expose_names; try finish)
  all_goals (unfold Pure.labelRoom margin gap at *; split_ifs <;> omega)

prove_correct stubRoom by
  velvet_vcgen [stubRoom] with (expose_names; try finish)
  all_goals (unfold Pure.stubRoom margin at *; split_ifs <;> omega)

prove_correct turnColumn by
  velvet_vcgen [turnColumn] with (expose_names; try finish)
  all_goals (simp [margin])

prove_correct fitsWidth by
  velvet_vcgen [fitsWidth] with (expose_names; try finish)
  all_goals (unfold Pure.fitsWidth; simp)

prove_correct turnAt by
  velvet_vcgen [turnAt] with (expose_names; try finish)
  all_goals (unfold Pure.turnAt at *; split_ifs <;> simp_all)

prove_correct tagShowsCount by
  velvet_vcgen [tagShowsCount] with (expose_names; try finish)
  all_goals (unfold Pure.tagShowsCount; simp)

prove_correct trackLabelGap by
  velvet_vcgen [trackLabelGap] with (expose_names; try finish)
  all_goals (simp only [Pure.trackLabelGap] at *; omega)

prove_correct trackLabelWidth by
  velvet_vcgen [trackLabelWidth] with (expose_names; try finish)
  all_goals (unfold Pure.trackLabelWidth; split_ifs <;> omega)

prove_correct trackLabelStart by
  velvet_vcgen [trackLabelStart] with (expose_names; try finish)
  all_goals (simp only [Pure.trackLabelStart] at *; omega)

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
    | (
       have h0 := ensures_1 0 (by decide)
       simp [perRowChoice_eq, perRowChoices] at h0
       rcases ensures_2 with h | ⟨i, hi, hf, hc⟩
       · omega
       · have : i = 0 := by simp at hi; omega
         rcases this with rfl <;> simp [perRowChoice_eq, perRowChoices] at hf hc ⊢ <;> omega)

prove_correct spotSevenSkipped by
  velvet_vcgen [spotSevenSkipped] with (expose_names; try finish)
  all_goals first
    | decide
    | (
       have h1 := ensures_1 1 (by decide)
       simp [perRowChoice_eq, perRowChoices] at h1
       rcases ensures_2 with h | ⟨i, hi, hf, hc⟩
       · omega
       · have : i = 0 ∨ i = 1 := by simp at hi; omega
         rcases this with rfl | rfl <;> simp [perRowChoice_eq, perRowChoices] at hf hc ⊢ <;> omega)

prove_correct spotFourFit by
  velvet_vcgen [spotFourFit] with (expose_names; try finish)
  all_goals first
    | decide
    | (
       have h3 := ensures_1 3 (by decide)
       simp [perRowChoice_eq, perRowChoices] at h3
       rcases ensures_2 with h | ⟨i, hi, hf, hc⟩
       · omega
       · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
         rcases this with rfl | rfl | rfl | rfl <;> simp [perRowChoice_eq, perRowChoices] at hf hc ⊢ <;> omega)

prove_correct spotNothingFits by
  velvet_vcgen [spotNothingFits] with (expose_names; try finish)
  all_goals first
    | decide
    | (
       rcases ensures_2 with h | ⟨i, hi, hf, hc⟩
       · omega
       · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [perRowChoice_eq, perRowChoices] at hf hc ⊢ <;> omega)
