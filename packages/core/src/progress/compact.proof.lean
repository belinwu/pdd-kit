import «compact.def»
import «compact.spec»
import Mathlib.Tactic.IntervalCases

/-! Proofs of compact.ts. compactDrawing is one expression over its slots, so each promise is checked slot by slot:
`interval_cases` names each slot, `cd_simp` reads the piece there, and omega closes the arithmetic with the facts the
rules' contracts give (`cd_facts`). -/
set_option velvet.semantics.termination "total"
open Compact

prove_correct pieceAt by
  velvet_vcgen [pieceAt] with finish
prove_correct lineRun by
  velvet_vcgen [lineRun] with (expose_names; try finish)
  all_goals (unfold Pure.lineRun; split_ifs <;> rfl)
prove_correct gapColumn by
  velvet_vcgen [gapColumn] with (expose_names; try finish)
  all_goals (rw [gapColumn_eq])
prove_correct statusAt by
  velvet_vcgen [statusAt] with finish
prove_correct pickStatus by
  velvet_vcgen [pickStatus] with finish
prove_correct pickWords by
  velvet_vcgen [pickWords] with finish
prove_correct markPiece by
  velvet_vcgen [markPiece] with finish
prove_correct gapPiece by
  velvet_vcgen [gapPiece] with finish
prove_correct countAt by
  velvet_vcgen [countAt] with finish
prove_correct stringAt by
  velvet_vcgen [stringAt] with finish
prove_correct flagAt by
  velvet_vcgen [flagAt] with finish
prove_correct hookRowAt by
  velvet_vcgen [hookRowAt] with finish
prove_correct hookText by
  velvet_vcgen [hookText] with finish
prove_correct hookPiece by
  velvet_vcgen [hookPiece] with finish
prove_correct stagePiece by
  velvet_vcgen [stagePiece] with finish

set_option hygiene false in
macro "cd_simp" : tactic => `(tactic| simp only [Pure.compactDrawing, Pure.pieceAt, List.size_toArray, List.length_cons,
  List.length_nil, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMul,
  ↓reduceIte, Nat.reduceLT, Nat.lt_irrefl, mark_row, mark_col, mark_text, mark_tone, gap_row, gap_col, gap_col1, gap_col2,
  gap_col3, hook_col0, hook_col1, hook_col2, hook_text0, hook_text1, hook_text2, hook_tone0, hook_tone1, hook_tone2,
  stage_row, stage_col, stage_text, stage_tone, compactColumn_eq, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
  lineMarkOf_length, lineGlyph_length, gap_len1, gap_len2 (h := hp13), gap_len3, String.length_append, String.length_empty, Nat.cast_add, open_length, close_length, plan_length, prove_length, ship_length, natCast_eq])

set_option hygiene false in
macro "cd_facts" : tactic => `(tactic| (
  have hp := pitch_facts width (by omega)
  have hr := hookRows_spec redone redoneTexts (pitchFor width) width (by omega)
  have hc := hookRowCount_spec (hookRows redone redoneTexts (pitchFor width) width)
  have hrs : 0 ≤ runStation statuses ∧ runStation statuses < 8 := by
    have h := (runStation_spec statuses).1
    rcases h with ⟨h1, h2⟩
    rcases h2 with h2 | h2 <;> omega
  have hp13 : pitchFor width ≤ 13 := by omega
  have hra : ∀ k < 8, Pure.hookRowAt (hookRows redone redoneTexts (pitchFor width) width) k = (hookRows redone redoneTexts (pitchFor width) width)[k]! := by
    intro k hk; unfold Pure.hookRowAt; simp [hr.1, require_2, hk]
  have hsa : ∀ k < 8, Pure.stringAt redoneTexts k = redoneTexts[k]! := by
    intro k hk; unfold Pure.stringAt; simp [require_3, hk]
  have hca : ∀ k < 8, Pure.countAt redone k = redone[k]! := by
    intro k hk; unfold Pure.countAt; simp [require_2, hk]
  have hlt : ∀ k < 8, (hookRows redone redoneTexts (pitchFor width) width)[k]! < hookRowCount (hookRows redone redoneTexts (pitchFor width) width) := by
    intro k hk; exact hc.2.1 k (by rw [hr.1]; omega)
  have hstat : ∀ k : Int, Pure.statusAt statuses k ≠ "selected" := by
    intro k; unfold Pure.statusAt
    split_ifs with hk
    · rcases require_7 k.toNat (by omega) with h | h | h | h <;> rw [h] <;> decide
    · decide
  have hpick : ∀ k : Int, Pure.pickStatus statuses k ≠ "selected" := by
    intro k; unfold Pure.pickStatus
    simp only [require_1, ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs <;> first
      | decide
      | (rcases require_7 0 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 1 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 2 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 3 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 4 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 5 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 6 (by decide) with h | h | h | h <;> rw [h] <;> decide)
      | (rcases require_7 7 (by decide) with h | h | h | h <;> rw [h] <;> decide)
  have hshown : ∀ k < 8, ¬ Pure.hookRowAt (hookRows redone redoneTexts (pitchFor width) width) k ≥ 0 ∨
      2 + pitchFor width * k + 3 + ((Pure.stringAt redoneTexts k).length : Int) < width := by
    intro k hk
    rw [hra k hk, hsa k hk]
    by_cases h0 : (hookRows redone redoneTexts (pitchFor width) width)[k]! ≥ 0
    · right; exact ((hr.2.1 k (by omega)).mp h0).2
    · left; exact h0
  have hpr : pitchFor width * runStation statuses ≤ pitchFor width * 7 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hpr0 : 0 ≤ pitchFor width * runStation statuses := Int.mul_nonneg (by omega) (by omega)
  have hst := stagesShown_spec (pitchFor width) width (stageOf (runStation statuses)) (by omega)
  have hl := labelFor_spec (milestoneShortName (runStation statuses)) (Pure.pickWords words (runStation statuses)) (width - compactColumn (runStation statuses) (pitchFor width)) ascii (by rw [compactColumn_eq]; omega)
  simp only [compactColumn_eq] at hl))

set_option hygiene false in
macro "cd_min" : tactic => `(tactic| simp only [Pure.compactDrawing, Pure.pieceAt, List.size_toArray, List.length_cons,
  List.length_nil, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMul,
  ↓reduceIte, Nat.reduceLT, Nat.lt_irrefl, hook_row, hook_col0, hook_col1, hook_col2, hook_text1, compactColumn_eq, Nat.cast_ofNat])

set_option hygiene false in
macro "cd_min_all" : tactic => `(tactic| simp only [Pure.compactDrawing, Pure.pieceAt, List.size_toArray, List.length_cons,
  List.length_nil, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMul,
  ↓reduceIte, Nat.reduceLT, Nat.lt_irrefl, hook_row, hook_col0, hook_col1, hook_col2, hook_text1, compactColumn_eq, Nat.cast_ofNat] at *)

set_option hygiene false in
macro "rows8" : tactic => `(tactic| (
  have r0 := hlt 0 (by decide); have r1 := hlt 1 (by decide); have r2 := hlt 2 (by decide); have r3 := hlt 3 (by decide)
  have r4 := hlt 4 (by decide); have r5 := hlt 5 (by decide); have r6 := hlt 6 (by decide); have r7 := hlt 7 (by decide)
  have a0 := hra 0 (by decide); have a1 := hra 1 (by decide); have a2 := hra 2 (by decide); have a3 := hra 3 (by decide)
  have a4 := hra 4 (by decide); have a5 := hra 5 (by decide); have a6 := hra 6 (by decide); have a7 := hra 7 (by decide)))

set_option hygiene false in
macro "cd_close" : tactic => `(tactic| ((try split_ifs) <;> (try simp only [String.length_empty, Nat.cast_zero, String.length_append, Nat.cast_add, open_length, close_length, hookGlyph_length, natCast_eq, Nat.cast_ofNat, plan_length, prove_length, ship_length] at *) <;> (try split_ifs at *) <;> omega))

set_option hygiene false in
macro "hook_close" : tactic => `(tactic| (
  have s0 := hshown 0 (by decide); have s1 := hshown 1 (by decide); have s2 := hshown 2 (by decide); have s3 := hshown 3 (by decide)
  have s4 := hshown 4 (by decide); have s5 := hshown 5 (by decide); have s6 := hshown 6 (by decide); have s7 := hshown 7 (by decide)
  cd_close))

set_option maxHeartbeats 4000000 in
prove_correct compactDrawing by
  velvet_vcgen [compactDrawing] with (expose_names)
  all_goals cd_facts
  case ensures_1 => cd_simp; omega
  case ensures_2 => cd_simp
  case ensures_3 => cd_simp
  case ensures_4 => cd_simp
  case ensures_5 => cd_simp
  case ensures_6 => cd_simp
  case ensures_7 => intro k hk; interval_cases k <;> cd_simp <;> simp
  case ensures_8 => intro i hi; interval_cases i <;> cd_simp <;> cd_close
  case ensures_9 => intro i hi; interval_cases i <;> cd_simp <;> cd_close
  case ensures_10 =>
    intro i hi
    interval_cases i <;> cd_simp
    · split_ifs with h
      · have := hst.1 h; simp only [plan_length, natCast_eq, Nat.cast_ofNat]; omega
      · simp only [String.length_empty, Nat.cast_zero]; omega
    · split_ifs with h
      · have := hst.2.1 h; simp only [prove_length, natCast_eq, Nat.cast_ofNat]; omega
      · simp only [String.length_empty, Nat.cast_zero]; omega
    · split_ifs with h
      · have := hst.2.2.1 h; simp only [ship_length, natCast_eq, Nat.cast_ofNat]; omega
      · simp only [String.length_empty, Nat.cast_zero]; omega
  case ensures_11 => intro i hi; interval_cases i <;> cd_simp <;> (try simp only [hookText_eq]) <;> hook_close
  case ensures_12 => intro i hi; interval_cases i <;> cd_simp
  case ensures_13 => intro i hi; interval_cases i <;> cd_simp <;> (try simp only [gap_len2 (h := hp13)]) <;> cd_close
  case ensures_14 => intro i hi; interval_cases i <;> cd_simp
  case ensures_15 => cd_simp
  case ensures_16 => intro i hi; interval_cases i <;> cd_simp
  case ensures_17 =>
    intro i j hij hj
    have e1 := hst.2.2.2.1
    by_cases hpl : (stagesShown (pitchFor width) width (stageOf (runStation statuses))).plan = true <;>
    by_cases hpr : (stagesShown (pitchFor width) width (stageOf (runStation statuses))).prove = true <;>
    by_cases hsh : (stagesShown (pitchFor width) width (stageOf (runStation statuses))).ship = true <;>
    interval_cases j <;> interval_cases i <;> cd_simp <;> simp [hpl, hpr, hsh, natCast_eq] <;> (try have := e1 hpr hsh) <;> omega
  case ensures_18 =>
    intro i hi hne
    rows8
    interval_cases i <;> cd_min_all <;> (first | (have hge := hook_ge (hne := hne)) | (have hge := (hookText_ne_iff _ _ _ _).mp hne)) <;> simp only [a0, a1, a2, a3, a4, a5, a6, a7] at hge ⊢ <;> omega
  case ensures_19 =>
    intro a b hab hb h1 h2 hrow
    have hx := hr.2.2.2.1 a b hab (by omega)
    have ea := hra a (by omega)
    have eb := hra b (by omega)
    have ta := hsa a (by omega)
    interval_cases b <;> interval_cases a <;> cd_min_all <;>
      (have ga := (hookText_ne_iff _ _ _ _).mp h1) <;> (have gb := (hookText_ne_iff _ _ _ _).mp h2) <;>
      rw [hookText_shown _ _ _ _ ga] <;> simp only [String.length_append, hookGlyph_length, Nat.cast_add, natCast_eq] <;>
      rw [ea] at ga hrow <;> rw [eb] at gb hrow <;> rw [ta] <;> (have := hx ga (by omega)) <;> split_ifs <;> simp only [Nat.cast_ofNat] at * <;> omega
  case ensures_20 => intro k hk; interval_cases k <;> cd_simp <;> simp [hookText_eq] <;> split_ifs <;> simp
  case ensures_21 =>
    intro k hk
    have e1 := hra k hk
    have e2 := hsa k hk
    have e3 := hca k hk
    have e4 := hr.2.1 k (by omega)
    interval_cases k <;> cd_min <;> rw [hookText_not_empty_iff, e1, e2, e3] <;> simpa [natCast_eq] using e4
  case ensures_22 =>
    intro k hk hne
    interval_cases k <;> cd_min_all <;> exact ⟨hookText_shown _ _ _ _ ((hookText_ne_iff _ _ _ _).mp hne), by simp⟩
  case ensures_23 => cd_simp
  case ensures_25 => cd_simp
  case ensures_26 => cd_simp
  case ensures_24 => cd_simp; intro h; exact hl.2.1 (by simpa [natCast_eq] using h)
  case ensures_27 => intro k hk; interval_cases k <;> cd_simp <;> simp
  case ensures_28 => intro k hk; interval_cases k <;> cd_simp <;> simp
  case ensures_29 => intro k hk; interval_cases k <;> cd_simp <;> split_ifs <;> simp_all
  case ensures_30 => intro k hk; interval_cases k <;> cd_simp <;> simp [gap_tone]
  case ensures_31 => cd_simp; decide
  case ensures_32 => cd_simp; decide
  case ensures_33 => intro k hk; interval_cases k <;> cd_simp <;> split_ifs <;> simp_all
  case ensures_34 => intro i hi; have hs0 := hpick (runStation statuses); interval_cases i <;> cd_simp <;> split_ifs <;> simp_all
  case ensures_35 => intro i hi; interval_cases i <;> cd_simp <;> split_ifs <;> decide
  case ensures_36 => intro hc; cd_simp; simp [hc]
  case ensures_37 => intro hc k hk; interval_cases k <;> cd_simp <;> simp only [gap_text1 (hc := hc), gap_text3 (hc := hc), ge_iff_le] <;> simp
  case ensures_38 => intro hc k hk; interval_cases k <;> cd_simp <;> simp [hc]

set_option hygiene false in
macro "spot_simp" : tactic => `(tactic| simp only [Pure.compactDrawing, Pure.pieceAt, List.size_toArray, List.length_cons,
  List.length_nil, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMul,
  ↓reduceIte, Nat.reduceLT, Nat.lt_irrefl, mark_row, mark_col, mark_text, mark_tone, hook_col0, hook_col1, hook_col2,
  hook_text0, hook_text1, hook_text2, compactColumn_eq, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one])

/-- The station state A's run is at: the reviewers, the third. -/
theorem runAt_stateA : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = 2 := by
  have h := runStation_spec #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"]
  simp only [List.size_toArray, List.length_cons, List.length_nil] at h
  obtain ⟨⟨h0, h1⟩, h3, -, -⟩ := h
  obtain ⟨hlt, hnow, hbef⟩ := h3 ⟨2, by decide, by decide⟩
  have : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] ≤ 2 := by
    by_contra hc
    exact absurd (hbef 2 (by omega)) (by decide)
  have e : runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = 0 ∨
      runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = 1 ∨
      runStation #["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"] = 2 := by omega
  rcases e with e | e | e
  · rw [e] at hnow; simp at hnow
  · rw [e] at hnow; simp at hnow
  · exact e

set_option hygiene false in
macro "spot_pitch" : tactic => `(tactic| (
  have hp := pitchFor_spec 40
  have h4 : pitchFor 40 = 4 := by omega
  have hp20 := pitchFor_spec 20
  have h2 : pitchFor 20 = 2 := by omega))

/-- State A's hook rows at 40 columns: intent has none, and the contracts' stands on a row. -/
theorem hooks_stateA :
    ¬ (hookRows #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40)[0]! ≥ 0 ∧
      (hookRows #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40)[1]! ≥ 0 ∧
      (hookRows #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40).size = 8 := by
  have hr := hookRows_spec #[0, 1, 0, 0, 0, 0, 0, 0] #["0", "1", "0", "0", "0", "0", "0", "0"] 4 40 rfl
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd] at hr
  have r0 := hr.2.1 0 (by decide)
  have r1 := hr.2.1 1 (by decide)
  have l : ("1" : String).length = 1 := by decide
  have l0 : ("0" : String).length = 1 := by decide
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.cast_ofNat, l, l0, Nat.cast_one,
    Nat.cast_zero] at r0 r1
  exact ⟨fun h => absurd (r0.mp h).1 (by decide), r1.mpr (by decide), hr.1⟩

set_option hygiene false in
macro "spot_hooks" : tactic => `(tactic| (
  simp only [h4, hookText_eq, Pure.hookRowAt, hooks_stateA.2.2, Nat.reduceLT, ↓reduceIte, Pure.stringAt, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
    hooks_stateA.1, hooks_stateA.2.1, (hookGlyph_spec false).1, Bool.false_eq_true]))

prove_correct spotReviewersMarkColumn by
  velvet_vcgen [spotReviewersMarkColumn] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotReviewersMarkColumn]; spot_simp; simp only [h4]; try decide)

prove_correct spotReviewersMarkText by
  velvet_vcgen [spotReviewersMarkText] with (expose_names)
  all_goals (simp only [Pure.spotReviewersMarkText]; spot_simp; simp [Pure.statusAt, (lineMarkOf_spec "now" false).2.1 rfl])

prove_correct spotShipColumnNarrowest by
  velvet_vcgen [spotShipColumnNarrowest] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotShipColumnNarrowest]; spot_simp; simp only [h2]; try decide)

prove_correct spotContractsHookText by
  velvet_vcgen [spotContractsHookText] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotContractsHookText]; spot_simp; spot_hooks; try decide)

prove_correct spotContractsHookColumn by
  velvet_vcgen [spotContractsHookColumn] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotContractsHookColumn]; spot_simp; simp only [h4]; try decide)

prove_correct spotIntentHookText by
  velvet_vcgen [spotIntentHookText] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotIntentHookText]; spot_simp; spot_hooks)

prove_correct spotLabelColumn by
  velvet_vcgen [spotLabelColumn] with (expose_names)
  all_goals (spot_pitch; simp only [Pure.spotLabelColumn]; spot_simp; simp only [runAt_stateA, h4]; try decide)

prove_correct spotLabelName by
  velvet_vcgen [spotLabelName] with (expose_names)
  all_goals (
    spot_pitch
    simp only [Pure.spotLabelName]; spot_simp
    simp only [runAt_stateA, h4, Int.reduceToNat, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [show Pure.pickWords #[#["done"], #["done", "redone ×1"], #["now", "try 2 of 5"], #["to do"], #["to do"], #["to do"], #["to do"], #["to do"]] 2
        = #["now", "try 2 of 5"] from by unfold Pure.pickWords; simp]
    have hl := labelFor_spec (milestoneShortName 2) #["now", "try 2 of 5"] (40 - (2 + 4 * 2)) false (by decide)
    rw [hl.2.1 (by rw [milestoneShortName_spec]; decide), milestoneShortName_spec]; decide)

prove_correct spotSelectedTone by
  velvet_vcgen [spotSelectedTone] with (expose_names)
  all_goals (simp only [Pure.spotSelectedTone]; spot_simp; try simp [Pure.statusAt])

prove_correct spotUnselectedTone by
  velvet_vcgen [spotUnselectedTone] with (expose_names)
  all_goals (simp only [Pure.spotUnselectedTone]; spot_simp; try simp [Pure.statusAt])

prove_correct spotNoBracketWithColour by
  velvet_vcgen [spotNoBracketWithColour] with (expose_names)
  all_goals (simp only [Pure.spotNoBracketWithColour]; spot_simp; try simp)
