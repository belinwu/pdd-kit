import «metro-rules.types»

/-! Unfolding lemmas for metro-rules.ts's widestEnd, which turnColumn's loop proof in metro-rules.proof.lean uses. -/

namespace MetroRules

theorem widestEnd_zero (ends : Array Int) : Pure.widestEnd ends 0 = margin := by
  rw [Pure.widestEnd]; simp

theorem widestEnd_succ (ends : Array Int) (k : Nat) (hk : k < ends.size) :
    Pure.widestEnd ends (k + 1) = if ends[k]! > Pure.widestEnd ends k then ends[k]! else Pure.widestEnd ends k := by
  rw [Pure.widestEnd]; simp [show ¬ (k + 1 > ends.size) by omega]

theorem perRowChoice_antitone (i j : Nat) (h : i ≤ j) : Pure.perRowChoice j ≤ Pure.perRowChoice i := by
  unfold Pure.perRowChoice perRowChoices
  split_ifs <;> omega

theorem perRowChoice_eq (j : Nat) :
    Pure.perRowChoice j = if j = 0 then (8 : Int) else if (j : Int) < perRowChoices then 7 - (j : Int) else 1 := by
  unfold Pure.perRowChoice; split_ifs <;> rfl

/-- After the loop, no choice of more stations than the chosen one fits. -/
theorem chosen_most (fits : Array Bool) (chosen : Int) (found : Bool) (pos j : Nat) (hj : ¬ j < fits.size)
    (h5 : ¬found = true → chosen = 1 ∧ ∀ i < j, ¬fits[i]! = true)
    (h6 : found = true → pos < j ∧ fits[pos]! = true ∧ Pure.perRowChoice pos = chosen ∧ ∀ i < pos, ¬fits[i]! = true) :
    ∀ i < fits.size, chosen < Pure.perRowChoice i → ¬fits[i]! = true := by
  intro i hi hc
  cases found with
  | false => exact (h5 (by simp)).2 i (by omega)
  | true =>
    obtain ⟨_, _, hp, hb⟩ := h6 rfl
    by_cases h : i < pos
    · exact hb i h
    · have := perRowChoice_antitone pos i (by omega)
      omega

/-- After the loop, the chosen number is one that fits, or 1 when none does. -/
theorem chosen_fits (fits : Array Bool) (chosen : Int) (found : Bool) (pos j : Nat) (hj : j ≤ fits.size)
    (h5 : ¬found = true → chosen = 1 ∧ ∀ i < j, ¬fits[i]! = true)
    (h6 : found = true → pos < j ∧ fits[pos]! = true ∧ Pure.perRowChoice pos = chosen ∧ ∀ i < pos, ¬fits[i]! = true) :
    chosen = 1 ∨ ∃ i < fits.size, fits[i]! = true ∧ Pure.perRowChoice i = chosen := by
  cases found with
  | false => exact Or.inl (h5 (by simp)).1
  | true =>
    obtain ⟨ha, hf, hp, _⟩ := h6 rfl
    exact Or.inr ⟨pos, by omega, hf, hp⟩

/-- The first choice that fits records where it is. -/
theorem chosen_first (fits : Array Bool) (found : Bool) (j : Nat) (a : Int) (chosen : Int)
    (if_cond : (!found && fits[j]!) = true)
    (h5 : ¬found = true → chosen = 1 ∧ ∀ i < j, ¬fits[i]! = true)
    (ha : a = Pure.perRowChoice j) :
    true = true → j < j + 1 ∧ fits[j]! = true ∧ Pure.perRowChoice j = a ∧ ∀ i < j, ¬fits[i]! = true := by
  intro _
  cases found with
  | true => simp at if_cond
  | false =>
    simp at if_cond
    exact ⟨by omega, if_cond, ha.symm, (h5 (by simp)).2⟩

theorem trackLabelStart_facts (a : Int) (spare : Nat) :
    Pure.trackLabelStart a spare > a ∧ Pure.trackLabelStart a spare - a - 1 ≤ spare ∧
    Pure.trackLabelStart a spare - a - 1 ≤ spare - (Pure.trackLabelStart a spare - a - 1) ∧
    spare - (Pure.trackLabelStart a spare - a - 1) ≤ Pure.trackLabelStart a spare - a - 1 + 1 := by
  unfold Pure.trackLabelStart; omega

end MetroRules

