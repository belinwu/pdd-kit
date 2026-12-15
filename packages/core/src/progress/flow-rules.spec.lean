import «flow-rules.types»

/-! Lemmas for flow-rules.ts's recursive helpers, which the proofs in flow-rules.proof.lean use. -/

namespace FlowRules

theorem halfOf_bounds (n : Nat) : 2 * Pure.halfOf n ≤ n ∧ (n : Int) ≤ 2 * Pure.halfOf n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Pure.halfOf]
    by_cases h : n ≤ 1
    · simp [h]
    · simp [h]
      have := ih (n - 2) (by omega)
      omega

theorem rowsBefore_zero (heights : Array Int) : Pure.rowsBefore heights 0 = 0 := by
  rw [Pure.rowsBefore]; simp

theorem rowsBefore_succ (heights : Array Int) (k : Nat) (hk : k < heights.size) :
    Pure.rowsBefore heights (k + 1) = Pure.rowsBefore heights k + heights[k]! := by
  rw [Pure.rowsBefore]; simp [show ¬ (k + 1 > heights.size) by omega]

theorem boxLeft_spec (axis free : Int) (len : Nat) :
    Pure.boxLeft axis len free ≥ free ∧
    Pure.boxLeft axis len free = (if axis - Pure.halfOf len ≥ free then axis - Pure.halfOf len else free) ∧
    (Pure.boxLeft axis len free = free ∨
      (2 * (axis - Pure.boxLeft axis len free) ≤ (len : Int) ∧ (len : Int) ≤ 2 * (axis - Pure.boxLeft axis len free) + 1)) := by
  have hb := halfOf_bounds len
  unfold Pure.boxLeft
  dsimp only
  split_ifs <;> omega

end FlowRules
