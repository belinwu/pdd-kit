import «graph-rules.types»

/-! Unfolding lemmas for graph-rules.ts's counting functions, which the loop proofs in graph-rules.proof.lean use. -/

namespace GraphRules

theorem jumpsInto_zero (ms : Array Int) (m : Int) : Pure.jumpsInto ms m 0 = 0 := by
  rw [Pure.jumpsInto]; simp

theorem jumpsInto_succ (ms : Array Int) (m : Int) (k : Nat) (hk : k < ms.size) :
    Pure.jumpsInto ms m (k + 1) = Pure.jumpsInto ms m k + (if Pure.isJump ms k ∧ ms[k]! = m then 1 else 0) := by
  rw [Pure.jumpsInto]; simp [show ¬ (k + 1 > ms.size) by omega]

theorem jumpsOutOf_zero (ms : Array Int) (m : Int) : Pure.jumpsOutOf ms m 0 = 0 := by
  rw [Pure.jumpsOutOf]; simp

theorem jumpsOutOf_succ (ms : Array Int) (m : Int) (k : Nat) (hk : k < ms.size) :
    Pure.jumpsOutOf ms m (k + 1) = Pure.jumpsOutOf ms m k + (if Pure.isJump ms k ∧ ms[k - 1]! = m then 1 else 0) := by
  rw [Pure.jumpsOutOf]; simp [show ¬ (k + 1 > ms.size) by omega, show k + 1 - 2 = k - 1 by omega]

theorem jumpsOutOf_pos (ms : Array Int) (m : Int) (k : Nat) (h : 0 < Pure.jumpsOutOf ms m k) : 0 < k := by
  cases k with
  | zero => rw [jumpsOutOf_zero] at h; omega
  | succ n => omega

theorem jumpsOutOf_pred (ms : Array Int) (m : Int) (k : Nat) (hk : 0 < k) (hks : k ≤ ms.size) :
    Pure.jumpsOutOf ms m k = Pure.jumpsOutOf ms m (k - 1) + (if Pure.isJump ms (k - 1) ∧ ms[k - 1 - 1]! = m then 1 else 0) := by
  have h := jumpsOutOf_succ ms m (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h
  exact h

theorem roundStart_zero (ms : Array Int) : Pure.roundStart ms 0 = 0 := by
  rw [Pure.roundStart]; simp

theorem roundStart_succ (ms : Array Int) (k : Nat) (hk : k < ms.size) :
    Pure.roundStart ms (k + 1) = if ms[k]! < 5 then k + 1 else Pure.roundStart ms k := by
  rw [Pure.roundStart]; simp [show ¬ (k + 1 > ms.size) by omega]

theorem roundStart_le (ms : Array Int) (n : Nat) : Pure.roundStart ms n ≤ n := by
  induction n with
  | zero => rw [roundStart_zero]
  | succ k ih =>
    rw [Pure.roundStart]
    split_ifs <;> simp_all <;> omega

theorem repairsBetween_self (repairs : Array Bool) (s : Nat) : Pure.repairsBetween repairs s s = 0 := by
  rw [Pure.repairsBetween]; simp

theorem repairsBetween_succ (repairs : Array Bool) (s k : Nat) (hs : s ≤ k) (hk : k < repairs.size) :
    Pure.repairsBetween repairs s (k + 1) = Pure.repairsBetween repairs s k + (if repairs[k]! then 1 else 0) := by
  rw [Pure.repairsBetween]; simp [show ¬ (k + 1 > repairs.size) by omega, show ¬ (k + 1 ≤ s) by omega]

theorem found_step (ms : Array Int) (m a seen : Int) (k : Nat) (h_loop : k < ms.size)
    (h1 : (decide (1 ≤ k) && decide (ms[k]! < ms[k - 1]!) && decide (ms[k - 1]! = m)) = true)
    (h5 : seen = Pure.jumpsOutOf ms m k) (h2 : seen = a - 3) :
    k < k + 1 ∧ Pure.isJump ms k = true ∧ ms[k - 1]! = m ∧ Pure.jumpsOutOf ms m k = a - 3 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨by omega, ?_, h1.2, by omega⟩
  unfold Pure.isJump
  simp only [decide_eq_true_eq]
  omega

theorem foldStart_found (ms : Array Int) (m a seen : Int) (k : Nat) (found : Bool) (h_loop : k < ms.size)
    (if_cond_1 : (decide (1 ≤ k) && decide (ms[k]! < ms[k - 1]!) && decide (ms[k - 1]! = m)) = true)
    (if_cond_2 : (!found && decide (seen = a - 3)) = true)
    (invariant_5 : seen = Pure.jumpsOutOf ms m k) :
    True → k < k + 1 ∧ Pure.isJump ms k = true ∧ ms[k - 1]! = m ∧ Pure.jumpsOutOf ms m k = a - 3 := by
  intro _
  have h2 : seen = a - 3 := by
    revert if_cond_2
    cases found <;> simp
  exact found_step ms m a seen k h_loop if_cond_1 invariant_5 h2

end GraphRules
