import «graph-rules.types»

/-! Unfolding lemmas for graph-rules.ts's counting functions, which the loop proofs in graph-rules.proof.lean use. -/

namespace GraphRules

theorem jumpsInto_zero (ms : Array Int) (legal : Array Bool) (m : Int) : Pure.jumpsInto ms legal m 0 = 0 := by
  rw [Pure.jumpsInto]; simp

theorem jumpsInto_succ (ms : Array Int) (legal : Array Bool) (m : Int) (k : Nat) (hk : k < ms.size) :
    Pure.jumpsInto ms legal m (k + 1) = Pure.jumpsInto ms legal m k + (if Pure.isJump ms legal k ∧ ms[k]! = m then 1 else 0) := by
  rw [Pure.jumpsInto]; simp [show ¬ (k + 1 > ms.size) by omega]

theorem jumpsOutOf_zero (ms : Array Int) (legal : Array Bool) (m : Int) : Pure.jumpsOutOf ms legal m 0 = 0 := by
  rw [Pure.jumpsOutOf]; simp

theorem jumpsOutOf_succ (ms : Array Int) (legal : Array Bool) (m : Int) (k : Nat) (hk : k < ms.size) :
    Pure.jumpsOutOf ms legal m (k + 1) = Pure.jumpsOutOf ms legal m k + (if Pure.isJump ms legal k ∧ ms[k - 1]! = m then 1 else 0) := by
  rw [Pure.jumpsOutOf]
  simp only [show ¬ (k + 1 ≤ 0 ∨ k + 1 > ms.size) by omega, if_false, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
  congr 1
  by_cases h : Pure.isJump ms legal k = true
  · have hk1 : 1 ≤ k := by simp [Pure.isJump] at h; omega
    simp [h, show k + 1 ≥ 2 by omega]
  · simp [h]

theorem jumpsOutOf_pos (ms : Array Int) (legal : Array Bool) (m : Int) (k : Nat) (h : 0 < Pure.jumpsOutOf ms legal m k) : 0 < k := by
  cases k with
  | zero => rw [jumpsOutOf_zero] at h; omega
  | succ n => omega

theorem jumpsOutOf_pred (ms : Array Int) (legal : Array Bool) (m : Int) (k : Nat) (hk : 0 < k) (hks : k ≤ ms.size) :
    Pure.jumpsOutOf ms legal m k = Pure.jumpsOutOf ms legal m (k - 1) + (if Pure.isJump ms legal (k - 1) ∧ ms[k - 1 - 1]! = m then 1 else 0) := by
  have h := jumpsOutOf_succ ms legal m (k - 1) (by omega)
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

theorem roundStart_le_size (ms : Array Int) (n : Nat) : Pure.roundStart ms n ≤ ms.size := by
  induction n with
  | zero => rw [roundStart_zero]; omega
  | succ k ih =>
    rw [Pure.roundStart]
    split_ifs <;> simp_all <;> omega

theorem roundStart_planning (ms : Array Int) (n : Nat) (h : 1 ≤ Pure.roundStart ms n) :
    ms[Pure.roundStart ms n - 1]! < 5 := by
  induction n with
  | zero => rw [roundStart_zero] at h; omega
  | succ k ih =>
    rw [Pure.roundStart] at h ⊢
    split_ifs at h ⊢ with h1 h2 <;> simp_all

theorem roundStart_after (ms : Array Int) (n k : Nat) (hn : n ≤ ms.size) (hr : Pure.roundStart ms n ≤ k) (hk : k < n) :
    ms[k]! ≥ 5 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Pure.roundStart] at hr
    simp only [Nat.add_sub_cancel] at hr
    split_ifs at hr with h1 h2
    · omega
    · omega
    · by_cases hkm : k = m
      · subst hkm; omega
      · exact ih (by omega) hr (by omega)

theorem roundStart_outside (ms : Array Int) (n : Nat) (h : n ≤ 0 ∨ n > ms.size) : Pure.roundStart ms n = 0 := by
  rw [Pure.roundStart, if_pos h]

theorem repairsBetween_self (repairs : Array Bool) (s : Nat) : Pure.repairsBetween repairs s s = 0 := by
  rw [Pure.repairsBetween]; simp

theorem repairsBetween_succ (repairs : Array Bool) (s k : Nat) (hs : s ≤ k) (hk : k < repairs.size) :
    Pure.repairsBetween repairs s (k + 1) = Pure.repairsBetween repairs s k + (if repairs[k]! then 1 else 0) := by
  rw [Pure.repairsBetween]; simp [show ¬ (k + 1 > repairs.size) by omega, show ¬ (k + 1 ≤ s) by omega]

theorem foldStart_found (ms : Array Int) (legal : Array Bool) (m a seen : Int) (k : Nat) (found : Bool)
    (h_loop : k < ms.size) (h_size : legal.size = ms.size)
    (if_cond_1 : (decide (1 ≤ k) && legal[k]! && decide (ms[k]! < ms[k - 1]!) && decide (ms[k - 1]! = m)) = true)
    (if_cond_2 : (!found && decide (seen = a - 3)) = true)
    (invariant_5 : seen = Pure.jumpsOutOf ms legal m k) :
    True → 1 ≤ k ∧ k < k + 1 ∧ Pure.isJump ms legal k = true ∧ ms[k - 1]! = m ∧ Pure.jumpsOutOf ms legal m k = a - 3 := by
  intro _
  have h2 : seen = a - 3 := by
    revert if_cond_2
    cases found <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at if_cond_1
  obtain ⟨⟨⟨hk1, hl⟩, hlt⟩, hm⟩ := if_cond_1
  refine ⟨hk1, by omega, ?_, hm, by omega⟩
  unfold Pure.isJump
  simp only [decide_eq_true_eq]
  exact ⟨hk1, h_loop, by omega, hl, hlt⟩

theorem lastTryIn_zero (flags : Array Bool) (tries : Array Int) : Pure.lastTryIn flags tries 0 = 0 := by
  rw [Pure.lastTryIn]; simp

theorem lastTryIn_succ (flags : Array Bool) (tries : Array Int) (k : Nat) (hk : k < flags.size) (ht : k < tries.size) :
    Pure.lastTryIn flags tries (k + 1) = if flags[k]! then tries[k]! else Pure.lastTryIn flags tries k := by
  rw [Pure.lastTryIn]; simp [show ¬ (k + 1 > flags.size) by omega, show ¬ (k + 1 > tries.size) by omega]

end GraphRules
