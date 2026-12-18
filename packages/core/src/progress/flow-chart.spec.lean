import «flow-chart.types»
import LemmaScript.JSString

/-!
Lemmas about flow-chart.ts's rows of parts: a part put at or past a row's end keeps the row in order; a part put in
both styles alike keeps the two styles one row; and the recursive predicates on rows (in order, paired, quiet, shows,
their text) read as statements about each part.
-/

namespace FlowChart

theorem append_get_lt (row : Array Part) (x : Part) (j : Nat) (h : j < row.size) : (row ++ #[x])[j]! = row[j]! := by
  rw [getElem!_pos (row ++ #[x]) j (by simp; omega), getElem!_pos row j h]
  simp [Array.getElem_push_lt h]

theorem append_get_last (row : Array Part) (x : Part) : (row ++ #[x])[row.size]! = x := by
  rw [getElem!_pos (row ++ #[x]) row.size (by simp)]
  simp

theorem orderedFrom_append (row : Array Part) (x : Part) (hx : row.size = 0 ∨ Pure.rowEnd row ≤ x.col) :
    ∀ n k : Nat, row.size - k = n → Pure.orderedFrom row k = true → Pure.orderedFrom (row ++ #[x]) k = true := by
  intro n
  induction n with
  | zero =>
    intro k hk _
    rw [Pure.orderedFrom]; simp; omega
  | succ n ih =>
    intro k hk h
    rw [Pure.orderedFrom]
    by_cases hlast : k + 1 = row.size
    · have hs : ¬ (k + 1 ≥ (row ++ #[x]).size) := by simp; omega
      simp only [hs, ite_false]
      rw [append_get_lt row x k (by omega), show k + 1 = row.size from hlast, append_get_last]
      have hend : Pure.rowEnd row = (row[k]!).col + ((row[k]!).text).length := by
        rw [Pure.rowEnd]; simp [show row.size ≠ 0 by omega, show row.size - 1 = k by omega]
      have h2 : Pure.orderedFrom (row ++ #[x]) (row.size) = true := by rw [Pure.orderedFrom]; simp
      rcases hx with hx | hx
      · omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, h2⟩
    · have hlt : k + 1 < row.size := by omega
      have hs : ¬ (k + 1 ≥ (row ++ #[x]).size) := by simp; omega
      simp only [hs, ite_false]
      rw [Pure.orderedFrom] at h
      simp only [show ¬ (k + 1 ≥ row.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [append_get_lt row x k (by omega), append_get_lt row x (k + 1) hlt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, ih (k + 1) (by omega) h.2⟩

theorem orderedFrom_le_last (row : Array Part) :
    ∀ n k : Nat, row.size - k = n → k < row.size → Pure.orderedFrom row k = true → (row[k]!).col ≤ (row[row.size - 1]!).col := by
  intro n
  induction n with
  | zero => intro k hk hlt _; omega
  | succ n ih =>
    intro k hk hlt h
    by_cases hl : k + 1 = row.size
    · rw [show row.size - 1 = k by omega]
    · rw [Pure.orderedFrom] at h
      simp only [show ¬ (k + 1 ≥ row.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih (k + 1) (by omega) (by omega) h.2
      have : (0 : Int) ≤ ((row[k]!).text).length := by omega
      omega

theorem rowEnd_empty : Pure.rowEnd #[] = 0 := by
  rw [Pure.rowEnd]; simp

theorem rowEnd_append (row : Array Part) (x : Part) : Pure.rowEnd (row ++ #[x]) = x.col + x.text.length := by
  rw [Pure.rowEnd]; simp

theorem rowEnd_nonneg (row : Array Part) (h : Pure.ordered row = true) : Pure.rowEnd row ≥ 0 := by
  unfold Pure.ordered at h
  simp only [decide_eq_true_eq] at h
  rw [Pure.rowEnd]
  split
  · omega
  · rename_i hs
    have hl := orderedFrom_le_last row _ 0 rfl (by omega) h.2
    rcases h.1 with h1 | h1
    · omega
    · have : (0 : Int) ≤ ((row[row.size - 1]!).text).length := by omega
      omega

theorem ordered_append (row : Array Part) (x : Part) (h : Pure.ordered row = true)
    (hx : Pure.rowEnd row ≤ x.col) (h0 : x.col ≥ 0) : Pure.ordered (row ++ #[x]) = true := by
  unfold Pure.ordered at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨?_, orderedFrom_append row x (Or.inr hx) _ 0 rfl h.2⟩
  right
  by_cases hs : row.size = 0
  · have : (row ++ #[x])[0]! = x := by rw [show 0 = row.size by omega]; exact append_get_last row x
    rw [this]; exact h0
  · rw [append_get_lt row x 0 (by omega)]
    rcases h.1 with h1 | h1
    · omega
    · exact h1

theorem ordered_empty : Pure.ordered #[] = true := by
  unfold Pure.ordered; rw [Pure.orderedFrom]; simp

/-- A row in order: each part ends at or before the next starts. -/
theorem ordered_step (row : Array Part) (h : Pure.ordered row = true) :
    ∀ k : Nat, k + 1 < row.size → (row[k]!).col + ((row[k]!).text).length ≤ (row[k + 1]!).col := by
  unfold Pure.ordered at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have main : ∀ n k : Nat, row.size - k = n → Pure.orderedFrom row k = true →
      ∀ j : Nat, k ≤ j → j + 1 < row.size → (row[j]!).col + ((row[j]!).text).length ≤ (row[j + 1]!).col := by
    intro n
    induction n with
    | zero => intro k hk _ j hj hj2; omega
    | succ n ih =>
      intro k hk hf j hj hj2
      rw [Pure.orderedFrom] at hf
      simp only [show ¬ (k + 1 ≥ row.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hf
      by_cases hjk : j = k
      · subst hjk; exact hf.1
      · exact ih (k + 1) (by omega) hf.2 j (by omega) hj2
  intro k hk
  exact main _ 0 rfl h.2 k (by omega) hk

/-- A row in order: its first part starts at column 0 or later. -/
theorem ordered_first (row : Array Part) (h : Pure.ordered row = true) (hs : 0 < row.size) : (row[0]!).col ≥ 0 := by
  unfold Pure.ordered at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h1 | h1
  · omega
  · exact h1

theorem pairedFrom_iff (u a : Array Part) :
    ∀ n k : Nat, u.size - k = n →
      (Pure.pairedFrom u a k = true ↔ ∀ j : Nat, k ≤ j → j < u.size → j < a.size ∧ Pure.samePart u[j]! a[j]! = true) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Pure.pairedFrom]
    simp only [show k ≥ u.size by omega, ite_true, true_iff]
    intro j hj hj2; omega
  | succ n ih =>
    intro k hk
    rw [Pure.pairedFrom]
    simp only [show ¬ (k ≥ u.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih (k + 1) (by omega)]
    constructor
    · intro h j hj hj2
      obtain ⟨h1, h2, h3⟩ := h
      by_cases hjk : j = k
      · subst hjk; exact ⟨h1, h2⟩
      · exact h3 j (by omega) hj2
    · intro h
      exact ⟨(h k (le_refl _) (by omega)).1, (h k (le_refl _) (by omega)).2, fun j hj hj2 => h j (by omega) hj2⟩

theorem paired_iff (u a : Array Part) :
    Pure.paired u a = true ↔ u.size = a.size ∧ ∀ j : Nat, j < u.size → Pure.samePart u[j]! a[j]! = true := by
  unfold Pure.paired
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [pairedFrom_iff u a _ 0 rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h2 j (Nat.zero_le _) hj).2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j _ hj => ⟨by omega, h2 j hj⟩⟩

theorem paired_append (u a : Array Part) (x y : Part) (h : Pure.paired u a = true) (hxy : Pure.samePart x y = true) :
    Pure.paired (u ++ #[x]) (a ++ #[y]) = true := by
  rw [paired_iff] at *
  obtain ⟨hs, hp⟩ := h
  refine ⟨by simp [hs], ?_⟩
  intro j hj
  simp at hj
  by_cases hjl : j < u.size
  · rw [append_get_lt u x j hjl, append_get_lt a y j (by omega)]; exact hp j hjl
  · have : j = u.size := by omega
    subst this
    rw [append_get_last, hs, append_get_last]; exact hxy

theorem paired_empty : Pure.paired #[] #[] = true := by
  rw [paired_iff]; simp

theorem wellRow_empty : Pure.wellRow { u := #[], a := #[] } = true := by
  unfold Pure.wellRow
  simp [ordered_empty, paired_empty]

theorem quietFrom_iff (u : Array Part) :
    ∀ n k : Nat, u.size - k = n → (Pure.quietFrom u k = true ↔ ∀ j : Nat, k ≤ j → j < u.size → (u[j]!).tone ≠ "selected") := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Pure.quietFrom]
    simp only [show k ≥ u.size by omega, ite_true, true_iff]
    intro j hj hj2; omega
  | succ n ih =>
    intro k hk
    rw [Pure.quietFrom]
    simp only [show ¬ (k ≥ u.size) by omega, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih (k + 1) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ j hj hj2
      by_cases hjk : j = k
      · subst hjk; exact h1
      · exact h2 j (by omega) hj2
    · intro h
      exact ⟨h k (le_refl _) (by omega), fun j hj hj2 => h j (by omega) hj2⟩

theorem showsFrom_iff (u : Array Part) :
    ∀ n k : Nat, u.size - k = n → (Pure.showsFrom u k = true ↔ ∃ j : Nat, k ≤ j ∧ j < u.size ∧ (u[j]!).tone = "selected") := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Pure.showsFrom]
    simp only [show k ≥ u.size by omega, ite_true, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hj2; omega
  | succ n ih =>
    intro k hk
    rw [Pure.showsFrom]
    simp only [show ¬ (k ≥ u.size) by omega, ite_false, Bool.or_eq_true, decide_eq_true_eq]
    rw [ih (k + 1) (by omega)]
    constructor
    · rintro (h | ⟨j, hj, hj2, hj3⟩)
      · exact ⟨k, le_refl _, by omega, h⟩
      · exact ⟨j, by omega, hj2, hj3⟩
    · rintro ⟨j, hj, hj2, hj3⟩
      by_cases hjk : j = k
      · subst hjk; exact Or.inl hj3
      · exact Or.inr ⟨j, by omega, hj2, hj3⟩

theorem quiet_iff (u : Array Part) : Pure.quietFrom u 0 = true ↔ ∀ j : Nat, j < u.size → (u[j]!).tone ≠ "selected" := by
  rw [quietFrom_iff u _ 0 rfl]
  exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩

theorem shows_iff (u : Array Part) : Pure.showsFrom u 0 = true ↔ ∃ j : Nat, j < u.size ∧ (u[j]!).tone = "selected" := by
  rw [showsFrom_iff u _ 0 rfl]
  exact ⟨fun ⟨j, _, h1, h2⟩ => ⟨j, h1, h2⟩, fun ⟨j, h1, h2⟩ => ⟨j, Nat.zero_le _, h1, h2⟩⟩

theorem textFrom_end (u : Array Part) (k : Nat) (h : k ≥ u.size) : Pure.textFrom u k = "" := by
  rw [Pure.textFrom]; simp [h]

theorem textFrom_append (u : Array Part) (x : Part) :
    ∀ n k : Nat, u.size - k = n → k ≤ u.size → Pure.textFrom (u ++ #[x]) k = Pure.textFrom u k ++ x.text := by
  intro n
  induction n with
  | zero =>
    intro k hk hk2
    have hku : k = u.size := by omega
    subst hku
    rw [Pure.textFrom, Pure.textFrom]
    simp only [show ¬ (u.size ≥ (u ++ #[x]).size) by simp, ite_false, ge_iff_le, le_refl, ite_true, String.empty_append]
    rw [append_get_last, Pure.textFrom]
    simp [textFrom_end u u.size (le_refl _)]
  | succ n ih =>
    intro k hk hk2
    have e1 : Pure.textFrom (u ++ #[x]) k = ((u ++ #[x])[k]!).text ++ Pure.textFrom (u ++ #[x]) (k + 1) := by
      have hs : ¬ (k ≥ (u ++ #[x]).size) := by simp; omega
      rw [Pure.textFrom]; simp only [hs, ite_false]
    have e2 : Pure.textFrom u k = (u[k]!).text ++ Pure.textFrom u (k + 1) := by
      have hs : ¬ (k ≥ u.size) := by omega
      rw [Pure.textFrom]; simp only [hs, ite_false]
    rw [e1, e2, append_get_lt u x k (by omega), ih (k + 1) (by omega) (by omega), String.append_assoc]

theorem natCast_form (n : Nat) : (Nat.cast n : Int) = NatCast.natCast n := rfl

theorem natCast_norm (n : Nat) : (NatCast.natCast n : Int) = (n : Int) := rfl

theorem slice_length_le (s : String) (a b : Int) : (JSString.slice s a b).length ≤ s.length := by
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  omega

theorem slice_prefix_le (s : String) (t : Int) (h : 0 ≤ t) : (NatCast.natCast (JSString.slice s 0 t).length : Int) ≤ t := by
  show ((JSString.slice s 0 t).length : Int) ≤ t
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  split_ifs <;> omega

end FlowChart

namespace FlowChart

/-- Part `n + k` of `parts`, read through partAt, when there is one. -/
theorem partAt_off (parts : Array Part) (n : Nat) (k : Int) (hk : 0 ≤ k) (h : n + k.toNat < parts.size) :
    Pure.partAt parts ((n : Int) + k) = parts[n + k.toNat]! := by
  unfold Pure.partAt
  have e : ((n : Int) + k).toNat = n + k.toNat := by omega
  rw [if_pos (by omega), e]

theorem partAt_nat (parts : Array Part) (n : Nat) (h : n < parts.size) : Pure.partAt parts (n : Int) = parts[n]! := by
  unfold Pure.partAt
  rw [if_pos (by omega)]
  simp

end FlowChart

-- Lemmas for the proofs of the rows' parts.

open FlowChart

namespace FlowChart

@[simp] theorem lit_len_0 : ("✓" : String).length = 1 := rfl
@[simp] theorem lit_len_1 : ("●" : String).length = 1 := rfl
@[simp] theorem lit_len_2 : ("○" : String).length = 1 := rfl
@[simp] theorem lit_len_3 : ("✗" : String).length = 1 := rfl
@[simp] theorem lit_len_4 : ("[x]" : String).length = 3 := rfl
@[simp] theorem lit_len_5 : ("[>]" : String).length = 3 := rfl
@[simp] theorem lit_len_6 : ("[ ]" : String).length = 3 := rfl
@[simp] theorem lit_len_7 : ("[!]" : String).length = 3 := rfl
@[simp] theorem lit_len_8 : ("x" : String).length = 1 := rfl
@[simp] theorem lit_len_9 : ("*" : String).length = 1 := rfl
@[simp] theorem lit_len_10 : ("o" : String).length = 1 := rfl
@[simp] theorem lit_len_11 : ("!" : String).length = 1 := rfl
@[simp] theorem lit_len_12 : ("=" : String).length = 1 := rfl
@[simp] theorem lit_len_13 : ("─" : String).length = 1 := rfl
@[simp] theorem lit_len_14 : ("." : String).length = 1 := rfl
@[simp] theorem lit_len_15 : ("┄" : String).length = 1 := rfl
@[simp] theorem lit_len_16 : ("|" : String).length = 1 := rfl
@[simp] theorem lit_len_17 : ("│" : String).length = 1 := rfl
@[simp] theorem lit_len_18 : (":" : String).length = 1 := rfl
@[simp] theorem lit_len_19 : ("┊" : String).length = 1 := rfl
@[simp] theorem lit_len_20 : ("+" : String).length = 1 := rfl
@[simp] theorem lit_len_21 : ("┌" : String).length = 1 := rfl
@[simp] theorem lit_len_22 : ("└" : String).length = 1 := rfl
@[simp] theorem lit_len_23 : ("├" : String).length = 1 := rfl
@[simp] theorem lit_len_24 : ("┤" : String).length = 1 := rfl
@[simp] theorem lit_len_25 : ("┼" : String).length = 1 := rfl
@[simp] theorem lit_len_26 : ("┐" : String).length = 1 := rfl
@[simp] theorem lit_len_27 : ("┘" : String).length = 1 := rfl
@[simp] theorem lit_len_28 : (">" : String).length = 1 := rfl
@[simp] theorem lit_len_29 : ("▶" : String).length = 1 := rfl
@[simp] theorem lit_len_30 : ("<" : String).length = 1 := rfl
@[simp] theorem lit_len_31 : ("◀" : String).length = 1 := rfl
@[simp] theorem lit_len_32 : ("<-" : String).length = 2 := rfl
@[simp] theorem lit_len_33 : ("↩" : String).length = 1 := rfl
@[simp] theorem lit_len_34 : ("-" : String).length = 1 := rfl
@[simp] theorem lit_len_35 : ("·" : String).length = 1 := rfl
@[simp] theorem lit_len_36 : ("×" : String).length = 1 := rfl
@[simp] theorem lit_len_37 : ("..." : String).length = 3 := rfl
@[simp] theorem lit_len_38 : ("…" : String).length = 1 := rfl
@[simp] theorem lit_len_39 : ("no" : String).length = 2 := rfl
@[simp] theorem lit_len_40 : ("edit" : String).length = 4 := rfl
@[simp] theorem lit_len_41 : (" yes" : String).length = 4 := rfl
@[simp] theorem lit_len_42 : (" proven" : String).length = 7 := rfl
@[simp] theorem lit_len_43 : ("repair" : String).length = 6 := rfl
@[simp] theorem lit_len_44 : (" repair" : String).length = 7 := rfl
@[simp] theorem lit_len_45 : ("s" : String).length = 1 := rfl
@[simp] theorem lit_len_46 : ("< " : String).length = 2 := rfl
@[simp] theorem lit_len_47 : ("[ " : String).length = 2 := rfl
@[simp] theorem lit_len_48 : (" >" : String).length = 2 := rfl
@[simp] theorem lit_len_49 : (" ]" : String).length = 2 := rfl
@[simp] theorem lit_len_50 : (" " : String).length = 1 := rfl
@[simp] theorem lit_len_51 : ("⟲ " : String).length = 2 := rfl
@[simp] theorem lit_len_52 : ("try " : String).length = 4 := rfl
@[simp] theorem lit_len_53 : (", " : String).length = 2 := rfl
@[simp] theorem lit_len_54 : ("redone " : String).length = 7 := rfl
@[simp] theorem lit_len_55 : (" stop" : String).length = 5 := rfl
@[simp] theorem lit_len_56 : (" stop " : String).length = 6 := rfl
@[simp] theorem lit_len_57 : ("blocked " : String).length = 8 := rfl
@[simp] theorem lit_len_58 : ("failed " : String).length = 7 := rfl
@[simp] theorem lit_len_59 : (" failed " : String).length = 8 := rfl
@[simp] theorem lit_len_60 : (" try again" : String).length = 10 := rfl
@[simp] theorem lit_len_61 : (": try again" : String).length = 11 := rfl
@[simp] theorem lit_len_62 : (": retry" : String).length = 7 := rfl
@[simp] theorem lit_len_63 : (": stop" : String).length = 6 := rfl
@[simp] theorem lit_len_64 : (" to " : String).length = 4 := rfl
@[simp] theorem lit_len_65 : ("?" : String).length = 1 := rfl
@[simp] theorem lit_len_66 : ("" : String).length = 0 := rfl
@[simp] theorem lit_len_67 : (": " : String).length = 2 := rfl
@[simp] theorem lit_len_68 : ("intent" : String).length = 6 := rfl
@[simp] theorem lit_len_69 : ("contracts" : String).length = 9 := rfl
@[simp] theorem lit_len_70 : ("reviewers" : String).length = 9 := rfl
@[simp] theorem lit_len_71 : ("plan" : String).length = 4 := rfl
@[simp] theorem lit_len_72 : ("approval" : String).length = 8 := rfl
@[simp] theorem lit_len_73 : ("code+proof" : String).length = 10 := rfl
@[simp] theorem lit_len_74 : ("security" : String).length = 8 := rfl
@[simp] theorem lit_len_75 : ("ship" : String).length = 4 := rfl
@[simp] theorem lit_len_76 : ("i" : String).length = 1 := rfl
@[simp] theorem lit_len_77 : ("con" : String).length = 3 := rfl
@[simp] theorem lit_len_78 : ("r" : String).length = 1 := rfl
@[simp] theorem lit_len_79 : ("p" : String).length = 1 := rfl
@[simp] theorem lit_len_80 : ("a" : String).length = 1 := rfl
@[simp] theorem lit_len_81 : ("cod" : String).length = 3 := rfl
@[simp] theorem lit_len_82 : ("se" : String).length = 2 := rfl
@[simp] theorem lit_len_83 : ("sh" : String).length = 2 := rfl
@[simp] theorem lit_len_84 : (" earlier" : String).length = 8 := rfl

end FlowChart

namespace FlowChart

@[simp] theorem put_size (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    (Pure.put row c t tn b s).size = row.size + 1 := by simp [Pure.put]

theorem put_get_lt (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Nat) (h : k < row.size) :
    (Pure.put row c t tn b s)[k]! = row[k]! := by unfold Pure.put; exact append_get_lt row _ k h

@[simp] theorem put_get_last (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    (Pure.put row c t tn b s)[row.size]! = { col := c, text := t, tone := tn, box := b, symbol := s } := by
  unfold Pure.put; exact append_get_last row _

@[simp] theorem put_rowEnd (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    Pure.rowEnd (Pure.put row c t tn b s) = c + t.length := by unfold Pure.put; exact rowEnd_append row _

theorem put_ordered (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (h : Pure.ordered row = true)
    (h1 : Pure.rowEnd row ≤ c) (h0 : 0 ≤ c) : Pure.ordered (Pure.put row c t tn b s) = true := by
  unfold Pure.put; exact ordered_append row _ h h1 h0

@[simp] theorem put2_u (row : Row2) (cU cA : Int) (tU tA tn : String) (b : Int) (s : Bool) :
    (Pure.put2 row cU cA tU tA tn b s).u = Pure.put row.u cU tU tn b s := rfl

@[simp] theorem put2_a (row : Row2) (cU cA : Int) (tU tA tn : String) (b : Int) (s : Bool) :
    (Pure.put2 row cU cA tU tA tn b s).a = Pure.put row.a cA tA tn b s := rfl

theorem wellRow_put2 (row : Row2) (cU cA : Int) (tU tA tn : String) (b : Int) (s : Bool) (h : Pure.wellRow row = true)
    (h1 : Pure.rowEnd row.u ≤ cU) (h2 : 0 ≤ cU) (h3 : Pure.rowEnd row.a ≤ cA) (h4 : 0 ≤ cA) (h5 : s = true ∨ tU = tA) :
    Pure.wellRow (Pure.put2 row cU cA tU tA tn b s) = true := by
  unfold Pure.wellRow at *
  simp only [decide_eq_true_eq] at *
  obtain ⟨hu, ha, hp⟩ := h
  refine ⟨put_ordered _ _ _ _ _ _ hu h1 h2, put_ordered _ _ _ _ _ _ ha h3 h4, ?_⟩
  simp only [put2_u, put2_a]
  unfold Pure.put
  apply paired_append _ _ _ _ hp
  unfold Pure.samePart
  rcases h5 with h5 | h5 <;> simp [h5]

theorem word2_eq (row : Row2) (t tn : String) (b : Int) :
    Pure.word2 row t tn b = Pure.put2 row (Pure.rowEnd row.u) (Pure.rowEnd row.a) t t tn b false := rfl

theorem symbol2_eq (row : Row2) (tU tA tn : String) (b : Int) :
    Pure.symbol2 row tU tA tn b = Pure.put2 row (Pure.rowEnd row.u) (Pure.rowEnd row.a) tU tA tn b true := rfl

theorem wellRow_ordered_u (row : Row2) (h : Pure.wellRow row = true) : Pure.ordered row.u = true := by
  unfold Pure.wellRow at h; simp only [decide_eq_true_eq] at h; exact h.1

theorem wellRow_ordered_a (row : Row2) (h : Pure.wellRow row = true) : Pure.ordered row.a = true := by
  unfold Pure.wellRow at h; simp only [decide_eq_true_eq] at h; exact h.2.1

end FlowChart


namespace FlowChart

theorem slice_one_len (s : String) (k : Nat) (h : k < s.length) : (JSString.slice s k (k + 1)).length = 1 := by
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  split_ifs <;> omega

theorem slice_append_left (s t : String) (q : Nat) (h : q < s.length) :
    JSString.slice (s ++ t) q (q + 1) = JSString.slice s q (q + 1) := by
  unfold JSString.slice
  simp only [String.length_append]
  have h1 : (if (q : Int) < 0 then max 0 (((s.length + t.length : Nat) : Int) + q) else min ((s.length + t.length : Nat) : Int) q).toNat = q := by
    split_ifs <;> omega
  have h2 : (if (q : Int) + 1 < 0 then max 0 (((s.length + t.length : Nat) : Int) + (q + 1)) else min ((s.length + t.length : Nat) : Int) (q + 1)).toNat = q + 1 := by
    split_ifs <;> omega
  have h3 : (if (q : Int) < 0 then max 0 ((s.length : Int) + q) else min (s.length : Int) q).toNat = q := by
    split_ifs <;> omega
  have h4 : (if (q : Int) + 1 < 0 then max 0 ((s.length : Int) + (q + 1)) else min (s.length : Int) (q + 1)).toNat = q + 1 := by
    split_ifs <;> omega
  rw [h1, h2, h3, h4]
  congr 1
  simp only [String.toList_append, Nat.add_sub_cancel_left]
  rw [List.drop_append_of_le_length (by rw [String.length_toList]; omega)]
  rw [List.take_append_of_le_length (by rw [List.length_drop, String.length_toList]; omega)]

theorem slice_append_last (s c : String) (h : c.length = 1) :
    JSString.slice (s ++ c) s.length (s.length + 1) = c := by
  unfold JSString.slice
  simp only [String.length_append, h]
  have h1 : (if (s.length : Int) < 0 then max 0 (((s.length + 1 : Nat) : Int) + s.length) else min ((s.length + 1 : Nat) : Int) s.length).toNat = s.length := by
    split_ifs <;> omega
  have h2 : (if (s.length : Int) + 1 < 0 then max 0 (((s.length + 1 : Nat) : Int) + (s.length + 1)) else min ((s.length + 1 : Nat) : Int) (s.length + 1)).toNat = s.length + 1 := by
    split_ifs <;> omega
  rw [h1, h2]
  simp only [String.toList_append, Nat.add_sub_cancel_left]
  rw [List.drop_append_of_le_length (by rw [String.length_toList]), List.drop_eq_nil_of_le (by rw [String.length_toList]), List.nil_append]
  rw [List.take_of_length_le (by rw [String.length_toList, h])]
  simp

theorem halfLength_bounds : ∀ n : Nat, ∀ len : Int, len.toNat = n → 0 ≤ len → 2 * Pure.halfLength len ≤ len ∧ len ≤ 2 * Pure.halfLength len + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro len hn h0
    rw [Pure.halfLength]
    split_ifs with h
    · omega
    · have := ih (len - 2).toNat (by omega) (len - 2) rfl (by omega)
      omega

end FlowChart


namespace FlowChart

@[simp] theorem withPart_size (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    (Pure.withPart row c t tn b s).size = row.size + 1 := by simp [Pure.withPart]

theorem withPart_get_lt (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Nat) (h : k < row.size) :
    (Pure.withPart row c t tn b s)[k]! = row[k]! := by unfold Pure.withPart; exact append_get_lt row _ k h

@[simp] theorem withPart_get_last (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    (Pure.withPart row c t tn b s)[row.size]! = { col := c, text := t, tone := tn, box := b, symbol := s } := by
  unfold Pure.withPart; exact append_get_last row _

/-- Part `k` of a row with a part put: one of the row's parts, the part put, or none. -/
theorem withPart_get (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Nat) :
    (Pure.withPart row c t tn b s)[k]! =
      if k < row.size then row[k]! else if k = row.size then { col := c, text := t, tone := tn, box := b, symbol := s } else default := by
  split_ifs with h1 h2
  · exact withPart_get_lt _ _ _ _ _ _ k h1
  · subst h2; exact withPart_get_last _ _ _ _ _ _
  · unfold Pure.withPart
    rw [getElem!_neg]
    simp; omega

@[simp] theorem withPart_rowEnd (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) :
    Pure.rowEnd (Pure.withPart row c t tn b s) = c + t.length := by unfold Pure.withPart; exact rowEnd_append row _

theorem withPart_ordered (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (h : Pure.ordered row = true)
    (h1 : Pure.rowEnd row ≤ c) (h0 : 0 ≤ c) : Pure.ordered (Pure.withPart row c t tn b s) = true := by
  unfold Pure.withPart; exact ordered_append row _ h h1 h0

theorem partAt_withPart_lt (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Int) (h0 : 0 ≤ k) (h : k < row.size) :
    Pure.partAt (Pure.withPart row c t tn b s) k = Pure.partAt row k := by
  unfold Pure.partAt
  simp only [withPart_size]
  rw [if_pos (by omega), if_pos (by omega), withPart_get_lt _ _ _ _ _ _ _ (by omega)]

theorem partAt_withPart_last (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Int) (h : k = row.size) :
    Pure.partAt (Pure.withPart row c t tn b s) k = { col := c, text := t, tone := tn, box := b, symbol := s } := by
  unfold Pure.partAt
  simp only [withPart_size]
  rw [if_pos (by omega), show k.toNat = row.size by omega, withPart_get_last]

end FlowChart

namespace FlowChart

theorem withPart_get_at (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Nat) (h : k = row.size) :
    (Pure.withPart row c t tn b s)[k]! = { col := c, text := t, tone := tn, box := b, symbol := s } := by
  subst h; exact withPart_get_last _ _ _ _ _ _

end FlowChart

namespace FlowChart

theorem partAt_get (parts : Array Part) (p : Int) (h0 : 0 ≤ p) (h : p < parts.size) : Pure.partAt parts p = parts[p.toNat]! := by
  unfold Pure.partAt
  rw [if_pos ⟨h0, h⟩]

end FlowChart

/-- Reads a part of a row built by putting parts: back through each put to the one that put it. -/
macro "dig" : tactic => `(tactic| repeat (first
  | rw [withPart_get_at _ _ _ _ _ _ _ (by first | omega | (simp only [withPart_size]; done) | (simp only [withPart_size]; omega))]
  | rw [withPart_get_lt _ _ _ _ _ _ _ (by first | omega | (simp only [withPart_size]; done) | (simp only [withPart_size]; omega))]))

macro "iom" : tactic => `(tactic| ((try simp only [Int.ofNat_eq_natCast, ← natCast_form] at *) <;> omega))

namespace FlowChart

theorem textFrom_withPart (row : Array Part) (c : Int) (t tn : String) (b : Int) (s : Bool) (k : Nat) (h : k ≤ row.size) :
    Pure.textFrom (Pure.withPart row c t tn b s) k = Pure.textFrom row k ++ t := by
  unfold Pure.withPart; exact textFrom_append row _ _ k rfl h

@[simp] theorem textFrom_self (row : Array Part) : Pure.textFrom row row.size = "" := textFrom_end row row.size (le_refl _)

@[simp] theorem textFrom_none : Pure.textFrom #[] 0 = "" := textFrom_end #[] 0 (by simp)

@[simp] theorem noParts_eq : Pure.noParts = #[] := rfl

end FlowChart

-- Lemmas for flowChart's proof: cleaning the boxes' and jumps' words keeps what the chart draws.
namespace FlowChart

theorem rowAt_get (rows : Array (Array Part)) (r : Int) (h0 : 0 ≤ r) (h : r < rows.size) : Pure.rowAt rows r = rows[r.toNat]! := by
  unfold Pure.rowAt
  rw [if_pos ⟨h0, h⟩]

/-- Cleaning a chart's boxes and jumps keeps what is picked. -/
theorem pickedIn_congr (pick : FlowPick) (b1 b2 : Array FlowBox) (j1 j2 : Array FlowJump) (i : Int)
    (hb : b1.size = b2.size) (hbf : ∀ q : Nat, q < b2.size → (b1[q]!).folded = (b2[q]!).folded)
    (hj : j1.size = j2.size) (hjb : ∀ q : Nat, q < j2.size → (j1[q]!).box = (j2[q]!).box) :
    Pure.pickedIn pick b1 j1 i = Pure.pickedIn pick b2 j2 i := by
  have hJ : (pick.jump ≥ 0 ∧ pick.jump < (j1.size : Int) ∧ (j1[pick.jump.toNat]!).box = i) ↔
      (pick.jump ≥ 0 ∧ pick.jump < (j2.size : Int) ∧ (j2[pick.jump.toNat]!).box = i) := by
    constructor
    · rintro ⟨a, b, c⟩; refine ⟨a, by omega, ?_⟩; rw [← hjb _ (by omega)]; exact c
    · rintro ⟨a, b, c⟩; refine ⟨a, by omega, ?_⟩; rw [hjb _ (by omega)]; exact c
  have hF : (Pure.foldPicked pick i = true ∧ i ≥ 0 ∧ i < (b1.size : Int) ∧ (b1[i.toNat]!).folded > 0) ↔
      (Pure.foldPicked pick i = true ∧ i ≥ 0 ∧ i < (b2.size : Int) ∧ (b2[i.toNat]!).folded > 0) := by
    constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨a, b, by omega, ?_⟩; rw [← hbf _ (by omega)]; exact d
    · rintro ⟨a, b, c, d⟩; refine ⟨a, b, by omega, ?_⟩; rw [hbf _ (by omega)]; exact d
  unfold Pure.pickedIn
  simp only [hF, hJ]

theorem jumpOk_congr (b1 b2 : Array FlowBox) (j1 j2 : Array FlowJump) (j : Int)
    (hb : b1.size = b2.size) (hj : j1.size = j2.size)
    (hjb : ∀ q : Nat, q < j2.size → (j1[q]!).box = (j2[q]!).box ∧ (j1[q]!).«from» = (j2[q]!).«from» ∧ (j1[q]!).«to» = (j2[q]!).«to») :
    Pure.jumpOk b1 j1 j = Pure.jumpOk b2 j2 j := by
  unfold Pure.jumpOk
  by_cases h1 : 0 ≤ j ∧ j < j2.size
  · have e := hjb j.toNat (by omega)
    simp only [e.1, e.2.1, e.2.2, hb, hj]
  · simp only [hb, hj, decide_eq_decide]
    constructor <;> (rintro ⟨a, b, -⟩; exact absurd ⟨a, b⟩ h1)

theorem boxFits_congr (b1 b2 : FlowBox) (i : Int) (h1 : b1.milestone = b2.milestone) (h2 : b1.status = b2.status)
    (h3 : b1.stageStatus = b2.stageStatus) (h4 : b1.redone = b2.redone) (h5 : b1.repairs = b2.repairs) (h6 : b1.folded = b2.folded) :
    Pure.boxFits b1 i = Pure.boxFits b2 i := by
  unfold Pure.boxFits; rw [h1, h2, h3, h4, h5, h6]

theorem boxLeftAt_congr (b1 b2 : FlowBox) (at' : FlowGeometry) (a : Bool) (h1 : b1.milestone = b2.milestone) (h2 : b1.status = b2.status) :
    Pure.boxLeftAt b1 at' a = Pure.boxLeftAt b2 at' a := by
  unfold Pure.boxLeftAt Pure.boxLength; rw [h1, h2]

end FlowChart

-- Lemmas for the proofs of the charts' loops.
namespace FlowChart

theorem push_get_lt {α : Type} [Inhabited α] (xs : Array α) (x : α) (j : Nat) (h : j < xs.size) : (xs.push x)[j]! = xs[j]! := by
  rw [getElem!_pos (xs.push x) j (by simp; omega), getElem!_pos xs j h]
  simp [Array.getElem_push_lt h]

theorem push_get_eq {α : Type} [Inhabited α] (xs : Array α) (x : α) (j : Nat) (h : j = xs.size) : (xs.push x)[j]! = x := by
  subst h
  rw [getElem!_pos (xs.push x) xs.size (by simp)]
  simp

theorem showsFrom_end (u : Array Part) (k : Nat) (h : k ≥ u.size) : Pure.showsFrom u k = false := by
  rw [Pure.showsFrom]; simp [h]

theorem showsFrom_step (u : Array Part) (k : Nat) (h : k < u.size) :
    Pure.showsFrom u k = (decide ((u[k]!).tone = "selected") || Pure.showsFrom u (k + 1)) := by
  rw [Pure.showsFrom]; simp [show ¬ k ≥ u.size by omega]

theorem halfLength_le_one (len : Int) (h : len ≤ 1) : Pure.halfLength len = 0 := by
  rw [Pure.halfLength]; simp [h]

theorem halfLength_mono (x y : Int) (h : x ≤ y) : Pure.halfLength x ≤ Pure.halfLength y := by
  by_cases hx : x ≤ 1
  · rw [halfLength_le_one x hx]
    by_cases hy : y ≤ 1
    · rw [halfLength_le_one y hy]
    · have := halfLength_bounds y.toNat y rfl (by omega); omega
  · have a := halfLength_bounds x.toNat x rfl (by omega)
    have b := halfLength_bounds y.toNat y rfl (by omega)
    omega

theorem jumpLabelLength_eq (m : Int) (c : String) (asc : Bool) :
    Pure.jumpLabelLength m c asc = ((if m = 2 ∨ m = 4 then 5 else 7) + if asc = true then 2 else 1) + ↑(if c = "" then 0 else 1 + c.length) + 1 := by
  unfold Pure.jumpLabelLength Pure.jumpWord; split_ifs <;> simp_all <;> iom

end FlowChart

namespace FlowChart

/-- With one thing picked at most, at most one box's part of the chart holds it. -/
theorem pickedIn_unique (pick : FlowPick) (boxes : Array FlowBox) (jumps : Array FlowJump) (q i : Int)
    (h1 : Pure.onePick pick = true) (hq : Pure.pickedIn pick boxes jumps q = true) (hi : Pure.pickedIn pick boxes jumps i = true) : q = i := by
  simp [Pure.onePick, Pure.pickedIn, Pure.boxPicked, Pure.foldPicked] at h1 hq hi
  omega

end FlowChart

-- Lemmas for the proof of the narrow chart's loop.
namespace FlowChart

theorem quiet_not_shows (u : Array Part) (h : Pure.quietFrom u 0 = true) : Pure.showsFrom u 0 = false := by
  rw [quiet_iff] at h
  cases hs : Pure.showsFrom u 0
  · rfl
  · obtain ⟨j, hj, ht⟩ := (shows_iff u).mp hs
    exact absurd ht (h j hj)

theorem not_shows_quiet (u : Array Part) (h : ¬ Pure.showsFrom u 0 = true) : Pure.quietFrom u 0 = true := by
  rw [quiet_iff]
  intro j hj ht
  exact h ((shows_iff u).mpr ⟨j, hj, ht⟩)

theorem shows_of_part (u : Array Part) (p : Nat) (hp : p < u.size) (h : (u[p]!).tone = "selected") : Pure.showsFrom u 0 = true :=
  (shows_iff u).mpr ⟨p, hp, h⟩

theorem wellRow_sizes (row : Row2) (h : Pure.wellRow row = true) : row.u.size = row.a.size := by
  unfold Pure.wellRow at h
  simp only [decide_eq_true_eq] at h
  exact ((paired_iff _ _).mp h.2.2).1

end FlowChart

-- Lemmas for the proofs of the narrow sections.
namespace FlowChart

/-- A picked jump is the only pick: no box, no fold and no earlier jump is picked with it. -/
theorem only_jump (pick : FlowPick) (i : Int) (j : Nat) (P : Prop) (R : Nat → Prop)
    (h1 : Pure.onePick pick = true) (h2 : 0 ≤ pick.jump ∧ pick.jump = ↑j) :
    ¬ (Pure.boxPicked pick i = true ∨ Pure.foldPicked pick i = true ∧ P ∨ ∃ q < j, Pure.jumpPicked pick ↑q = true ∧ R q) := by
  simp only [Pure.onePick, decide_eq_true_eq] at h1
  rintro (h | ⟨h, _⟩ | ⟨q, hq, h, _⟩)
  · simp only [Pure.boxPicked, decide_eq_true_eq] at h; omega
  · simp only [Pure.foldPicked, decide_eq_true_eq] at h; omega
  · simp only [Pure.jumpPicked, decide_eq_true_eq] at h; omega

/-- What a box's part of the chart holds, said pick by pick. -/
theorem pickedIn_iff (pick : FlowPick) (boxes : Array FlowBox) (jumps : Array FlowJump) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < boxes.size) :
    Pure.pickedIn pick boxes jumps i = true ↔
      (Pure.boxPicked pick i = true ∨ Pure.foldPicked pick i = true ∧ 0 < boxes[i.toNat]!.folded ∨
        ∃ q < jumps.size, Pure.jumpPicked pick ↑q = true ∧ jumps[q]!.box = i) := by
  unfold Pure.pickedIn
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Pure.jumpPicked]
  constructor
  · rintro (h | ⟨hf, _, _, hp⟩ | ⟨a, b, c⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hf, hp⟩)
    · exact Or.inr (Or.inr ⟨pick.jump.toNat, by omega, by omega, by rw [← c]⟩)
  · rintro (h | ⟨hf, hp⟩ | ⟨q, hq, ⟨a, b⟩, c⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hf, h0, h1, hp⟩)
    · refine Or.inr (Or.inr ⟨a, by omega, ?_⟩)
      rw [show pick.jump.toNat = q by omega]; exact c

end FlowChart

namespace FlowChart

theorem push_get_ite {α : Type} [Inhabited α] (xs : Array α) (x : α) (r : Nat) :
    (xs.push x)[r]! = if r < xs.size then xs[r]! else if r = xs.size then x else default := by
  split_ifs with h1 h2
  · exact push_get_lt xs x r h1
  · exact push_get_eq xs x r h2
  · rw [getElem!_neg]; simp; omega

theorem quiet_of_tones (u : Array Part) (h : ∀ k < u.size, (u[k]!).tone ≠ "selected") : Pure.quietFrom u 0 = true :=
  (quiet_iff u).mpr h

end FlowChart
