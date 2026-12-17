import «metro-map.types»

/-! Lemmas for metro-map.proof.lean: reading an array that grew by a push, and how long a string's slice from 0 is. -/

namespace MetroMap

/-- lsc writes a length compared with an integer as `NatCast.natCast`, which omega reads as a name of its own: this
rewrites it as the cast omega reads. -/
theorem natCast_def (m : Nat) : (@NatCast.natCast Int instNatCastInt m) = ((m : Nat) : Int) := rfl

/-- An element below the end of an array something was pushed onto is the element it held before. -/
theorem push_get_lt {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  have h' : i < (xs.push x).size := by simp; omega
  rw [getElem!_pos (xs.push x) i h', getElem!_pos xs i h, Array.getElem_push_lt h]

/-- The element at the old end of an array something was pushed onto is that thing. -/
theorem push_get_at {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : Nat} (h : i = xs.size) :
    (xs.push x)[i]! = x := by
  subst h
  have h' : xs.size < (xs.push x).size := by simp
  rw [getElem!_pos (xs.push x) xs.size h', Array.getElem_push_eq]

/-- A string's slice from 0 to `n` is at most `n` characters long. -/
theorem slice_zero_length (s : String) (n : Int) (h : 0 ≤ n) : (JSString.slice s 0 n).length ≤ n.toNat := by
  unfold JSString.slice
  simp only [show ¬ ((0 : Int) < 0) by omega, show ¬ (n < 0) by omega, ↓reduceIte]
  rw [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  omega

/-- A line cut by a slice from 0 to a bound is no longer than the bound, and every line before it still is. -/
theorem push_slice_bound (xs : Array String) (s : String) (n w : Int) (h0 : 0 ≤ n) (hn : n ≤ w)
    (hall : ∀ m < xs.size, (xs[m]!.length : Int) ≤ w) :
    ∀ m < (xs.push (JSString.slice s 0 n)).size, ((xs.push (JSString.slice s 0 n))[m]!.length : Int) ≤ w := by
  intro m hm
  by_cases h : m < xs.size
  · rw [push_get_lt h]; exact hall m h
  · have hm' : m = xs.size := by simp at hm; omega
    rw [push_get_at hm']
    have := slice_zero_length s n h0
    omega

/-- How many columns metro-rules.ts's shownWidth shows of a natural length: at least 0 and at most the width, or 0. -/
theorem shown_bound (natural width : Int) (h0 : 0 ≤ natural) :
    0 ≤ shownWidth natural width ∧ shownWidth natural width ≤ (if 0 < width then width else 0) := by
  have hs := shownWidth_spec natural width
  obtain ⟨h1, h2⟩ := hs
  by_cases hw : natural ≤ width
  · have := h1 hw; split_ifs <;> omega
  · have := h2 (by omega); split_ifs at this ⊢ <;> omega

/-! The snake: placeSnake's inner loop pushes station `start + slot` as slot `slot` of row `row`. -/

theorem snake_first (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h0 : 0 ≤ start) (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot)
    (h17 : start = 0 → row = 0)
    (h19 : 0 < start ∨ 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[0]! = 0 ∧ slots[0]! = 0) :
    0 < start ∨ 0 < slot + 1 → 0 < (rows.push row).size ∧ 0 < (slots.push (slot : Int)).size ∧
      (rows.push row)[0]! = 0 ∧ (slots.push (slot : Int))[0]! = 0 := by
  intro _
  refine ⟨by simp, by simp, ?_⟩
  by_cases h : 0 < rows.size
  · have hs : 0 < slots.size := by omega
    rw [push_get_lt h, push_get_lt hs]
    exact (h19 (by omega)).2.2
  · have hr : 0 = rows.size := by omega
    have hs : 0 = slots.size := by omega
    rw [push_get_at hr, push_get_at hs]
    constructor
    · exact h17 (by omega)
    · omega

theorem snake_last (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot) :
    0 < slot + 1 → 0 < (rows.push row).size ∧ 0 < (slots.push (slot : Int)).size ∧
      (rows.push row)[(rows.push row).size - 1]! = row ∧
      (slots.push (slot : Int))[(slots.push (slot : Int)).size - 1]! = ((slot + 1 : Nat) : Int) - 1 := by
  intro _
  refine ⟨by simp, by simp, ?_⟩
  have hr : (rows.push row).size - 1 = rows.size := by simp
  have hs : (slots.push (slot : Int)).size - 1 = slots.size := by simp
  rw [hr, hs, push_get_at rfl, push_get_at rfl]
  push_cast; omega

theorem snake_before (rows : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h21 : 0 < start → rows[(start - 1).toNat]! = row - 1) :
    0 < start → (rows.push row)[(start - 1).toNat]! = row - 1 := by
  intro h
  have hl : (start - 1).toNat < rows.size := by omega
  rw [push_get_lt hl]
  exact h21 h

theorem snake_steps (rows slots : Array Int) (start row : Int) (slot : Nat)
    (h13 : (rows.size : Int) = start + slot) (h14 : (slots.size : Int) = start + slot)
    (h20 : 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[rows.size - 1]! = row ∧ slots[slots.size - 1]! = (slot : Int) - 1)
    (h21 : 0 < start → rows[(start - 1).toNat]! = row - 1)
    (h22 : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size →
      rows[i + 1]! = rows[i]! ∧ slots[i + 1]! = slots[i]! + 1 ∨ rows[i + 1]! = rows[i]! + 1 ∧ slots[i + 1]! = 0) :
    ∀ i : Nat, i + 1 < (rows.push row).size → i + 1 < (slots.push (slot : Int)).size →
      (rows.push row)[i + 1]! = (rows.push row)[i]! ∧ (slots.push (slot : Int))[i + 1]! = (slots.push (slot : Int))[i]! + 1 ∨
        (rows.push row)[i + 1]! = (rows.push row)[i]! + 1 ∧ (slots.push (slot : Int))[i + 1]! = 0 := by
  intro i hi _
  simp only [Array.size_push] at hi
  have hi' : i < rows.size := by omega
  have hsi : i < slots.size := by omega
  rw [push_get_lt hi', push_get_lt hsi]
  by_cases h : i + 1 < rows.size
  · have hs : i + 1 < slots.size := by omega
    rw [push_get_lt h, push_get_lt hs]
    exact h22 i h hs
  · have hr : i + 1 = rows.size := by omega
    have hs : i + 1 = slots.size := by omega
    rw [push_get_at hr, push_get_at hs]
    by_cases hz : 0 < slot
    · obtain ⟨_, _, h1, h2⟩ := h20 hz
      have e1 : rows.size - 1 = i := by omega
      have e2 : slots.size - 1 = i := by omega
      rw [e1] at h1
      rw [e2] at h2
      left; constructor <;> omega
    · have : (start - 1).toNat = i := by omega
      have h1 := h21 (by omega)
      rw [this] at h1
      right; constructor <;> omega

theorem snake_slots (slots : Array Int) (start perRow size : Int) (slot : Nat)
    (h14 : (slots.size : Int) = start + slot) (hlt : (slot : Int) < size) (hsize : size ≤ perRow)
    (h23 : ∀ i < slots.size, 0 ≤ slots[i]! ∧ slots[i]! < perRow) :
    ∀ i < (slots.push (slot : Int)).size, 0 ≤ (slots.push (slot : Int))[i]! ∧ (slots.push (slot : Int))[i]! < perRow := by
  intro i hi
  simp only [Array.size_push] at hi
  by_cases h : i < slots.size
  · rw [push_get_lt h]; exact h23 i h
  · rw [push_get_at (by omega : i = slots.size)]; omega

theorem snake_rows (rows : Array Int) (row : Int) (h16 : 0 ≤ row) (h24 : ∀ i < rows.size, 0 ≤ rows[i]!) :
    ∀ i < (rows.push row).size, 0 ≤ (rows.push row)[i]! := by
  intro i hi
  simp only [Array.size_push] at hi
  by_cases h : i < rows.size
  · rw [push_get_lt h]; exact h24 i h
  · rw [push_get_at (by omega : i = rows.size)]; exact h16

theorem snake_full (rows slots : Array Int) (start row perRow count : Int) (slot : Nat)
    (h15 : (rows.size : Int) = start + slot) (h16 : (slots.size : Int) = start + slot) (h17 : start < count)
    (h22 : 0 < slot → 0 < rows.size ∧ 0 < slots.size ∧ rows[rows.size - 1]! = row ∧ slots[slots.size - 1]! = (slot : Int) - 1)
    (h23 : 0 < start → rows[(start - 1).toNat]! = row - 1)
    (h27 : 0 < start → start < count → slots[(start - 1).toNat]! = perRow - 1)
    (h28 : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1) :
    ∀ i : Nat, i + 1 < (rows.push row).size → i + 1 < (slots.push (slot : Int)).size →
      (rows.push row)[i + 1]! = (rows.push row)[i]! + 1 → (slots.push (slot : Int))[i]! = perRow - 1 := by
  intro i hi _ hr
  simp only [Array.size_push] at hi
  have hi' : i < rows.size := by omega
  have hsi : i < slots.size := by omega
  rw [push_get_lt hi'] at hr
  rw [push_get_lt hsi]
  by_cases h : i + 1 < rows.size
  · have hs : i + 1 < slots.size := by omega
    rw [push_get_lt h] at hr
    exact h28 i h hs hr
  · have he : i + 1 = rows.size := by omega
    rw [push_get_at he] at hr
    by_cases hz : 0 < slot
    · obtain ⟨_, _, h1, _⟩ := h22 hz
      have e1 : rows.size - 1 = i := by omega
      rw [e1] at h1
      omega
    · have : (start - 1).toNat = i := by omega
      exact this ▸ h27 (by omega) h17

theorem snake_keep (slots : Array Int) (x : Int) (start perRow count : Int)
    (hs : start ≤ slots.size)
    (h27 : 0 < start → start < count → slots[(start - 1).toNat]! = perRow - 1) :
    0 < start → start < count → (slots.push x)[(start - 1).toNat]! = perRow - 1 := by
  intro h hc
  have hl : (start - 1).toNat < slots.size := by omega
  rw [push_get_lt hl]
  exact h27 h hc

theorem full_keep (rows slots : Array Int) (r s perRow : Int)
    (h : ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1) :
    ∀ i : Nat, i + 1 < rows.size → i + 1 < slots.size → rows[i + 1]! = rows[i]! + 1 → slots[i]! = perRow - 1 := h

/-- A text written `n` times, for a count `n` that is a natural number: the proof tests read it this way. -/
theorem repeated_nat (t : String) (n : Nat) : Pure.repeated t n = String.join (List.replicate n t) := by
  induction n with
  | zero => rw [Pure.repeated]; simp
  | succ n ih =>
    rw [Pure.repeated, if_neg (by omega), show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, ih]
    simp [List.replicate_succ]

end MetroMap
