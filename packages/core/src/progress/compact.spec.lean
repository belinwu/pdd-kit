import «compact.types»
import LemmaScript.JSString

/-! Lemmas for compact.ts: how long a run of the line's glyph is, and the casts Velvet's goals use. -/

namespace Compact

/-- Velvet's goals cast a count to an integer as NatCast.natCast; omega reads it as Nat.cast. -/
theorem natCast_eq (n : Nat) : (NatCast.natCast n : Int) = (n : Int) := rfl

/-- The first `n` characters of a string, as lsc writes `s.slice(0, n)`, are `n` characters long when it has that many. -/
theorem slice_prefix_length (s : String) (n : Int) (h0 : 0 ≤ n) (h : n ≤ s.length) :
    ((JSString.slice s 0 n).length : Int) = n := by
  unfold JSString.slice
  simp only [String.length_ofList, List.length_take, List.length_drop, String.length_toList]
  split_ifs <;> omega

/-- Every mark on the line is one column. -/
@[simp] theorem lineMarkOf_length (status : String) (ascii : Bool) : (lineMarkOf status ascii).length = 1 :=
  (lineMarkOf_spec status ascii).2.2.2.2

/-- Every column of the line is one glyph. -/
@[simp] theorem lineGlyph_length (reached ascii : Bool) : (lineGlyph reached ascii).length = 1 :=
  (lineGlyph_spec reached ascii).2

/-- A hook's glyph is two columns in Unicode and three in ASCII. -/
@[simp] theorem hookGlyph_length (ascii : Bool) : (hookGlyph ascii).length = (if ascii then 3 else 2) :=
  (hookGlyph_spec ascii).2

@[simp] theorem compactColumn_eq (station pitch : Int) : compactColumn station pitch = 2 + pitch * station :=
  compactColumn_spec station pitch

/-- The ten columns of the line a gap's middle is cut from. -/
theorem lineRun_length (reached ascii : Bool) : (Pure.lineRun reached ascii).length = 10 := by
  unfold Pure.lineRun; split_ifs <;> decide

/-- A gap's middle, the line's first `n` columns, is `n` columns for every gap of 3 to 12. -/
theorem lineRun_slice_length (reached ascii : Bool) (n : Int) (h0 : 0 ≤ n) (h : n ≤ 10) :
    ((JSString.slice (Pure.lineRun reached ascii) 0 n).length : Int) = n :=
  slice_prefix_length _ n h0 (by rw [lineRun_length]; omega)

/-- What the gap is at a pitch: from 2 to 12, and the line with ship and its bracket fits the width. -/
theorem pitch_facts (width : Int) (h : 20 ≤ width) :
    2 ≤ pitchFor width ∧ pitchFor width ≤ 12 ∧ 7 * pitchFor width + 6 ≤ width := by
  have := pitchFor_spec width
  omega

@[simp] theorem open_length : "[".length = 1 := by decide
@[simp] theorem close_length : "]".length = 1 := by decide

@[simp] theorem plan_length : "Plan".length = 4 := by decide
@[simp] theorem prove_length : "Prove".length = 5 := by decide
@[simp] theorem ship_length : "Ship".length = 4 := by decide

section pieces
variable (st : Array String) (k : Nat) (row p sel : Int) (a c : Bool)

/-- A station's mark: its row, its column, one column of text, and the selected tone only when it is selected. -/
@[simp] theorem mark_row : (Pure.markPiece st k row p sel a).row = row := rfl
@[simp] theorem mark_col : (Pure.markPiece st k row p sel a).col = 2 + p * k := by simp [Pure.markPiece]
@[simp] theorem mark_text : (Pure.markPiece st k row p sel a).text = lineMarkOf (Pure.statusAt st k) a := rfl
@[simp] theorem mark_tone : (Pure.markPiece st k row p sel a).tone = if sel = k then "selected" else Pure.statusAt st k := rfl

@[simp] theorem gap_row (slot : Int) : (Pure.gapPiece st k slot row p sel a c).row = row := by
  simp only [Pure.gapPiece]; split_ifs <;> rfl
@[simp] theorem gap_col (slot : Int) : (Pure.gapPiece st k slot row p sel a c).col = Pure.gapColumn k slot p := by
  simp only [Pure.gapPiece]; split_ifs <;> rfl
theorem gapColumn_eq (k slot p : Int) : Pure.gapColumn k slot p =
    if slot = 1 then 2 + p * k + 1 else if slot = 2 then 2 + p * k + 2 else if 3 ≤ p then 2 + p * k + p - 1 else 2 + p * k + 2 := by
  unfold Pure.gapColumn; simp [compactColumn_eq]
@[simp] theorem gap_col1 (k p : Int) : Pure.gapColumn k 1 p = 2 + p * k + 1 := by rw [gapColumn_eq]; simp
@[simp] theorem gap_col2 (k p : Int) : Pure.gapColumn k 2 p = 2 + p * k + 2 := by rw [gapColumn_eq]; simp
@[simp] theorem gap_col3 (k p : Int) : Pure.gapColumn k 3 p = if 3 ≤ p then 2 + p * k + p - 1 else 2 + p * k + 2 := by rw [gapColumn_eq]; simp
theorem gap_tone (slot : Int) : (Pure.gapPiece st k slot row p sel a c).tone ≠ "selected" := by
  simp only [Pure.gapPiece]; split_ifs <;> simp
theorem gap_len1 : (Pure.gapPiece st k 1 row p sel a c).text.length = 1 := by
  simp only [Pure.gapPiece, ↓reduceIte]; split_ifs <;> dsimp only <;> first | decide | simp
theorem gap_len2 (h : p ≤ 13) : ((Pure.gapPiece st k 2 row p sel a c).text.length : Int) = if 3 ≤ p then p - 3 else 0 := by
  simp only [Pure.gapPiece, show (2 : Int) ≠ 1 by decide, ↓reduceIte]
  split_ifs with h3
  · exact lineRun_slice_length _ _ (p - 3) (by omega) (by omega)
  · simp
theorem gap_len3 : ((Pure.gapPiece st k 3 row p sel a c).text.length : Int) = if 3 ≤ p then 1 else 0 := by
  simp only [Pure.gapPiece, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceIte]
  by_cases h3 : 3 ≤ p
  · have : ¬ p < 3 := by omega
    simp only [this, h3, ↓reduceIte]; split_ifs <;> dsimp only <;> first | decide | simp
  · have : p < 3 := by omega
    simp only [this, h3, ↓reduceIte]; rfl
theorem gap_text1 (hc : c = true) : (Pure.gapPiece st k 1 row p sel a c).text = lineGlyph (Pure.statusAt st (k + 1) ≠ "to-do") a := by
  simp only [Pure.gapPiece, hc, ↓reduceIte]; simp
theorem gap_text3 (hc : c = true) : (Pure.gapPiece st k 3 row p sel a c).text = if 3 ≤ p then lineGlyph (Pure.statusAt st (k + 1) ≠ "to-do") a else "" := by
  simp only [Pure.gapPiece, show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceIte, hc]; split_ifs <;> simp_all <;> omega

end pieces

section hooks
variable (rows : Array Int) (texts : Array String) (ch : Array Bool) (k : Nat) (h p : Int) (a c : Bool)

/-- A station's hook: its three slots share a row, the brackets stand either side of the hook, and only the hook can be selected. -/
@[simp] theorem hook_row (slot : Int) : (Pure.hookPiece rows texts ch k slot h p a c).row = h - 1 - Pure.hookRowAt rows k := by
  simp only [Pure.hookPiece]; split_ifs <;> rfl
@[simp] theorem hook_col0 : (Pure.hookPiece rows texts ch k 0 h p a c).col = 2 + p * k - 1 := by simp [Pure.hookPiece]
@[simp] theorem hook_col1 : (Pure.hookPiece rows texts ch k 1 h p a c).col = 2 + p * k := by simp [Pure.hookPiece]
@[simp] theorem hook_col2 : (Pure.hookPiece rows texts ch k 2 h p a c).col = 2 + p * k + (Pure.hookText rows texts k a).length := by simp [Pure.hookPiece]
@[simp] theorem hook_text1 : (Pure.hookPiece rows texts ch k 1 h p a c).text = Pure.hookText rows texts k a := by simp [Pure.hookPiece]
@[simp] theorem hook_text0 : (Pure.hookPiece rows texts ch k 0 h p a c).text = if ¬c = true ∧ Pure.flagAt ch k = true ∧ Pure.hookRowAt rows k ≥ 0 then "[" else "" := by simp [Pure.hookPiece]
@[simp] theorem hook_text2 : (Pure.hookPiece rows texts ch k 2 h p a c).text = if ¬c = true ∧ Pure.flagAt ch k = true ∧ Pure.hookRowAt rows k ≥ 0 then "]" else "" := by simp [Pure.hookPiece]
@[simp] theorem hook_tone1 : (Pure.hookPiece rows texts ch k 1 h p a c).tone = if Pure.flagAt ch k = true then "selected" else "done" := by simp [Pure.hookPiece]
@[simp] theorem hook_tone0 : (Pure.hookPiece rows texts ch k 0 h p a c).tone = "plain" := by simp [Pure.hookPiece]
@[simp] theorem hook_tone2 : (Pure.hookPiece rows texts ch k 2 h p a c).tone = "plain" := by simp [Pure.hookPiece]
theorem hookText_eq : Pure.hookText rows texts k a = if Pure.hookRowAt rows k ≥ 0 then hookGlyph a ++ Pure.stringAt texts k else "" := rfl

/-- A hook's text shows exactly when its station has a row. -/
theorem hookText_ne_iff : Pure.hookText rows texts k a ≠ "" ↔ Pure.hookRowAt rows k ≥ 0 := by
  rw [hookText_eq]
  split_ifs with hge
  · simp only [hge, iff_true]
    intro he
    have := congrArg String.length he
    rw [String.length_append, hookGlyph_length] at this
    split_ifs at this <;> simp at this
  · simp [hge]

theorem hookText_not_empty_iff : ¬ Pure.hookText rows texts k a = "" ↔ Pure.hookRowAt rows k ≥ 0 := hookText_ne_iff rows texts k a

/-- A hook's text, shown, is ↩× and the count. -/
theorem hookText_shown (hge : Pure.hookRowAt rows k ≥ 0) : Pure.hookText rows texts k a = hookGlyph a ++ Pure.stringAt texts k := by
  rw [hookText_eq]; simp [hge]

/-- Any slot of a hook draws something only when the station has a row. -/
theorem hook_ge (slot : Int) (hne : (Pure.hookPiece rows texts ch k slot h p a c).text ≠ "") : Pure.hookRowAt rows k ≥ 0 := by
  simp only [Pure.hookPiece] at hne
  split_ifs at hne <;> first
    | (exact (hookText_ne_iff rows texts k a).mp hne)
    | (rename_i hh; exact hh.2.2)
    | (simp at hne)

end hooks

@[simp] theorem stage_row (n : String) (s : Bool) (col row : Int) (strong : Bool) : (Pure.stagePiece n s col row strong).row = row := rfl
@[simp] theorem stage_col (n : String) (s : Bool) (col row : Int) (strong : Bool) : (Pure.stagePiece n s col row strong).col = col := rfl
@[simp] theorem stage_text (n : String) (s : Bool) (col row : Int) (strong : Bool) : (Pure.stagePiece n s col row strong).text = if s = true then n else "" := rfl
@[simp] theorem stage_tone (n : String) (s : Bool) (col row : Int) (strong : Bool) : (Pure.stagePiece n s col row strong).tone = if strong = true then "strong" else "muted" := rfl

end Compact
