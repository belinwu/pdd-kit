import «metro-map.def»
import «metro-map.spec»

set_option velvet.semantics.termination "total"

open MetroMap

prove_correct larger by
  velvet_vcgen [larger] with (expose_names; try finish)

prove_correct smaller by
  velvet_vcgen [smaller] with (expose_names; try finish)

prove_correct numberFrom by
  velvet_vcgen [numberFrom] with (expose_names; try finish)

prove_correct numberAt by
  velvet_vcgen [numberAt] with (expose_names; try finish)

prove_correct textFrom by
  velvet_vcgen [textFrom] with (expose_names; try finish)

prove_correct textAt by
  velvet_vcgen [textAt] with (expose_names; try finish)

prove_correct flagFrom by
  velvet_vcgen [flagFrom] with (expose_names; try finish)

prove_correct flagAt by
  velvet_vcgen [flagAt] with (expose_names; try finish)

prove_correct milestoneAt by
  velvet_vcgen [milestoneAt] with (expose_names; try finish)

prove_correct reached by
  velvet_vcgen [reached] with (expose_names; try finish)

prove_correct repeated by
  velvet_vcgen [repeated] with (expose_names; try finish)

prove_correct glyph by
  velvet_vcgen [glyph] with (expose_names; try finish)

prove_correct stationMark by
  velvet_vcgen [stationMark] with (expose_names; try finish)

prove_correct statusTone by
  velvet_vcgen [statusTone] with (expose_names; try finish)

prove_correct labelTone by
  velvet_vcgen [labelTone] with (expose_names; try finish)

prove_correct cut by
  velvet_vcgen [cut] with (expose_names; try finish)

prove_correct noteTexts by
  velvet_vcgen [noteTexts] with (expose_names; try finish)

prove_correct noteTones by
  velvet_vcgen [noteTones] with (expose_names; try finish)

prove_correct moveText by
  velvet_vcgen [moveText] with (expose_names; try finish)

prove_correct mapTexts by
  velvet_vcgen [mapTexts] with (expose_names; try finish)

prove_correct stationWidth by
  velvet_vcgen [stationWidth] with (expose_names; try finish)

prove_correct noteCount by
  velvet_vcgen [noteCount] with (expose_names; try finish)

prove_correct placeSnake by
  velvet_vcgen [placeSnake] with (expose_names; try finish)
  all_goals (have hl := rowLength_spec start count perRow)
  all_goals try (push_cast; omega)
  all_goals try (simp only [Array.size_push]; push_cast; omega)
  all_goals try exact snake_last rows slots start row slot invariant_15 invariant_16
  all_goals try exact snake_before rows start row slot invariant_15 invariant_23
  all_goals try exact snake_steps rows slots start row slot invariant_15 invariant_16 invariant_22 invariant_23 invariant_24
  all_goals try exact snake_slots slots start perRow _ slot invariant_16 h_loop_1 invariant_13 invariant_25
  all_goals try exact snake_rows rows row invariant_18 invariant_26
  all_goals try exact snake_full rows slots start row perRow count slot invariant_15 invariant_16 invariant_17 invariant_22 invariant_23 invariant_27 invariant_28
  all_goals try exact snake_keep slots _ start perRow count (by omega) invariant_27
  all_goals try exact snake_first rows slots start row slot (by omega) invariant_15 invariant_16 invariant_19 invariant_21
  all_goals (simp only [natCast_def] at *)
  all_goals try (push_cast; omega)
  all_goals try (simp only [Array.size_push]; push_cast; omega)
  all_goals try exact snake_last rows slots start row slot invariant_15 invariant_16
  all_goals try exact snake_before rows start row slot invariant_15 invariant_23
  all_goals try exact snake_steps rows slots start row slot invariant_15 invariant_16 invariant_22 invariant_23 invariant_24
  all_goals try exact snake_slots slots start perRow _ slot invariant_16 h_loop_1 invariant_13 invariant_25
  all_goals try exact snake_rows rows row invariant_18 invariant_26
  all_goals try exact snake_full rows slots start row perRow count slot invariant_15 invariant_16 invariant_17 invariant_22 invariant_23 invariant_27 invariant_28
  all_goals try exact snake_keep slots _ start perRow count (by omega) invariant_27
  all_goals try exact snake_first rows slots start row slot (by omega) invariant_15 invariant_16 invariant_19 invariant_21
  all_goals try (rw [natCast_def] at h_loop_1; rw [Int.toNat_lt_toNat (by omega)]; push_cast; omega)
  all_goals first
    | (intro h
       obtain ⟨a, b, _⟩ := invariant_6 (by omega)
       exact ⟨by omega, by omega, a, b⟩)
    | (intro h
       have hsl : (slot : Int) = rowLength start count perRow := by omega
       obtain ⟨_, _, a, b⟩ := invariant_21 (by omega)
       obtain ⟨_, _, c, _⟩ := invariant_22 (by omega)
       have e : (start + rowLength start count perRow - 1).toNat = rows.size - 1 := by omega
       rw [e]; exact ⟨a, b, by omega⟩)
    | (intro h hc
       have hsl : (slot : Int) = rowLength start count perRow := by omega
       have hp := invariant_29 hc
       obtain ⟨_, _, _, d⟩ := invariant_22 (by omega)
       have e : (start + rowLength start count perRow - 1).toNat = slots.size - 1 := by omega
       rw [e]; omega)



prove_correct stationColumns by
  velvet_vcgen [stationColumns] with (expose_names; try finish)

prove_correct crossesRows by
  velvet_vcgen [crossesRows] with (expose_names; try finish)

prove_correct moveStarts by
  velvet_vcgen [moveStarts] with (expose_names; try finish)

prove_correct textEnds by
  velvet_vcgen [textEnds] with (expose_names; try finish)

prove_correct layoutFits by
  velvet_vcgen [layoutFits] with (expose_names; try finish)

prove_correct rowStarts by
  velvet_vcgen [rowStarts] with (expose_names; try finish)

prove_correct crossings by
  velvet_vcgen [crossings] with (expose_names; try finish)

prove_correct tagCountText by
  velvet_vcgen [tagCountText] with (expose_names; try finish)

prove_correct tagCounts by
  velvet_vcgen [tagCounts] with (expose_names; try finish)

set_option maxHeartbeats 1600000 in
prove_correct metroLayout by
  velvet_vcgen [metroLayout] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.larger] at *; split_ifs at * <;> omega)

prove_correct putCommand by
  velvet_vcgen [putCommand] with (expose_names; try finish)

prove_correct rowCommands by
  velvet_vcgen [rowCommands] with (expose_names; try finish)

prove_correct stationLine by
  velvet_vcgen [stationLine] with (expose_names; try finish)

prove_correct labelCode by
  velvet_vcgen [labelCode] with (expose_names; try finish)

prove_correct labelCommands by
  velvet_vcgen [labelCommands] with (expose_names; try finish)

prove_correct noteCommands by
  velvet_vcgen [noteCommands] with (expose_names; try finish)

prove_correct markCommands by
  velvet_vcgen [markCommands] with (expose_names; try finish)

prove_correct metroDraw by
  velvet_vcgen [metroDraw] with (expose_names; try finish)

prove_correct padded by
  velvet_vcgen [padded] with (expose_names; try finish)
  all_goals (have h1 : (" " : String).length = 1 := rfl
             simp only [String.length_append, h1, Nat.cast_add, Nat.cast_one]
             simp only [natCast_def] at *
             rw [Int.toNat_lt_toNat (by omega)]
             omega)

prove_correct withLine by
  velvet_vcgen [withLine] with (expose_names; try finish)

prove_correct canvasPut by
  velvet_vcgen [canvasPut] with (expose_names; try finish)

prove_correct startsAt by
  velvet_vcgen [startsAt] with (expose_names; try finish)

prove_correct canvasDown by
  velvet_vcgen [canvasDown] with (expose_names; try finish)

prove_correct drawnLength by
  velvet_vcgen [drawnLength] with (expose_names; try finish)

prove_correct metroCompose by
  velvet_vcgen [metroCompose] with (expose_names; try finish)
  all_goals (have hb := shown_bound a_2 width (ensures_2 (Int.natCast_nonneg _)))
  all_goals first
    | exact push_slice_bound _ _ _ _ (ensures_2_1 hb.1) (Int.le_trans ensures_1_3 hb.2) invariant_9
    | exact push_slice_bound _ _ _ _ (ensures_2_1 hb.1) (Int.le_trans ensures_1_3 hb.2) invariant_10

prove_correct metroDrawn by
  velvet_vcgen [metroDrawn] with (expose_names; try finish)

prove_correct metroMap by
  velvet_vcgen [metroMap] with (expose_names; try finish)

prove_correct spotLayout by
  velvet_vcgen [spotLayout] with (expose_names; try finish)

prove_correct spotStations by
  velvet_vcgen [spotStations] with (expose_names; try finish)

prove_correct spotTexts by
  velvet_vcgen [spotTexts] with (expose_names; try finish)

prove_correct spotFourthStationWraps by
  velvet_vcgen [spotFourthStationWraps] with (expose_names; try finish)

prove_correct spotFifthStationSlot by
  velvet_vcgen [spotFifthStationSlot] with (expose_names; try finish)

prove_correct spotLeftwardRowStartsRight by
  velvet_vcgen [spotLeftwardRowStartsRight] with (expose_names; try finish)

prove_correct spotNarrowColumn by
  velvet_vcgen [spotNarrowColumn] with (expose_names; try finish)

prove_correct spotSecondMarkColumn by
  velvet_vcgen [spotSecondMarkColumn] with (expose_names; try finish)
  all_goals (
    have hs : a.size = 2 := by rw [ensures_1]; rfl
    have h2 : 1 < a_2.size := by omega
    have h := ensures_2 1 h2 (by omega)
    rw [if_pos h2]
    rw [h.2.1, ensures_1_1]
    simp [Pure.numberAt, Pure.numberFrom, Pure.spotLayout])

prove_correct spotSecondMark by
  velvet_vcgen [spotSecondMark] with (expose_names; try finish)
  all_goals (
    have hs : a.size = 2 := by rw [ensures_1]; rfl
    have h2 : 1 < a_2.size := by omega
    have h := ensures_2 1 h2 (by omega)
    rw [if_pos h2]
    rw [h.2.2.2.1, ensures_1]
    simp [Pure.stationMark, Pure.spotStations])

prove_correct spotSecondMarkAscii by
  velvet_vcgen [spotSecondMarkAscii] with (expose_names; try finish)
  all_goals (
    have hs : a.size = 2 := by rw [ensures_1]; rfl
    have h2 : 1 < a_2.size := by omega
    have h := ensures_2 1 h2 (by omega)
    rw [if_pos h2]
    rw [h.2.2.2.1, ensures_1]
    simp [Pure.stationMark, Pure.spotStations])

prove_correct spotSelectedLabel by
  velvet_vcgen [spotSelectedLabel] with (expose_names; try finish)
  all_goals (
    have hs : a.size = 2 := by rw [ensures_1]; rfl
    have h2 : 1 < a_3.size := by omega
    have h := (ensures_2 1 h2 (by omega)).2.2.2.2
    rw [if_pos h2, h, repeated_nat, ensures_1, ensures_1_2]
    simp [Pure.textAt, Pure.textFrom, Pure.spotTexts, Pure.spotStations, Pure.labelCode, Pure.labelTone]
    rfl)

prove_correct spotPlainLabel by
  velvet_vcgen [spotPlainLabel] with (expose_names; try finish)
  all_goals (
    have hs : a.size = 2 := by rw [ensures_1]; rfl
    have h2 : 0 < a_3.size := by omega
    have h := (ensures_2 0 h2 (by omega)).2.2.2.2
    rw [if_pos h2, h, repeated_nat, ensures_1, ensures_1_2]
    simp [Pure.textAt, Pure.textFrom, Pure.spotTexts, Pure.spotStations, Pure.labelCode, Pure.labelTone]
    rfl)

prove_correct spotRowCut by
  velvet_vcgen [spotRowCut] with (expose_names; try finish)

prove_correct spotHeight by
  velvet_vcgen [spotHeight] with (expose_names; try finish)
  all_goals (
    rw [ensures_1_1] at *
    first
      | (simp [Pure.spotLayout])
      | (have hh : (Pure.spotLayout).height = 3 := rfl
         omega))
