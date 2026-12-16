import «metro-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotLeftwardColumn by
  velvet_vcgen [spotLeftwardColumn] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLeftwardColumn]; have h := (column_spec 1 4 true (by decide)).1; simp at h; omega)

prove_correct spotRightwardColumn by
  velvet_vcgen [spotRightwardColumn] with (expose_names; try finish)
  all_goals (simp only [Pure.spotRightwardColumn]; have h := (column_spec 1 4 false (by decide)).1; simp at h; omega)

prove_correct spotShortLastRow by
  velvet_vcgen [spotShortLastRow] with (expose_names; try finish)
  all_goals (simp only [Pure.spotShortLastRow]; have h := rowLength_spec 6 8 3 (by decide); omega)

prove_correct spotTurnAtRight by
  velvet_vcgen [spotTurnAtRight] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTurnAtRight]
             have h2 := (turnAt_spec 2 47 (by decide)).1 (by decide)
             have h3 := (turnAt_spec 3 47 (by decide)).2 (by decide)
             omega)

prove_correct spotTrackLabelCentred by
  velvet_vcgen [spotTrackLabelCentred] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTrackLabelCentred]; have h := trackLabelStart_spec 14 2 (by decide); omega)

prove_correct spotTrackLabelMiddleGap by
  velvet_vcgen [spotTrackLabelMiddleGap] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTrackLabelMiddleGap]; have h := trackLabelGap_spec 5 (by decide); omega)

prove_correct spotNarrowLabelRoom by
  velvet_vcgen [spotNarrowLabelRoom] with (expose_names; try finish)
  all_goals (simp only [Pure.spotNarrowLabelRoom]; have h := (labelRoom_spec 10).1; simp at h; omega)

prove_correct spotNarrowMapLabelRoom by
  velvet_vcgen [spotNarrowMapLabelRoom] with (expose_names; try finish)
  all_goals (simp only [Pure.spotNarrowMapLabelRoom]; have h := (labelRoom_spec 2).1; simp at h; omega)

prove_correct spotStubRoom by
  velvet_vcgen [spotStubRoom] with (expose_names; try finish)
  all_goals (simp only [Pure.spotStubRoom]; have h := (stubRoom_spec 60).1; simp at h; omega)

prove_correct spotCutKeepsAllButOne by
  velvet_vcgen [spotCutKeepsAllButOne] with (expose_names; try finish)
  all_goals (simp only [Pure.spotCutKeepsAllButOne]; have h := (cutKeep_spec 20 10 (by decide)).2.1 (by decide); simp at h; omega)

prove_correct spotRowCut by
  velvet_vcgen [spotRowCut] with (expose_names; try finish)
  all_goals (simp only [Pure.spotRowCut]; have h := (shownWidth_spec 30 12 (by decide)).2.1 (by decide); simp at h; omega)

prove_correct spotTagDropsCount by
  velvet_vcgen [spotTagDropsCount] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTagDropsCount]; have h := tagShowsCount_spec 26 7 13 99 46; simp at h; simpa using h)
