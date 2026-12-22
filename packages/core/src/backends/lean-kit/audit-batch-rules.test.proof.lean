import «audit-batch-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotSamePackageShares by
  velvet_vcgen [spotSamePackageShares] with (expose_names; try finish)
  all_goals (simp only [Pure.spotSamePackageShares] at *; grind)

prove_correct spotOtherPackageAlone by
  velvet_vcgen [spotOtherPackageAlone] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOtherPackageAlone] at *; grind)

prove_correct spotOpenLine by
  velvet_vcgen [spotOpenLine] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOpenLine] at *; grind)

prove_correct spotCountIsBody by
  velvet_vcgen [spotCountIsBody] with (expose_names; try finish)
  all_goals (simp only [Pure.spotCountIsBody] at *; grind)

prove_correct spotFrameOpens by
  velvet_vcgen [spotFrameOpens] with (expose_names; try finish)
  all_goals (simp only [Pure.spotFrameOpens] at *; grind)

prove_correct spotSwappedModulesBreak by
  velvet_vcgen [spotSwappedModulesBreak] with (expose_names; try finish)
  all_goals (simp only [Pure.spotSwappedModulesBreak] at *; grind)

prove_correct spotOtherFrameInsideBreaks by
  velvet_vcgen [spotOtherFrameInsideBreaks] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOtherFrameInsideBreaks] at *; grind)

prove_correct spotReplayCloses by
  velvet_vcgen [spotReplayCloses] with (expose_names; try finish)
  all_goals (simp only [Pure.spotReplayCloses] at *; grind)

prove_correct spotEndInsideBreaks by
  velvet_vcgen [spotEndInsideBreaks] with (expose_names; try finish)
  all_goals (simp only [Pure.spotEndInsideBreaks] at *; grind)

prove_correct spotLaterFrameKeepsClosed by
  velvet_vcgen [spotLaterFrameKeepsClosed] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLaterFrameKeepsClosed] at *; grind)

prove_correct spotEndCounts by
  velvet_vcgen [spotEndCounts] with (expose_names; try finish)
  all_goals (simp only [Pure.spotEndCounts] at *; have h := endStep_spec (-1) "end" 2; simp at h; omega)

prove_correct spotLineAfterEnd by
  velvet_vcgen [spotLineAfterEnd] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLineAfterEnd] at *; have h := endStep_spec 2 "body" 0; simp at h; omega)

prove_correct spotCredited by
  velvet_vcgen [spotCredited] with (expose_names; try finish)
  all_goals (simp only [Pure.spotCredited] at *; grind)

prove_correct spotLateRejection by
  velvet_vcgen [spotLateRejection] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLateRejection] at *; grind)

prove_correct spotTruncated by
  velvet_vcgen [spotTruncated] with (expose_names; try finish)
  all_goals (simp only [Pure.spotTruncated] at *; grind)

prove_correct spotUncleanBody by
  velvet_vcgen [spotUncleanBody] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUncleanBody] at *; grind)

prove_correct spotOneFrameOpen by
  velvet_vcgen [spotOneFrameOpen] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOneFrameOpen] at *; grind)

prove_correct spotRequestPastTheEnd by
  velvet_vcgen [spotRequestPastTheEnd] with (expose_names; try finish)
  all_goals (simp only [Pure.spotRequestPastTheEnd] at *; grind)

prove_correct spotForeignFrame by
  velvet_vcgen [spotForeignFrame] with (expose_names; try finish)
  all_goals (simp only [Pure.spotForeignFrame] at *; grind)
