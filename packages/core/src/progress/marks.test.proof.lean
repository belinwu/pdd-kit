import «marks.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotAsciiNow by
  velvet_vcgen [spotAsciiNow] with (expose_names; try finish)
  all_goals (simp only [Pure.spotAsciiNow]; rw [(statusMarkOf_spec "now" true).2.1 rfl]; rfl)

prove_correct spotUnicodeStopped by
  velvet_vcgen [spotUnicodeStopped] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUnicodeStopped]; rw [(statusMarkOf_spec "stopped" false).2.2.2 rfl]; rfl)

prove_correct spotSixthMilestone by
  velvet_vcgen [spotSixthMilestone] with (expose_names; try finish)
  all_goals (simp only [Pure.spotSixthMilestone]; rw [milestoneShortName_spec]; decide)

prove_correct spotPastTheLast by
  velvet_vcgen [spotPastTheLast] with (expose_names; try finish)
  all_goals (simp only [Pure.spotPastTheLast]; rw [milestoneShortName_spec]; decide)
