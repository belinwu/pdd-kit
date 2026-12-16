import «graph-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotUnstartedMilestone by
  velvet_vcgen [spotUnstartedMilestone] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUnstartedMilestone]; exact (milestoneStatus_spec 0 (-1) false false).2.1.mpr (by decide))

prove_correct spotFinishedBeatsStopped by
  velvet_vcgen [spotFinishedBeatsStopped] with (expose_names; try finish)
  all_goals (simp only [Pure.spotFinishedBeatsStopped]; exact (milestoneStatus_spec 5 5 true true).1.mpr (by decide))

prove_correct spotStoppedMilestone by
  velvet_vcgen [spotStoppedMilestone] with (expose_names; try finish)
  all_goals (simp only [Pure.spotStoppedMilestone]; exact (milestoneStatus_spec 6 6 false true).2.2.1.mpr (by decide))

prove_correct spotCurrentMilestone by
  velvet_vcgen [spotCurrentMilestone] with (expose_names; try finish)
  all_goals (simp only [Pure.spotCurrentMilestone]; exact (milestoneStatus_spec 3 3 false false).2.2.2.mpr (by decide))
