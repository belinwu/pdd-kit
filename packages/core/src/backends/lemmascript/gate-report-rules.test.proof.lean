import «gate-report-rules.test.def»

set_option velvet.semantics.termination "total"

prove_correct spotCreditedAuditReused by
  velvet_vcgen [spotCreditedAuditReused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotCreditedAuditReused] at *; grind [gateReportAudit_spec])

prove_correct spotUncreditedAuditRuns by
  velvet_vcgen [spotUncreditedAuditRuns] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUncreditedAuditRuns] at *; grind [gateReportAudit_spec])

prove_correct spotOtherPackageRuns by
  velvet_vcgen [spotOtherPackageRuns] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOtherPackageRuns] at *; grind [gateReportAudit_spec])

prove_correct spotOtherModulesRun by
  velvet_vcgen [spotOtherModulesRun] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOtherModulesRun] at *; grind [gateReportAudit_spec])

prove_correct spotOversizedAuditRuns by
  velvet_vcgen [spotOversizedAuditRuns] with (expose_names; try finish)
  all_goals (simp only [Pure.spotOversizedAuditRuns] at *; grind [gateReportAudit_spec])

prove_correct spotUnchangedShown by
  velvet_vcgen [spotUnchangedShown] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUnchangedShown] at *; grind [gateReportShown_spec])

prove_correct spotChangedRefused by
  velvet_vcgen [spotChangedRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotChangedRefused] at *; grind [gateReportShown_spec])

prove_correct spotUnreadRefused by
  velvet_vcgen [spotUnreadRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUnreadRefused] at *; grind [gateReportShown_spec])

prove_correct spotUncoveredRefused by
  velvet_vcgen [spotUncoveredRefused] with (expose_names; try finish)
  all_goals (simp only [Pure.spotUncoveredRefused] at *; grind [gateReportShown_spec])
