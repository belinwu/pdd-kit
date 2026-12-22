import «gate-report-rules.def»

set_option velvet.semantics.termination "total"

prove_correct gateReportAudit by
  velvet_vcgen [gateReportAudit] with (expose_names; try finish)
  all_goals (simp only [Pure.gateReportAudit] at *; split <;> simp_all)

prove_correct gateReportShown by
  velvet_vcgen [gateReportShown] with (expose_names; try finish)
  all_goals (simp only [Pure.gateReportShown] at *; simp_all)
