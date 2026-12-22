import «audit-batch-rules.def»

set_option velvet.semantics.termination "total"

prove_correct sharesProcess by
  velvet_vcgen [sharesProcess] with finish [Pure.sharesProcess]

prove_correct batchLineKind by
  velvet_vcgen [batchLineKind] with (expose_names; try finish)
  all_goals (simp only [Pure.batchLineKind] at *; split_ifs <;> simp_all)

prove_correct frameStep by
  velvet_vcgen [frameStep] with (expose_names; try finish)
  all_goals (simp only [Pure.frameStep] at *; split_ifs <;> grind)

prove_correct endStep by
  velvet_vcgen [endStep] with (expose_names; try finish)
  all_goals (simp only [Pure.endStep] at *; split_ifs <;> grind)

prove_correct knownRequest by
  velvet_vcgen [knownRequest] with finish [Pure.knownRequest]

prove_correct batchCredited by
  velvet_vcgen [batchCredited] with finish [Pure.batchCredited]
