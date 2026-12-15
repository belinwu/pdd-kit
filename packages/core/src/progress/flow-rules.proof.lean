import «flow-rules.def»
import «flow-rules.spec»

set_option velvet.semantics.termination "total"

open FlowRules

prove_correct tagWidth by
  velvet_vcgen [tagWidth] with finish

prove_correct wideFrom by
  velvet_vcgen [wideFrom] with finish [Pure.wideFrom]

prove_correct spineBand by
  velvet_vcgen [spineBand] with finish

prove_correct halfOf by
  velvet_vcgen [halfOf] with finish

prove_correct railColumn by
  velvet_vcgen [railColumn] with finish

prove_correct freeColumn by
  velvet_vcgen [freeColumn] with finish

prove_correct spineColumn by
  velvet_vcgen [spineColumn] with (expose_names; try finish)
  all_goals (unfold Pure.spineColumn; dsimp only; split_ifs <;> omega)

prove_correct boxLeft by
  velvet_vcgen [boxLeft] with (expose_names; try finish)
  all_goals (
    have hb := boxLeft_spec axis free len
    first | exact hb.1 | exact hb.2.1 | exact hb.2.2)

prove_correct arrowLength by
  velvet_vcgen [arrowLength] with (expose_names; try finish)
  all_goals (unfold Pure.arrowLength; omega)

prove_correct jumpFill by
  velvet_vcgen [jumpFill] with (expose_names; try finish)
  all_goals (unfold Pure.jumpFill; omega)

prove_correct armColumn by
  velvet_vcgen [armColumn] with (expose_names; try finish)
  all_goals (unfold Pure.armColumn; dsimp only; split_ifs <;> omega)

prove_correct stopsBeside by
  velvet_vcgen [stopsBeside] with (expose_names; try finish)
  all_goals (unfold Pure.stopsBeside; simp)

prove_correct wideFits by
  velvet_vcgen [wideFits] with (expose_names; try finish)
  all_goals ((try simp only [Pure.wideFrom] at *); subst_vars; simp)

prove_correct keptChars by
  velvet_vcgen [keptChars] with (expose_names; try finish)
  all_goals (unfold Pure.keptChars; split_ifs <;> omega)

prove_correct rowsBefore by
  velvet_vcgen [rowsBefore] with finish

prove_correct boxRow by
  velvet_vcgen [boxRow] with (expose_names; try finish)
  all_goals first
    | exact (rowsBefore_zero heights).symm
    | (rw [rowsBefore_succ heights k (by omega)]; omega)
    | (have hk : k = i := by omega
       subst hk
       rw [rowsBefore_succ heights k require_1]
       omega)

prove_correct spotSpineAt84 by
  velvet_vcgen [spotSpineAt84] with (expose_names)
  all_goals decide

prove_correct spotSpineAt64 by
  velvet_vcgen [spotSpineAt64] with (expose_names)
  all_goals decide

prove_correct spotSpinePushedByRails by
  velvet_vcgen [spotSpinePushedByRails] with (expose_names)
  all_goals decide

prove_correct spotThirdRailAscii by
  velvet_vcgen [spotThirdRailAscii] with (expose_names)
  all_goals decide

prove_correct spotContractsBox by
  velvet_vcgen [spotContractsBox] with (expose_names)
  all_goals simp [Pure.spotContractsBox, Pure.boxLeft, Pure.halfOf]

prove_correct spotArrowIntoContracts by
  velvet_vcgen [spotArrowIntoContracts] with (expose_names)
  all_goals decide

prove_correct spotRepairArm by
  velvet_vcgen [spotRepairArm] with (expose_names)
  all_goals decide

prove_correct spotStopsStackedAt69 by
  velvet_vcgen [spotStopsStackedAt69] with (expose_names)
  all_goals decide

prove_correct spotBranchesAt56 by
  velvet_vcgen [spotBranchesAt56] with (expose_names)
  all_goals (
    simp only [Pure.wideFrom] at ensures_2
    cases a <;> simp_all)

prove_correct spotReturnLinesAt57 by
  velvet_vcgen [spotReturnLinesAt57] with (expose_names)
  all_goals (
    apply ensures_3 (by simp [Pure.wideFrom])
    intro j hj
    have hj3 : j < 3 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide)

prove_correct spotCutLabel by
  velvet_vcgen [spotCutLabel] with (expose_names)
  all_goals decide

prove_correct spotThirdBoxRow by
  velvet_vcgen [spotThirdBoxRow] with (expose_names)
  all_goals first
    | decide
    | (rw [ensures_3]; simp [Pure.rowsBefore])
