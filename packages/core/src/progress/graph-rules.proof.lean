import «graph-rules.def»
import «graph-rules.spec»

set_option velvet.semantics.termination "total"

open GraphRules

prove_correct milestoneStatus by
  velvet_vcgen [milestoneStatus] with (expose_names; try finish)
  all_goals (unfold Pure.milestoneStatus; split_ifs <;> simp_all <;> omega)

prove_correct isJump by
  velvet_vcgen [isJump] with (expose_names; try finish)
  all_goals (unfold Pure.isJump; simp)

prove_correct jumpsInto by
  velvet_vcgen [jumpsInto] with finish

prove_correct jumpsOutOf by
  velvet_vcgen [jumpsOutOf] with finish

prove_correct redoneCount by
  velvet_vcgen [redoneCount] with (expose_names; try finish)
  all_goals first
    | exact (jumpsInto_zero ms legal m).symm
    | (rw [jumpsInto_succ ms legal m k h_loop]; simp only [Pure.isJump] at *; split_ifs <;> simp_all <;> omega)

prove_correct leftCount by
  velvet_vcgen [leftCount] with (expose_names; try finish)
  all_goals first
    | exact (jumpsOutOf_zero ms legal m).symm
    | (rw [jumpsOutOf_succ ms legal m k h_loop]; simp only [Pure.isJump] at *; split_ifs <;> simp_all <;> omega)

prove_correct foldStart by
  velvet_vcgen [foldStart] with (expose_names; try finish)
  all_goals simp only [shownJumps] at *
  all_goals first
    | omega
    | (rw [jumpsOutOf_zero]; split_ifs <;> omega)
    | exact (jumpsOutOf_zero ms legal m).symm
    | (have hn : ¬ (Pure.isJump ms legal k = true ∧ ms[k - 1]! = m) := by
         rintro ⟨hj, hm⟩
         apply if_cond_1
         simp only [Pure.isJump, decide_eq_true_eq] at hj
         simp only [Bool.and_eq_true, decide_eq_true_eq]
         exact ⟨⟨⟨hj.1, hj.2.2.2.1⟩, hj.2.2.2.2⟩, hm⟩
       rw [jumpsOutOf_succ ms legal m k h_loop, if_neg hn]
       omega)
    | (rw [jumpsOutOf_succ ms legal m k h_loop]
       simp only [Pure.isJump, Bool.and_eq_true, decide_eq_true_eq] at *
       split_ifs <;> simp_all <;> omega)
    | (have hk : k = ms.size := by omega
       subst hk
       have hf := invariant_6.mpr (by omega)
       have hs := invariant_7 hf
       first
         | omega
         | (split_ifs <;> omega)
         | (intro _; exact ⟨hs.1, by omega, hs.2.2.1, hs.2.2.2.1⟩))
    | exact foldStart_found ms legal m a seen k found h_loop require_1 if_cond_1 if_cond_2 invariant_5

prove_correct roundStart by
  velvet_vcgen [roundStart] with finish

prove_correct repairsBetween by
  velvet_vcgen [repairsBetween] with finish

prove_correct lastTryIn by
  velvet_vcgen [lastTryIn] with finish

prove_correct lastTry by
  velvet_vcgen [lastTry] with (expose_names; try finish)
  all_goals first
    | exact (lastTryIn_zero flags tries).symm
    | (rw [lastTryIn_succ flags tries k h_loop (by omega)]; simp_all)

prove_correct repairCount by
  velvet_vcgen [repairCount] with (expose_names; try finish)
  all_goals first
    | exact (roundStart_zero ms).symm
    | exact (repairsBetween_self repairs start).symm
    | (subst invariant_2; have := roundStart_le ms i; omega)
    | (rw [roundStart_succ ms i h_loop]; simp_all)
    | (rw [repairsBetween_succ repairs start k invariant_3 (by omega)]; simp_all)

prove_correct spotUnstartedMilestone by
  velvet_vcgen [spotUnstartedMilestone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotUnstartedMilestone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotFinishedBeatsStopped by
  velvet_vcgen [spotFinishedBeatsStopped] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotFinishedBeatsStopped, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotStoppedMilestone by
  velvet_vcgen [spotStoppedMilestone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotStoppedMilestone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotCurrentMilestone by
  velvet_vcgen [spotCurrentMilestone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotCurrentMilestone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotFirstEntryNotRedone by
  velvet_vcgen [spotFirstEntryNotRedone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotFirstEntryNotRedone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotEqualMilestonesNotRedone by
  velvet_vcgen [spotEqualMilestonesNotRedone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotEqualMilestonesNotRedone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotJumpsLandingOnMilestone by
  velvet_vcgen [spotJumpsLandingOnMilestone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotJumpsLandingOnMilestone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotSingleEntryNotLeft by
  velvet_vcgen [spotSingleEntryNotLeft] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotSingleEntryNotLeft, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotEqualMilestonesNotLeft by
  velvet_vcgen [spotEqualMilestonesNotLeft] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotEqualMilestonesNotLeft, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotJumpsLeavingMilestone by
  velvet_vcgen [spotJumpsLeavingMilestone] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotJumpsLeavingMilestone, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotThreeJumpsDoNotFold by
  velvet_vcgen [spotThreeJumpsDoNotFold] with (expose_names)
  all_goals simp [shownJumps] at *
  all_goals (
    have h : Pure.jumpsOutOf #[0, 1, 2, 1, 2, 1, 2, 1] #[true, true, true, true, true, true, true, true] 2 8 = 3 := by simp [Pure.jumpsOutOf, Pure.isJump]
    simp [h] at ensures_3
    omega)

prove_correct spotFourJumpsFoldToThirdMostRecent by
  velvet_vcgen [spotFourJumpsFoldToThirdMostRecent] with (expose_names)
  all_goals simp [shownJumps] at *
  all_goals (
    have h : Pure.jumpsOutOf #[0, 2, 1, 2, 1, 2, 1, 0, 2, 1] #[true, true, true, true, true, true, true, true, true, true] 2 10 = 4 := by simp [Pure.jumpsOutOf, Pure.isJump]
    simp [h] at ensures_2 ensures_4
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp [Pure.jumpsOutOf, Pure.isJump] at ensures_2 ensures_4; done))

prove_correct spotRepairsAfterLastPlanningEntry by
  velvet_vcgen [spotRepairsAfterLastPlanningEntry] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotRepairsAfterLastPlanningEntry, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotRepairsWithoutPlanning by
  velvet_vcgen [spotRepairsWithoutPlanning] with (expose_names; try finish)
  all_goals first
    | (simp only [Pure.spotRepairsWithoutPlanning, Pure.milestoneStatus]; decide)
    | (simp_all [Pure.jumpsInto, Pure.jumpsOutOf, Pure.isJump, Pure.roundStart, Pure.repairsBetween, shownJumps])

prove_correct spotRefusedMoveNotRedone by
  velvet_vcgen [spotRefusedMoveNotRedone] with (expose_names; try finish)
  all_goals (simp_all [Pure.jumpsInto, Pure.isJump, Pure.lastTryIn])

prove_correct spotAllowedMoveRedone by
  velvet_vcgen [spotAllowedMoveRedone] with (expose_names; try finish)
  all_goals (simp_all [Pure.jumpsInto, Pure.isJump, Pure.lastTryIn])

prove_correct spotTriesAfterRestart by
  velvet_vcgen [spotTriesAfterRestart] with (expose_names; try finish)
  all_goals (simp_all [Pure.jumpsInto, Pure.isJump, Pure.lastTryIn])

prove_correct spotNoTries by
  velvet_vcgen [spotNoTries] with (expose_names; try finish)
  all_goals (simp_all [Pure.jumpsInto, Pure.isJump, Pure.lastTryIn])
