import assert from "node:assert/strict";
import { test } from "node:test";
import { focusIndex, milestoneStatus, spotAllowedMoveRedone, spotCodeEntryIsNotPlanning, spotEqualMilestonesNotLeft, spotEqualMilestonesNotRedone, spotFinishedLoopTries, spotFirstEntryNotRedone, spotFourJumpsFoldToThirdMostRecent, spotJumpsLandingOnMilestone, spotJumpsLeavingMilestone, spotNoPlanNoPlanGroups, spotNoTries, spotPlanAddsItsStages, spotRefusedMoveNotRedone, spotRepairsAfterLastPlanningEntry, spotRepairsWithoutPlanning, spotReviewersOnTheirTry, spotSetupInstalling, spotSingleEntryNotLeft, spotThreeJumpsDoNotFold, spotTriesAfterRestart, type MilestoneStatus } from "./graph-rules.ts";


// milestoneStatus's contract names only its parameters, so these spots hold through it alone.

// pdd_spot: Even the first milestone is to do when the plan has no recorded steps.
//@ ensures \result === "to-do"
export function spotUnstartedMilestone(): MilestoneStatus {
  const noStep = -1;
  return milestoneStatus(0, noStep, false, false);
}

// pdd_spot: The current milestone is done when it is both finished and stopped.
//@ ensures \result === "done"
export function spotFinishedBeatsStopped(): MilestoneStatus {
  return milestoneStatus(5, 5, true, true);
}

// pdd_spot: A stopped current milestone is marked stopped if it is unfinished.
//@ ensures \result === "stopped"
export function spotStoppedMilestone(): MilestoneStatus {
  return milestoneStatus(6, 6, false, true);
}

// pdd_spot: An unfinished current milestone that has not stopped is marked now.
//@ ensures \result === "now"
export function spotCurrentMilestone(): MilestoneStatus {
  return milestoneStatus(3, 3, false, false);
}

test("spotUnstartedMilestone", () => assert.equal(spotUnstartedMilestone(), "to-do"));
test("spotFinishedBeatsStopped", () => assert.equal(spotFinishedBeatsStopped(), "done"));
test("spotStoppedMilestone", () => assert.equal(spotStoppedMilestone(), "stopped"));
test("spotCurrentMilestone", () => assert.equal(spotCurrentMilestone(), "now"));
test("spotFirstEntryNotRedone", () => assert.equal(spotFirstEntryNotRedone(), 0));
test("spotEqualMilestonesNotRedone", () => assert.equal(spotEqualMilestonesNotRedone(), 0));
test("spotJumpsLandingOnMilestone", () => assert.equal(spotJumpsLandingOnMilestone(), 2));
test("spotSingleEntryNotLeft", () => assert.equal(spotSingleEntryNotLeft(), 0));
test("spotEqualMilestonesNotLeft", () => assert.equal(spotEqualMilestonesNotLeft(), 0));
test("spotJumpsLeavingMilestone", () => assert.equal(spotJumpsLeavingMilestone(), 1));
test("spotThreeJumpsDoNotFold", () => assert.equal(spotThreeJumpsDoNotFold(), 0));
test("spotFourJumpsFoldToThirdMostRecent", () => assert.equal(spotFourJumpsFoldToThirdMostRecent(), 4));
test("spotRepairsAfterLastPlanningEntry", () => assert.equal(spotRepairsAfterLastPlanningEntry(), 1));
test("spotRepairsWithoutPlanning", () => assert.equal(spotRepairsWithoutPlanning(), 2));
test("spotRefusedMoveNotRedone", () => assert.equal(spotRefusedMoveNotRedone(), 0));
test("spotAllowedMoveRedone", () => assert.equal(spotAllowedMoveRedone(), 1));
test("spotTriesAfterRestart", () => assert.equal(spotTriesAfterRestart(), 2));
test("spotNoTries", () => assert.equal(spotNoTries(), 0));

// pdd_refute: stopped_beats_finished
//@ skip
//@ ensures \result === "stopped"
export function refuteFinishedBeatsStopped(): MilestoneStatus {
  return milestoneStatus(5, 5, true, true);
}

// pdd_refute: redone_counts_jump_origins
//@ skip
//@ ensures \result === 1
export function refuteJumpsLandingOnMilestone(): number {
  return spotJumpsLandingOnMilestone();
}

// pdd_refute: left_counts_jump_landings
//@ skip
//@ ensures \result === 2
export function refuteJumpsLeavingMilestone(): number {
  return spotJumpsLeavingMilestone();
}

// pdd_refute: fold_starts_at_jump_origin
//@ skip
//@ ensures \result === 3
export function refuteFourJumpsFoldToThirdMostRecent(): number {
  return spotFourJumpsFoldToThirdMostRecent();
}

// pdd_refute: counts_repairs_after_first_planning_entry
//@ skip
//@ ensures \result === 2
export function refuteRepairsAfterLastPlanningEntry(): number {
  return spotRepairsAfterLastPlanningEntry();
}

// pdd_refute: refused_move_counts_as_redone
//@ skip
//@ ensures \result === 1
export function refuteRefusedMoveNotRedone(): number {
  return spotRefusedMoveNotRedone();
}

// pdd_refute: tries_count_the_longest_round
//@ skip
//@ ensures \result === 3
export function refuteTriesAfterRestart(): number {
  return spotTriesAfterRestart();
}
test("spotCodeEntryIsNotPlanning", () => assert.equal(spotCodeEntryIsNotPlanning(), 2));

// focusIndex's contract names only its parameters, so these spots hold through it alone.

// pdd_spot: A record with no plan focuses none, so no plan is drawn.
//@ ensures \result === -1
export function spotNoPlanNoFocus(): number {
  return focusIndex("", "", [], [], []);
}

// pdd_spot: A record with no plan focuses none even while a plan is the active entry.
//@ ensures \result === -1
export function spotActivePlanNoPlans(): number {
  return focusIndex("plan", "refunds", [], [], []);
}

// pdd_spot: With no active plan, the plan whose last step is latest is focused.
//@ ensures \result === 1
export function spotLatestPlanFocused(): number {
  return focusIndex("setup", "", ["ledger", "refunds", "payouts"], ["2026-12-01", "2026-12-03", "2026-12-02"], [true, true, true]);
}

// pdd_spot: With no active plan and no plan moved, the first plan is focused.
//@ ensures \result === 0
export function spotFirstPlanFocused(): number {
  return focusIndex("", "", ["ledger", "refunds"], ["", ""], [false, false]);
}

// pdd_spot: An active plan that the record no longer holds focuses none.
//@ ensures \result === -1
export function spotActivePlanGone(): number {
  return focusIndex("plan", "gone", ["ledger", "refunds"], ["2026-12-01", "2026-12-03"], [true, true]);
}

test("spotNoPlanNoFocus", () => assert.equal(spotNoPlanNoFocus(), -1));
test("spotActivePlanNoPlans", () => assert.equal(spotActivePlanNoPlans(), -1));
test("spotLatestPlanFocused", () => assert.equal(spotLatestPlanFocused(), 1));
test("spotFirstPlanFocused", () => assert.equal(spotFirstPlanFocused(), 0));
test("spotActivePlanGone", () => assert.equal(spotActivePlanGone(), -1));
test("spotReviewersOnTheirTry", () => assert.equal(spotReviewersOnTheirTry(), "try 2 of 5"));
test("spotFinishedLoopTries", () => assert.equal(spotFinishedLoopTries(), "2 tries"));
test("spotSetupInstalling", () => assert.equal(spotSetupInstalling(), "Verus: installing it"));
test("spotNoPlanNoPlanGroups", () => assert.equal(spotNoPlanNoPlanGroups(), 1));
test("spotPlanAddsItsStages", () => assert.equal(spotPlanAddsItsStages(), 4));

// pdd_refute: latest_plan_loses_to_the_first
//@ skip
//@ ensures \result === 0
export function refuteLatestPlanFocused(): number {
  return focusIndex("setup", "", ["ledger", "refunds", "payouts"], ["2026-12-01", "2026-12-03", "2026-12-02"], [true, true, true]);
}

// pdd_refute: missing_active_plan_falls_back_to_the_first
//@ skip
//@ ensures \result === 0
export function refuteActivePlanGone(): number {
  return focusIndex("plan", "gone", ["ledger", "refunds"], ["2026-12-01", "2026-12-03"], [true, true]);
}

// pdd_refute: reviewers_try_counts_attacks
//@ skip
//@ ensures \result === "try 0 of 10"
export function refuteReviewersOnTheirTry(): string {
  return spotReviewersOnTheirTry();
}

// pdd_refute: finished_loop_shows_its_first_try
//@ skip
//@ ensures \result === "1 try"
export function refuteFinishedLoopTries(): string {
  return spotFinishedLoopTries();
}

// pdd_refute: no_plan_still_draws_its_stages
//@ skip
//@ ensures \result === 4
export function refuteNoPlanNoPlanGroups(): number {
  return spotNoPlanNoPlanGroups();
}

// pdd_refute: unmoved_plans_focus_the_last
//@ skip
//@ ensures \result === 1
export function refuteFirstPlanFocused(): number {
  return focusIndex("", "", ["ledger", "refunds"], ["", ""], [false, false]);
}

// pdd_refute: active_plan_focuses_one_with_no_plans
//@ skip
//@ ensures \result === 0
export function refuteActivePlanNoPlans(): number {
  return focusIndex("plan", "refunds", [], [], []);
}

// pdd_refute: installing_setup_reads_as_set_up
//@ skip
//@ ensures \result === "Verus is set up"
export function refuteSetupInstalling(): string {
  return spotSetupInstalling();
}

// pdd_refute: plan_stages_replace_the_setup
//@ skip
//@ ensures \result === 3
export function refutePlanAddsItsStages(): number {
  return spotPlanAddsItsStages();
}
