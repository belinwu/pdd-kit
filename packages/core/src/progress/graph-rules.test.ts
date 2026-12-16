import assert from "node:assert/strict";
import { test } from "node:test";
import { milestoneStatus, spotAllowedMoveRedone, spotCodeEntryIsNotPlanning, spotNoTries, spotRefusedMoveNotRedone, spotTriesAfterRestart, spotEqualMilestonesNotLeft, spotEqualMilestonesNotRedone, spotFirstEntryNotRedone, spotFourJumpsFoldToThirdMostRecent, spotJumpsLandingOnMilestone, spotJumpsLeavingMilestone, spotRepairsAfterLastPlanningEntry, spotRepairsWithoutPlanning, spotSingleEntryNotLeft, spotThreeJumpsDoNotFold, type MilestoneStatus } from "./graph-rules.ts";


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
