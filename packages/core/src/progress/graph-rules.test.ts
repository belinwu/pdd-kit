import assert from "node:assert/strict";
import { test } from "node:test";
import { spotCurrentMilestone, spotEqualMilestonesNotLeft, spotEqualMilestonesNotRedone, spotFinishedBeatsStopped, spotFirstEntryNotRedone, spotFourJumpsFoldToThirdMostRecent, spotJumpsLandingOnMilestone, spotJumpsLeavingMilestone, spotRepairsAfterLastPlanningEntry, spotRepairsWithoutPlanning, spotSingleEntryNotLeft, spotStoppedMilestone, spotThreeJumpsDoNotFold, spotUnstartedMilestone, type MilestoneStatus } from "./graph-rules.ts";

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

// pdd_refute: stopped_beats_finished
//@ skip
//@ ensures \result === "stopped"
export function refuteFinishedBeatsStopped(): MilestoneStatus {
  return spotFinishedBeatsStopped();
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
