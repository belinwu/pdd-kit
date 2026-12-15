import assert from "node:assert/strict";
import { test } from "node:test";
import { spotArrowIntoContracts, spotBranchesAt56, spotContractsBox, spotCutLabel, spotRepairArm, spotReturnLinesAt57, spotSpineAt64, spotSpineAt84, spotSpinePushedByRails, spotStopsStackedAt69, spotThirdBoxRow, spotThirdRailAscii } from "./flow-rules.ts";

test("spotSpineAt84", () => assert.equal(spotSpineAt84(), 33));
test("spotSpineAt64", () => assert.equal(spotSpineAt64(), 29));
test("spotSpinePushedByRails", () => assert.equal(spotSpinePushedByRails(), 32));
test("spotThirdRailAscii", () => assert.equal(spotThirdRailAscii(), 14));
test("spotContractsBox", () => assert.equal(spotContractsBox(), 22));
test("spotArrowIntoContracts", () => assert.equal(spotArrowIntoContracts(), 12));
test("spotRepairArm", () => assert.equal(spotRepairArm(), 47));
test("spotStopsStackedAt69", () => assert.equal(spotStopsStackedAt69(), false));
test("spotBranchesAt56", () => assert.equal(spotBranchesAt56(), false));
test("spotReturnLinesAt57", () => assert.equal(spotReturnLinesAt57(), true));
test("spotCutLabel", () => assert.equal(spotCutLabel(), 9));
test("spotThirdBoxRow", () => assert.equal(spotThirdBoxRow(), 6));

// pdd_refute: spine_ignores_the_labels
//@ skip
//@ ensures \result === 29
export function refuteSpinePushedByRails(): number {
  return spotSpinePushedByRails();
}

// pdd_refute: box_starts_at_the_spine
//@ skip
//@ ensures \result === 29
export function refuteContractsBox(): number {
  return spotContractsBox();
}

// pdd_refute: arrow_stops_short_of_the_box
//@ skip
//@ ensures \result === 11
export function refuteArrowIntoContracts(): number {
  return spotArrowIntoContracts();
}

// pdd_refute: arm_ignores_the_repair_label
//@ skip
//@ ensures \result === 44
export function refuteRepairArm(): number {
  return spotRepairArm();
}

// pdd_refute: return_lines_below_57_columns
//@ skip
//@ ensures \result === true
export function refuteBranchesAt56(): boolean {
  return spotBranchesAt56();
}

// pdd_refute: cut_label_drops_the_ellipsis
//@ skip
//@ ensures \result === 10
export function refuteCutLabel(): number {
  return spotCutLabel();
}

// pdd_refute: box_row_ignores_the_lead
//@ skip
//@ ensures \result === 5
export function refuteThirdBoxRow(): number {
  return spotThirdBoxRow();
}
