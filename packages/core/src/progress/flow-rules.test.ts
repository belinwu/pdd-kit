import assert from "node:assert/strict";
import { test } from "node:test";
import { armColumn, arrowLength, boxLeft, keptChars, railColumn, shapeIndex, spineBand, spineColumn, spotLabelsClearLastRail, spotSecondBoxRow, spotThirdBoxRow, stopsBeside, wideFits } from "./flow-rules.ts";

// The proof tests of flow-rules.ts whose contracts name only their parameters: each proves from the imported contract.

// pdd_spot: At 84 columns the spine stands at column 33.
//@ ensures \result === 33
export function spotSpineBandAt84(): number {
  return spineBand(84, false);
}

// pdd_spot: Below 70 columns the ASCII spine stands at column 31.
//@ ensures \result === 31
export function spotSpineBandAt64Ascii(): number {
  return spineBand(64, true);
}

// pdd_spot: A label 15 long from column 16 pushes the spine from column 29 to column 32.
//@ ensures \result === 32
export function spotSpinePushedByLabels(): number {
  return spineColumn(29, 16, 15, 8);
}

// pdd_spot: In ASCII, the third return line stands at column 14.
//@ ensures \result === 14
export function spotThirdRailAscii(): number {
  return railColumn(2, true);
}

// pdd_spot: The contracts box, 15 long, starts at column 22 on a spine at column 29.
//@ ensures \result === 22
export function spotContractsBox(): number {
  return boxLeft(29, 15, 7, 10);
}

// pdd_spot: The code+proof box, 16 long, starts at column 21 on a spine at column 29, its middle on the spine.
//@ ensures \result === 21
export function spotEvenBox(): number {
  return boxLeft(29, 16, 8, 10);
}

// pdd_spot: The arrow from the return line at column 8 into a box at column 22 has 12 line characters.
//@ ensures \result === 12
export function spotArrowIntoContracts(): number {
  return arrowLength(8, 22);
}

// pdd_spot: The security loop's arm stands at column 47 when its label is 11 long on a spine at column 33.
//@ ensures \result === 47
export function spotRepairArm(): number {
  return armColumn(33, 41, 11);
}

// pdd_spot: The security loop's arm stands three columns past a box ending before column 41, when its label needs less.
//@ ensures \result === 44
export function spotArmClearsBox(): number {
  return armColumn(33, 41, 7);
}

// pdd_spot: At 69 columns, blocked and failed stand one under the other.
//@ ensures \result === false
export function spotStopsStackedAt69(): boolean {
  return stopsBeside(69, 33, 10, 18, 35, 12, 19);
}

// pdd_spot: At 84 columns, blocked and failed stand one under the other when the left stop would reach the return lines.
//@ ensures \result === false
export function spotStopsClearTheRails(): boolean {
  return stopsBeside(84, 30, 13, 18, 32, 15, 19);
}

// pdd_spot: At 80 columns, a row 81 long makes the chart list each jump as a branch.
//@ ensures \result === false
export function spotWideRowTooLong(): boolean {
  const lengths = [56, 81];
  const asciiLengths = [56, 80];
  return wideFits(80, lengths, asciiLengths);
}

// pdd_spot: At 56 columns, the chart lists each jump as a branch, even when its rows would fit.
//@ ensures \result === false
export function spotBranchesAt56(): boolean {
  const lengths = [56, 40];
  const asciiLengths = [56, 42];
  return wideFits(56, lengths, asciiLengths);
}

// pdd_spot: At 57 columns, a row 58 long in ASCII makes both styles list each jump as a branch.
//@ ensures \result === false
export function spotAsciiRowDecidesAt57(): boolean {
  const lengths = [56, 57];
  const asciiLengths = [58, 57];
  return wideFits(57, lengths, asciiLengths);
}

// pdd_spot: A label 20 long in 10 columns keeps 9 characters and its ellipsis.
//@ ensures \result === 9
export function spotCutLabel(): number {
  return keptChars(20, 10, 1);
}

// pdd_spot: A label exactly as long as its room is kept whole.
//@ ensures \result === 10
export function spotWholeLabel(): number {
  return keptChars(10, 10, 1);
}

// pdd_spot: In one column a row keeps its first character, a step's mark.
//@ ensures \result === 1
export function spotMarkAtOneColumn(): number {
  return keptChars(9, 1, 1);
}

// pdd_spot: At 3 columns a branch takes its barest shape, the name of the box it went back to, whole.
//@ ensures \result === 6
export function spotBranchNamesItsBoxAt3(): number {
  const lengths = [29, 23, 19, 17, 15, 9, 3];
  const asciiLengths = [31, 25, 21, 18, 15, 9, 3];
  return shapeIndex(3, lengths, asciiLengths);
}

// pdd_spot: At 16 columns a branch takes its fifth shape, the first that fits in both styles.
//@ ensures \result === 4
export function spotBranchShapeAt16(): number {
  const lengths = [29, 23, 19, 17, 15];
  const asciiLengths = [31, 25, 21, 18, 15];
  return shapeIndex(16, lengths, asciiLengths);
}

test("spotSpineBandAt84", () => assert.equal(spotSpineBandAt84(), 33));
test("spotSpineBandAt64Ascii", () => assert.equal(spotSpineBandAt64Ascii(), 31));
test("spotSpinePushedByLabels", () => assert.equal(spotSpinePushedByLabels(), 32));
test("spotThirdRailAscii", () => assert.equal(spotThirdRailAscii(), 14));
test("spotContractsBox", () => assert.equal(spotContractsBox(), 22));
test("spotEvenBox", () => assert.equal(spotEvenBox(), 21));
test("spotArrowIntoContracts", () => assert.equal(spotArrowIntoContracts(), 12));
test("spotRepairArm", () => assert.equal(spotRepairArm(), 47));
test("spotArmClearsBox", () => assert.equal(spotArmClearsBox(), 44));
test("spotStopsStackedAt69", () => assert.equal(spotStopsStackedAt69(), false));
test("spotStopsClearTheRails", () => assert.equal(spotStopsClearTheRails(), false));
test("spotWideRowTooLong", () => assert.equal(spotWideRowTooLong(), false));
test("spotBranchNamesItsBoxAt3", () => assert.equal(spotBranchNamesItsBoxAt3(), 6));
test("spotLabelsClearLastRail", () => assert.ok(spotLabelsClearLastRail() >= 2));
test("spotBranchesAt56", () => assert.equal(spotBranchesAt56(), false));
test("spotAsciiRowDecidesAt57", () => assert.equal(spotAsciiRowDecidesAt57(), false));
test("spotCutLabel", () => assert.equal(spotCutLabel(), 9));
test("spotWholeLabel", () => assert.equal(spotWholeLabel(), 10));
test("spotMarkAtOneColumn", () => assert.equal(spotMarkAtOneColumn(), 1));
test("spotBranchShapeAt16", () => assert.equal(spotBranchShapeAt16(), 4));
test("spotThirdBoxRow", () => assert.equal(spotThirdBoxRow(), 5));
test("spotSecondBoxRow", () => assert.equal(spotSecondBoxRow(), 3));

// pdd_refute: spine_ignores_the_labels
//@ skip
//@ ensures \result === 29
export function refuteSpinePushedByLabels(): number {
  return spotSpinePushedByLabels();
}

// pdd_refute: box_starts_at_the_spine
//@ skip
//@ ensures \result === 29
export function refuteContractsBox(): number {
  return spotContractsBox();
}

// pdd_refute: even_box_starts_a_column_right
//@ skip
//@ ensures \result === 22
export function refuteEvenBox(): number {
  return spotEvenBox();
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

// pdd_refute: unicode_alone_decides_the_layout
//@ skip
//@ ensures \result === true
export function refuteAsciiRowDecidesAt57(): boolean {
  return spotAsciiRowDecidesAt57();
}

// pdd_refute: cut_label_drops_the_ellipsis
//@ skip
//@ ensures \result === 10
export function refuteCutLabel(): number {
  return spotCutLabel();
}

// pdd_refute: branch_keeps_a_shape_too_wide
//@ skip
//@ ensures \result === 3
export function refuteBranchShapeAt16(): number {
  return spotBranchShapeAt16();
}

// pdd_refute: third_rail_ignores_ascii_tags
//@ skip
//@ ensures \result === 12
export function refuteThirdRailAscii(): number {
  return spotThirdRailAscii();
}

// pdd_refute: one_column_keeps_nothing
//@ skip
//@ ensures \result === 0
export function refuteMarkAtOneColumn(): number {
  return spotMarkAtOneColumn();
}

// pdd_refute: box_row_ignores_the_lead
//@ skip
//@ ensures \result === 4
export function refuteThirdBoxRow(): number {
  return spotThirdBoxRow();
}

// pdd_refute: stops_beside_over_the_return_lines
//@ skip
//@ ensures \result === true
export function refuteStopsClearTheRails(): boolean {
  return spotStopsClearTheRails();
}

// pdd_refute: wide_chart_keeps_a_row_too_long
//@ skip
//@ ensures \result === true
export function refuteWideRowTooLong(): boolean {
  return spotWideRowTooLong();
}

// pdd_refute: narrow_branch_cuts_its_box_name
//@ skip
//@ ensures \result === 5
export function refuteBranchNamesItsBoxAt3(): number {
  return spotBranchNamesItsBoxAt3();
}

// pdd_refute: labels_touch_the_last_rail
//@ skip
//@ ensures \result >= 3
export function refuteLabelsClearLastRail(): number {
  return spotLabelsClearLastRail();
}
