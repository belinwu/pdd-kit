import assert from "node:assert/strict";
import { test } from "node:test";
import { spotChartFitsThree, spotCutFitsWidth, spotHalfOfFive, spotOneBoxSameRows, spotPutAtEnd, spotPutOverIsLeftOut, spotTwoBoxesInOrder } from "./flow-chart.ts";

test("spotCutFitsWidth", () => assert.equal(spotCutFitsWidth(), 5));
test("spotPutOverIsLeftOut", () => assert.equal(spotPutOverIsLeftOut(), 1));
test("spotPutAtEnd", () => assert.equal(spotPutAtEnd(), 8));
test("spotHalfOfFive", () => assert.equal(spotHalfOfFive(), 2));
test("spotOneBoxSameRows", () => assert.equal(spotOneBoxSameRows(), true));
test("spotTwoBoxesInOrder", () => assert.equal(spotTwoBoxesInOrder(), true));
test("spotChartFitsThree", () => assert.equal(spotChartFitsThree(), 3));

// pdd_refute: cut_row_runs_past_the_width
//@ skip
//@ ensures \result > 5
export function refuteCutFitsWidth(): number {
  return spotCutFitsWidth();
}

// pdd_refute: part_drawn_over_another
//@ skip
//@ ensures \result === 2
export function refutePutOverIsLeftOut(): number {
  return spotPutOverIsLeftOut();
}

// pdd_refute: row_ends_before_its_last_part
//@ skip
//@ ensures \result === 7
export function refutePutAtEnd(): number {
  return spotPutAtEnd();
}

// pdd_refute: half_rounds_up
//@ skip
//@ ensures \result === 3
export function refuteHalfOfFive(): number {
  return spotHalfOfFive();
}

// pdd_refute: ascii_draws_other_rows
//@ skip
//@ ensures \result === false
export function refuteOneBoxSameRows(): boolean {
  return spotOneBoxSameRows();
}

// pdd_refute: boxes_out_of_order
//@ skip
//@ ensures \result === false
export function refuteTwoBoxesInOrder(): boolean {
  return spotTwoBoxesInOrder();
}

// pdd_refute: chart_row_past_three_columns
//@ skip
//@ ensures \result > 3
export function refuteChartFitsThree(): number {
  return spotChartFitsThree();
}
