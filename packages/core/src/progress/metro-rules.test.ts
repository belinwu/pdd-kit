import assert from "node:assert/strict";
import { test } from "node:test";
import { spotEightFit, spotFourFit, spotLeftwardColumn, spotNarrowLabelRoom, spotNothingFits, spotSevenSkipped, spotShortLastRow, spotTagDropsCount, spotTrackLabelCentred, spotTurnAtRight, spotTurnPastWidest } from "./metro-rules.ts";

test("spotEightFit", () => assert.equal(spotEightFit(), 8));
test("spotSevenSkipped", () => assert.equal(spotSevenSkipped(), 6));
test("spotFourFit", () => assert.equal(spotFourFit(), 4));
test("spotNothingFits", () => assert.equal(spotNothingFits(), 1));
test("spotLeftwardColumn", () => assert.equal(spotLeftwardColumn(), 26));
test("spotShortLastRow", () => assert.equal(spotShortLastRow(), 2));
test("spotTurnAtRight", () => assert.equal(spotTurnAtRight(), 47));
test("spotTurnPastWidest", () => assert.equal(spotTurnPastWidest(), 47));
test("spotTrackLabelCentred", () => assert.equal(spotTrackLabelCentred(), 16));
test("spotNarrowLabelRoom", () => assert.equal(spotNarrowLabelRoom(), 6));
test("spotTagDropsCount", () => assert.equal(spotTagDropsCount(), false));

// pdd_refute: seven_a_row_when_eight_do_not_fit
//@ skip
//@ ensures \result === 7
export function refuteSevenSkipped(): number {
  return spotSevenSkipped();
}

// pdd_refute: fewest_stations_that_fit
//@ skip
//@ ensures \result === 1
export function refuteFourFit(): number {
  return spotFourFit();
}

// pdd_refute: leftward_row_counts_from_the_left
//@ skip
//@ ensures \result === 14
export function refuteLeftwardColumn(): number {
  return spotLeftwardColumn();
}

// pdd_refute: turn_touches_the_widest_text
//@ skip
//@ ensures \result === 46
export function refuteTurnPastWidest(): number {
  return spotTurnPastWidest();
}

// pdd_refute: track_label_starts_at_the_corner
//@ skip
//@ ensures \result === 15
export function refuteTrackLabelCentred(): number {
  return spotTrackLabelCentred();
}
