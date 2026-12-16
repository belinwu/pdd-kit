import assert from "node:assert/strict";
import { test } from "node:test";
import { column, cutKeep, labelRoom, rowLength, shownWidth, spotEightFit, spotFourFit, spotNothingFits, spotSevenSkipped, spotTurnPastWidest, stubRoom, tagShowsCount, trackLabelGap, trackLabelStart, turnAt } from "./metro-rules.ts";

// These rules' contracts name only their parameters, so these spots hold through the contracts alone.

// pdd_spot: The second station of a right-to-left row of four stands at column 26.
//@ ensures \result === 26
export function spotLeftwardColumn(): number {
  return column(1, 4, true);
}

// pdd_spot: The second station of a left-to-right row stands at column 14.
//@ ensures \result === 14
export function spotRightwardColumn(): number {
  return column(1, 4, false);
}

// pdd_spot: With three a row, the row starting at the seventh of eight stations holds the last two.
//@ ensures \result === 2
export function spotShortLastRow(): number {
  return rowLength(6, 8, 3);
}

// pdd_spot: A row that runs left to right turns at the right edge, and the next turns at the left edge.
//@ ensures \result === 47
export function spotTurnAtRight(): number {
  return turnAt(2, 47) + turnAt(3, 47);
}

// pdd_spot: A side track's label between columns 14 and 26, leaving 2 columns empty, starts at column 16.
//@ ensures \result === 16
export function spotTrackLabelCentred(): number {
  return trackLabelStart(14, 2);
}

// pdd_spot: A side track five gaps long holds its label in its third gap.
//@ ensures \result === 2
export function spotTrackLabelMiddleGap(): number {
  return trackLabelGap(5);
}

// pdd_spot: A label at 10 columns of width has 6 columns of room.
//@ ensures \result === 6
export function spotNarrowLabelRoom(): number {
  return labelRoom(10);
}

// pdd_spot: On a map 2 columns wide, a label keeps both columns.
//@ ensures \result === 2
export function spotNarrowMapLabelRoom(): number {
  return labelRoom(2);
}

// pdd_spot: A stub at 60 columns of width has 56 columns of room.
//@ ensures \result === 56
export function spotStubRoom(): number {
  return stubRoom(60);
}

// pdd_spot: A text 20 characters long, cut to 10 columns, keeps 9 characters and its ellipsis.
//@ ensures \result === 9
export function spotCutKeepsAllButOne(): number {
  return cutKeep(20, 10);
}

// pdd_spot: A row 30 columns wide, shown at 12 columns, shows 12.
//@ ensures \result === 12
export function spotRowCut(): number {
  return shownWidth(30, 12);
}

// pdd_spot: A stage tag drops its count when the count would reach the turn.
//@ ensures \result === false
export function spotTagDropsCount(): boolean {
  return tagShowsCount(26, 7, 13, 99, 46);
}

test("spotEightFit", () => assert.equal(spotEightFit(), 8));
test("spotSevenSkipped", () => assert.equal(spotSevenSkipped(), 6));
test("spotFourFit", () => assert.equal(spotFourFit(), 4));
test("spotNothingFits", () => assert.equal(spotNothingFits(), 1));
test("spotTurnPastWidest", () => assert.equal(spotTurnPastWidest(), 47));
test("spotLeftwardColumn", () => assert.equal(spotLeftwardColumn(), 26));
test("spotRightwardColumn", () => assert.equal(spotRightwardColumn(), 14));
test("spotShortLastRow", () => assert.equal(spotShortLastRow(), 2));
test("spotTurnAtRight", () => assert.equal(spotTurnAtRight(), 47));
test("spotTrackLabelCentred", () => assert.equal(spotTrackLabelCentred(), 16));
test("spotTrackLabelMiddleGap", () => assert.equal(spotTrackLabelMiddleGap(), 2));
test("spotNarrowLabelRoom", () => assert.equal(spotNarrowLabelRoom(), 6));
test("spotNarrowMapLabelRoom", () => assert.equal(spotNarrowMapLabelRoom(), 2));
test("spotStubRoom", () => assert.equal(spotStubRoom(), 56));
test("spotCutKeepsAllButOne", () => assert.equal(spotCutKeepsAllButOne(), 9));
test("spotRowCut", () => assert.equal(spotRowCut(), 12));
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

// pdd_refute: turn_touches_the_widest_text
//@ skip
//@ ensures \result === 46
export function refuteTurnPastWidest(): number {
  return spotTurnPastWidest();
}

// pdd_refute: leftward_row_counts_from_the_left
//@ skip
//@ ensures \result === 14
export function refuteLeftwardColumn(): number {
  return column(1, 4, true);
}

// pdd_refute: track_label_starts_at_the_corner
//@ skip
//@ ensures \result === 15
export function refuteTrackLabelCentred(): number {
  return trackLabelStart(14, 2);
}

// pdd_refute: narrow_map_label_has_no_room
//@ skip
//@ ensures \result === 0
export function refuteNarrowMapLabelRoom(): number {
  return labelRoom(2);
}

// pdd_refute: stub_room_is_the_label_room
//@ skip
//@ ensures \result === 11
export function refuteStubRoom(): number {
  return stubRoom(60);
}

// pdd_refute: cut_text_keeps_nothing
//@ skip
//@ ensures \result === 0
export function refuteCutKeepsAllButOne(): number {
  return cutKeep(20, 10);
}

// pdd_refute: cut_row_shows_nothing
//@ skip
//@ ensures \result === 0
export function refuteRowCut(): number {
  return shownWidth(30, 12);
}
