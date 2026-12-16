import assert from "node:assert/strict";
import { test } from "node:test";
import { spotFifthStationSlot, spotFourthStationWraps, spotHeight, spotLeftwardRowStartsRight, spotNarrowColumn, spotPlainLabel, spotRowCut, spotSecondMark, spotSecondMarkAscii, spotSecondMarkColumn, spotSelectedLabel } from "./metro-map.ts";

// The proof tests are in metro-map.ts, beside the helpers their contracts name; these run them and refute their wrong twins.
test("spotFourthStationWraps", () => assert.equal(spotFourthStationWraps(), 1));
test("spotFifthStationSlot", () => assert.equal(spotFifthStationSlot(), 1));
test("spotLeftwardRowStartsRight", () => assert.equal(spotLeftwardRowStartsRight(), 26));
test("spotNarrowColumn", () => assert.equal(spotNarrowColumn(), 0));
test("spotSecondMarkColumn", () => assert.equal(spotSecondMarkColumn(), 14));
test("spotSecondMark", () => assert.equal(spotSecondMark(), "●"));
test("spotSecondMarkAscii", () => assert.equal(spotSecondMarkAscii(), "*"));
test("spotSelectedLabel", () => assert.equal(spotSelectedLabel(), "SSSSSSSSS"));
test("spotPlainLabel", () => assert.equal(spotPlainLabel(), "      "));
test("spotRowCut", () => assert.equal(spotRowCut(), 3));
test("spotHeight", () => assert.equal(spotHeight(), 3));

// pdd_refute: fourth_station_stays_on_the_first_row
//@ skip
//@ ensures \result === 0
export function refuteFourthStationWraps(): number {
  return spotFourthStationWraps();
}

// pdd_refute: fifth_station_starts_its_row
//@ skip
//@ ensures \result === 0
export function refuteFifthStationSlot(): number {
  return spotFifthStationSlot();
}

// pdd_refute: leftward_row_starts_at_the_left
//@ skip
//@ ensures \result === 2
export function refuteLeftwardRowStartsRight(): number {
  return spotLeftwardRowStartsRight();
}

// pdd_refute: narrow_map_keeps_the_columns
//@ skip
//@ ensures \result === 14
export function refuteNarrowColumn(): number {
  return spotNarrowColumn();
}

// pdd_refute: mark_at_the_first_station_column
//@ skip
//@ ensures \result === 2
export function refuteSecondMarkColumn(): number {
  return spotSecondMarkColumn();
}

// pdd_refute: now_marked_done
//@ skip
//@ ensures \result === "✓"
export function refuteSecondMark(): string {
  return spotSecondMark();
}

// pdd_refute: ascii_keeps_the_unicode_mark
//@ skip
//@ ensures \result === "●"
export function refuteSecondMarkAscii(): string {
  return spotSecondMarkAscii();
}

// pdd_refute: selected_label_in_its_status_tone
//@ skip
//@ ensures \result === "ggggggggg"
export function refuteSelectedLabel(): string {
  return spotSelectedLabel();
}

// pdd_refute: done_label_muted
//@ skip
//@ ensures \result === "mmmmmm"
export function refutePlainLabel(): string {
  return spotPlainLabel();
}

// pdd_refute: row_wider_than_the_width
//@ skip
//@ ensures \result === 6
export function refuteRowCut(): number {
  return spotRowCut();
}

// pdd_refute: blank_lines_dropped
//@ skip
//@ ensures \result === 0
export function refuteHeight(): number {
  return spotHeight();
}
