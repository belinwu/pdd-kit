import assert from "node:assert/strict";
import { test } from "node:test";
import { milestoneShortName, statusMarkOf } from "./marks.ts";

// The contracts of marks.ts name only their parameters, so these spots hold through them alone.

// pdd_spot: In ASCII the current step is marked [>].
//@ ensures \result === "[>]"
export function spotAsciiNow(): string {
  return statusMarkOf("now", true);
}

// pdd_spot: In Unicode a stopped step is marked ✗.
//@ ensures \result === "✗"
export function spotUnicodeStopped(): string {
  return statusMarkOf("stopped", false);
}

// pdd_spot: The sixth milestone is the code and its proof.
//@ ensures \result === "code+proof"
export function spotSixthMilestone(): string {
  return milestoneShortName(5);
}

// pdd_spot: Past the eighth milestone there is no name.
//@ ensures \result === ""
export function spotPastTheLast(): string {
  return milestoneShortName(8);
}

test("spotAsciiNow", () => assert.equal(spotAsciiNow(), "[>]"));
test("spotUnicodeStopped", () => assert.equal(spotUnicodeStopped(), "✗"));
test("spotSixthMilestone", () => assert.equal(spotSixthMilestone(), "code+proof"));
test("spotPastTheLast", () => assert.equal(spotPastTheLast(), ""));

// pdd_refute: ascii_keeps_unicode_marks
//@ skip
//@ ensures \result === "●"
export function refuteAsciiNow(): string {
  return statusMarkOf("now", true);
}

// pdd_refute: milestones_counted_from_one
//@ skip
//@ ensures \result === "security"
export function refuteSixthMilestone(): string {
  return milestoneShortName(5);
}
