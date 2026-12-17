import assert from "node:assert/strict";
import { test } from "node:test";
import { spotContractsHookColumn, spotContractsHookText, spotIntentHookText, spotLabelColumn, spotLabelName, spotNoBracketWithColour, spotReviewersMarkColumn, spotReviewersMarkText, spotSelectedTone, spotShipColumnNarrowest, spotUnselectedTone } from "./compact.ts";

// The proof tests are in compact.ts, beside the helpers their contracts name; these run them and refute their wrong twins.
test("spotReviewersMarkColumn", () => assert.equal(spotReviewersMarkColumn(), 10));
test("spotReviewersMarkText", () => assert.equal(spotReviewersMarkText(), "●"));
test("spotShipColumnNarrowest", () => assert.equal(spotShipColumnNarrowest(), 16));
test("spotContractsHookText", () => assert.equal(spotContractsHookText(), "↩×1"));
test("spotContractsHookColumn", () => assert.equal(spotContractsHookColumn(), 6));
test("spotIntentHookText", () => assert.equal(spotIntentHookText(), ""));
test("spotLabelColumn", () => assert.equal(spotLabelColumn(), 10));
test("spotLabelName", () => assert.equal(spotLabelName(), "reviewers"));
test("spotSelectedTone", () => assert.equal(spotSelectedTone(), "selected"));
test("spotUnselectedTone", () => assert.equal(spotUnselectedTone(), "done"));
test("spotNoBracketWithColour", () => assert.equal(spotNoBracketWithColour(), ""));

// pdd_refute: reviewers_mark_one_column_right
//@ skip
//@ ensures \result === 11
export function refuteReviewersMarkColumn(): number {
  return spotReviewersMarkColumn();
}

// pdd_refute: hook_counts_twice
//@ skip
//@ ensures \result === "↩×2"
export function refuteContractsHookText(): string {
  return spotContractsHookText();
}

// pdd_refute: intent_gets_a_hook
//@ skip
//@ ensures \result === "↩×1"
export function refuteIntentHookText(): string {
  return spotIntentHookText();
}

// pdd_refute: label_under_the_contracts
//@ skip
//@ ensures \result === 6
export function refuteLabelColumn(): number {
  return spotLabelColumn();
}

// pdd_refute: contracts_selected_too
//@ skip
//@ ensures \result === "selected"
export function refuteUnselectedTone(): string {
  return spotUnselectedTone();
}

// pdd_refute: bracket_with_colour
//@ skip
//@ ensures \result === "["
export function refuteNoBracketWithColour(): string {
  return spotNoBracketWithColour();
}
