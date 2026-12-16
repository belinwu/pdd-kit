import assert from "node:assert/strict";
import { test } from "node:test";
import { mermaidLabel, spotDottedAhead, spotLabelCleaned, spotMoveBack, spotRedoneBox, spotReviewersDiamond, spotSolidProven, spotStoppedSecurity, spotTwoStations } from "./mermaid.ts";

// The proof tests are in mermaid.ts, beside the helpers their contracts name; these run them and refute their wrong twins.
test("spotReviewersDiamond", () => assert.equal(spotReviewersDiamond(), "m2{\"● reviewers? · try 2 of 5\"}:::now"));
test("spotRedoneBox", () => assert.equal(spotRedoneBox(), "m1([\"✓ contracts · redone ×2\"]):::done"));
test("spotStoppedSecurity", () => assert.equal(spotStoppedSecurity(), "m6{\"✗ security? · try 3 of 10\"}:::stopped"));
test("spotDottedAhead", () => assert.equal(spotDottedAhead(), "  m2{\"● reviewers? · try 2 of 5\"}:::now -.->|yes| m3([\"○ plan\"]):::todo"));
test("spotSolidProven", () => assert.equal(spotSolidProven(), "  m6{\"✓ security? · 2 tries\"}:::done -->|proven| m7([\"● ship\"]):::now"));
test("spotMoveBack", () => assert.equal(spotMoveBack(), "  m2 ==>|\"↩ 14:02\"| m1"));
test("spotLabelCleaned", () => assert.equal(spotLabelCleaned(), "a b c"));
test("spotTwoStations", () => assert.deepEqual(spotTwoStations(), [
  "flowchart TD",
  "  m0([\"✓ intent\"]):::done --> m1([\"● contracts · redone ×1\"]):::now",
  "  m6 -.->|blocked or failed| stop([\"stops\"]):::todo",
  "  m1 ==>|\"↩ 14:02\"| m0",
  "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37",
  "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px",
  "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e",
  "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3",
]));

// mermaidLabel cleans as the regular expressions it replaced did, on every character of the Basic Multilingual Plane
// and on strings built from the characters that matter: lsc's Lean reads a string as its characters, so the proof says
// what JavaScript does only for such strings.
test("mermaidLabel cleans as the regular expressions did", () => {
  const before = (text: string) => text.replace(/["\r\n\\[\]{}()<>|#;]/g, " ").replace(/\s+/g, " ").trim();
  for (let code = 0; code < 0x10000; code++) {
    if (code >= 0xd800 && code <= 0xdfff) continue;
    const c = String.fromCharCode(code);
    for (const text of [c, `a${c}b`, ` ${c} `]) assert.equal(mermaidLabel(text), before(text), `U+${code.toString(16)}`);
  }
  const parts = [" ", "\t", "\n", "\r", "\u00a0", "\u2003", "\ufeff", "\"", "[", "}", "|", "#", ";", "a", "✓", "·", "×", "↩", "z9"];
  let seed = 7;
  for (let round = 0; round < 20000; round++) {
    let text = "";
    const length = round % 12;
    for (let at = 0; at < length; at++) {
      seed = (seed * 1103515245 + 12345) % 2147483648;
      text += parts[seed % parts.length]!;
    }
    assert.equal(mermaidLabel(text), before(text), JSON.stringify(text));
  }
});

// pdd_refute: decision_drawn_as_box
//@ skip
//@ ensures \result === "m2([\"● reviewers? · try 2 of 5\"]):::now"
export function refuteReviewersDiamond(): string {
  return spotReviewersDiamond();
}

// pdd_refute: redone_count_dropped
//@ skip
//@ ensures \result === "m1([\"✓ contracts\"]):::done"
export function refuteRedoneBox(): string {
  return spotRedoneBox();
}

// pdd_refute: stopped_drawn_as_now
//@ skip
//@ ensures \result === "m6{\"✗ security? · try 3 of 10\"}:::now"
export function refuteStoppedSecurity(): string {
  return spotStoppedSecurity();
}

// pdd_refute: step_ahead_drawn_solid
//@ skip
//@ ensures \result === "  m2{\"● reviewers? · try 2 of 5\"}:::now -->|yes| m3([\"○ plan\"]):::todo"
export function refuteDottedAhead(): string {
  return spotDottedAhead();
}

// pdd_refute: security_answers_yes
//@ skip
//@ ensures \result === "  m6{\"✓ security? · 2 tries\"}:::done -->|yes| m7([\"● ship\"]):::now"
export function refuteSolidProven(): string {
  return spotSolidProven();
}

// pdd_refute: move_back_reversed
//@ skip
//@ ensures \result === "  m1 ==>|\"↩ 14:02\"| m2"
export function refuteMoveBack(): string {
  return spotMoveBack();
}

// pdd_refute: label_keeps_quotes
//@ skip
//@ ensures \result === "a \"b\" [c]"
export function refuteLabelCleaned(): string {
  return spotLabelCleaned();
}

// pdd_refute: move_back_before_the_way_out
//@ skip
//@ ensures \result[2] === "  m1 ==>|\"↩ 14:02\"| m0"
export function refuteTwoStations(): string[] {
  return spotTwoStations();
}
