import assert from "node:assert/strict";
import { test } from "node:test";

import { flowRows } from "../src/progress/flow.ts";
import { clockOf, milestoneShortNames, progressGroups, statusMark, type ProgressGroup, type ProgressItem, type RenderStyle, type Span } from "../src/progress/render.ts";
import type { HistoryEntry, ProgressRecord } from "../src/progress/progress-record.ts";

const entry = (step: string, at: string, tried?: number) => ({ step, at, ...tried === undefined ? {} : { try: tried } }) as HistoryEntry;
const record = (step: string, history: HistoryEntry[], extra: object = {}): ProgressRecord => ({
  version: 1, setup: [], active: { kind: "plan", slug: "refunds" },
  plans: [{ slug: "refunds", step, tries: { review: 1, attack: 1 }, backends: ["verus"], history, ...extra }],
} as ProgressRecord);

// State A, at 31%: the reviewers sent the contracts back at 14:02 and are on try 2 of 5.
const reviewed = [
  entry("plan.intent", "2026-12-15T13:10:00Z"), entry("plan.backend", "2026-12-15T13:20:00Z"), entry("plan.spec", "2026-12-15T13:30:00Z"),
  entry("plan.check", "2026-12-15T13:40:00Z"), entry("plan.review", "2026-12-15T13:50:00Z", 1), entry("plan.spec", "2026-12-15T14:02:00Z"),
  entry("plan.check", "2026-12-15T14:10:00Z"), entry("plan.review", "2026-12-15T14:20:00Z", 2),
];
const stateA = record("plan.review", reviewed, { tries: { review: 2, attack: 0 } });

// State B, at 81%: security testing changed a contract at 16:40, the run went back through review and approval, and it
// is on security try 1 of 10.
const stateB = record("prove.attack", [
  ...reviewed,
  entry("plan.write", "2026-12-15T14:40:00Z"), entry("plan.intent-review", "2026-12-15T14:50:00Z"), entry("plan.ready", "2026-12-15T15:00:00Z"),
  entry("approved", "2026-12-15T15:05:00Z"), entry("prove.implement", "2026-12-15T15:30:00Z"), entry("prove.attack", "2026-12-15T16:00:00Z", 1),
  entry("prove.repair", "2026-12-15T16:10:00Z"), entry("prove.attack", "2026-12-15T16:20:00Z", 2), entry("prove.repair", "2026-12-15T16:30:00Z"),
  entry("plan.spec", "2026-12-15T16:40:00Z"), entry("plan.check", "2026-12-15T16:45:00Z"), entry("plan.review", "2026-12-15T16:50:00Z", 1),
  entry("plan.write", "2026-12-15T17:00:00Z"), entry("plan.intent-review", "2026-12-15T17:05:00Z"), entry("plan.ready", "2026-12-15T17:10:00Z"),
  entry("approved", "2026-12-15T17:12:00Z"), entry("prove.implement", "2026-12-15T17:30:00Z"), entry("prove.attack", "2026-12-15T17:50:00Z", 1),
]);

// A run with four boxes jumped back to, a fold, jumps from security and ship, and security stopped as blocked.
function busyHistory(): HistoryEntry[] {
  const steps: HistoryEntry[] = [];
  const add = (...names: string[]) => {
    for (const name of names) {
      const [step, tried] = name.split("#");
      steps.push(entry(step!, new Date(Date.UTC(2026, 11, 15, 9, steps.length)).toISOString(), tried === undefined ? undefined : Number(tried)));
    }
  };
  add("plan.intent", "plan.backend");
  for (let tried = 1; tried <= 5; tried++) add("plan.spec", "plan.check", `plan.review#${tried}`);
  add("plan.write", "plan.intent-review", "plan.ready", "plan.write", "plan.intent-review", "plan.ready", "approved", "prove.implement", "prove.attack#1",
    "plan.intent", "plan.spec", "plan.check", "plan.review#1", "plan.write", "plan.ready", "approved", "prove.implement", "prove.attack#1", "prove.repair",
    "prove.attack#2", "prove.implement", "prove.attack#1", "proved", "ship.build", "plan.spec", "plan.check", "plan.review#1", "plan.write", "plan.ready",
    "approved", "prove.implement", "prove.attack#1", "prove.repair", "prove.attack#2", "blocked");
  return steps;
}
const busy = record("blocked", busyHistory(), { note: "the spec needs a decision", tries: { review: 1, attack: 2 } });

const groupsOf = (state: ProgressRecord) => progressGroups(state);
const text = (rows: Span[][]) => rows.map(row => row.map(span => span.text).join(""));
const draw = (state: ProgressRecord, selected: string, width: number, style: RenderStyle = {}) => flowRows({ groups: groupsOf(state), selected }, width, style);
const selectedA = "plan:refunds:2";
const selectedB = "plan:refunds:jump:17";
const selectedBusy = "plan:refunds:fold:2";

const expected: Record<string, string[]> = {
  A104: [
    "● Plan                     [ ✓ intent ]",
    "                                 │",
    "        ┌────────────────▶[ ✓ contracts ]  redone ×1",
    "        │                        │",
    "        │                < ● reviewers? >  ⟲ 2 of 5",
    "        └─ no: ↩ 14:02 ──────────┤",
    "                                 ┊ yes",
    "                            [ ○ plan ]",
    "                                 ┊",
    "                          < ○ approval? >",
    "                                 ┊ yes",
    "○ Prove                  [ ○ code+proof ]",
    "                                 ┊",
    "                          < ○ security? >◀┄┄┄┄┄┐",
    "                                 ├┄ repair ┄┄┄┄┘",
    "              blocked · stop ◀┄┄┄┼┄┄┄▶ failed · stop",
    "                                 ┊ proven",
    "○ Ship                      [ ○ ship ]",
  ],
  A84: [
    "● Plan                     [ ✓ intent ]",
    "                                 │",
    "        ┌────────────────▶[ ✓ contracts ]  redone ×1",
    "        │                        │",
    "        │                < ● reviewers? >  ⟲ 2 of 5",
    "        └─ no: ↩ 14:02 ──────────┤",
    "                                 ┊ yes",
    "                            [ ○ plan ]",
    "                                 ┊",
    "                          < ○ approval? >",
    "                                 ┊ yes",
    "○ Prove                  [ ○ code+proof ]",
    "                                 ┊",
    "                          < ○ security? >◀┄┄┄┄┄┐",
    "                                 ├┄ repair ┄┄┄┄┘",
    "              blocked · stop ◀┄┄┄┼┄┄┄▶ failed · stop",
    "                                 ┊ proven",
    "○ Ship                      [ ○ ship ]",
  ],
  A64: [
    "● Plan                 [ ✓ intent ]",
    "                             │",
    "        ┌────────────▶[ ✓ contracts ]  redone ×1",
    "        │                    │",
    "        │            < ● reviewers? >  ⟲ 2 of 5",
    "        └─ no: ↩ 14:02 ──────┤",
    "                             ┊ yes",
    "                        [ ○ plan ]",
    "                             ┊",
    "                      < ○ approval? >",
    "                             ┊ yes",
    "○ Prove              [ ○ code+proof ]",
    "                             ┊",
    "                      < ○ security? >◀┄┄┄┄┄┐",
    "                             ├┄ repair ┄┄┄┄┘",
    "                             ├┄▶ blocked · stop",
    "                             ├┄▶ failed · stop",
    "                             ┊ proven",
    "○ Ship                  [ ○ ship ]",
  ],
  A44: [
    "● Plan",
    "[ ✓ intent ]",
    "│",
    "[ ✓ contracts ]",
    "redone ×1",
    "│",
    "< ● reviewers? >",
    "⟲ 2 of 5",
    "├─ no ─▶ ↩ 14:02 to contracts",
    "┊ yes",
    "[ ○ plan ]",
    "┊",
    "< ○ approval? >",
    "┊ yes",
    "○ Prove",
    "[ ○ code+proof ]",
    "┊",
    "< ○ security? >",
    "├┄ repair ┄▶ try again",
    "├┄ blocked ┄▶ stop",
    "├┄ failed ┄▶ stop",
    "┊ proven",
    "○ Ship",
    "[ ○ ship ]",
  ],
  B104: [
    "✓ Plan                     [ ✓ intent ]",
    "                                 │",
    "        ┌────────────────▶[ ✓ contracts ]  redone ×2",
    "        │                        │",
    "        │                < ✓ reviewers? >",
    "        ├─ no: ↩ 14:02 ──────────┤",
    "        │                        │ yes",
    "        │                   [ ✓ plan ]",
    "        │                        │",
    "        │                 < ✓ approval? >",
    "        │                        │ yes",
    "● Prove │                [ ✓ code+proof ]",
    "        │                        │",
    "        │                 < ● security? >◀┄┄┄┄┄┐ try 1 of 10",
    "        └─ edit: ↩ 16:40 ────────┤             ┊",
    "                                 ├┄ repair ┄┄┄┄┘",
    "              blocked · stop ◀┄┄┄┼┄┄┄▶ failed · stop",
    "                                 ┊ proven",
    "○ Ship                      [ ○ ship ]",
  ],
  B84: [
    "✓ Plan                     [ ✓ intent ]",
    "                                 │",
    "        ┌────────────────▶[ ✓ contracts ]  redone ×2",
    "        │                        │",
    "        │                < ✓ reviewers? >",
    "        ├─ no: ↩ 14:02 ──────────┤",
    "        │                        │ yes",
    "        │                   [ ✓ plan ]",
    "        │                        │",
    "        │                 < ✓ approval? >",
    "        │                        │ yes",
    "● Prove │                [ ✓ code+proof ]",
    "        │                        │",
    "        │                 < ● security? >◀┄┄┄┄┄┐ try 1 of 10",
    "        └─ edit: ↩ 16:40 ────────┤             ┊",
    "                                 ├┄ repair ┄┄┄┄┘",
    "              blocked · stop ◀┄┄┄┼┄┄┄▶ failed · stop",
    "                                 ┊ proven",
    "○ Ship                      [ ○ ship ]",
  ],
  B64: [
    "✓ Plan                 [ ✓ intent ]",
    "                             │",
    "        ┌────────────▶[ ✓ contracts ]  redone ×2",
    "        │                    │",
    "        │            < ✓ reviewers? >",
    "        ├─ no: ↩ 14:02 ──────┤",
    "        │                    │ yes",
    "        │               [ ✓ plan ]",
    "        │                    │",
    "        │             < ✓ approval? >",
    "        │                    │ yes",
    "● Prove │            [ ✓ code+proof ]",
    "        │                    │",
    "        │             < ● security? >◀┄┄┄┄┄┐ try 1 of 10",
    "        └─ edit: ↩ 16:40 ────┤             ┊",
    "                             ├┄ repair ┄┄┄┄┘",
    "                             ├┄▶ blocked · stop",
    "                             ├┄▶ failed · stop",
    "                             ┊ proven",
    "○ Ship                  [ ○ ship ]",
  ],
  B44: [
    "✓ Plan",
    "[ ✓ intent ]",
    "│",
    "[ ✓ contracts ]",
    "redone ×2",
    "│",
    "< ✓ reviewers? >",
    "├─ no ─▶ ↩ 14:02 to contracts",
    "│ yes",
    "[ ✓ plan ]",
    "│",
    "< ✓ approval? >",
    "│ yes",
    "● Prove",
    "[ ✓ code+proof ]",
    "│",
    "< ● security? >",
    "try 1 of 10",
    "├─ edit ─▶ ↩ 16:40 to contracts",
    "├┄ repair ┄▶ try again",
    "├┄ blocked ┄▶ stop",
    "├┄ failed ┄▶ stop",
    "┊ proven",
    "○ Ship",
    "[ ○ ship ]",
  ],
  B84ascii: [
    "[x] Plan                    [ [x] intent ]",
    "                                   |",
    "          +===============>[ [x] contracts ]  redone x2",
    "          |                        |",
    "          |               < [x] reviewers? >",
    "          += no: <- 14:02 =========+",
    "          |                        | yes",
    "          |                  [ [x] plan ]",
    "          |                        |",
    "          |                < [x] approval? >",
    "          |                        | yes",
    "[>] Prove |               [ [x] code+proof ]",
    "          |                        |",
    "          |                < [>] security? ><....+ try 1 of 10",
    "          += edit: <- 16:40 =======+             :",
    "                                   +. repair ....+",
    "                blocked - stop <...+...> failed - stop",
    "                                   : proven",
    "[ ] Ship                     [ [ ] ship ]",
  ],

  busy84: [
    "✓ Plan  ┌─────────────────▶[ ✓ intent ]  redone ×1",
    "        │                        │",
    "        │ ┌──────────────▶[ ✓ contracts ]  redone ×5",
    "        │ │                      │",
    "        │ │              < ✓ reviewers? >",
    "        │ │      +1 earlier      │",
    "        │ ├───── no: ↩ 09:08 ────┤",
    "        │ ├───── no: ↩ 09:11 ────┤",
    "        │ ├───── no: ↩ 09:14 ────┤",
    "        │ │                      │ yes",
    "        │ │ ┌──────────────▶[ ✓ plan ]  redone ×1",
    "        │ │ │                    │",
    "        │ │ │             < ✓ approval? >",
    "        │ │ └─── no: ↩ 09:20 ────┤",
    "        │ │                      │ yes",
    "✗ Prove │ │   ┌─────────▶[ ✓ code+proof ]  redone ×1",
    "        │ │   │                  │",
    "        │ │   │           < ✗ security? >◀─────┐",
    "        └─┼───┼─ edit: ↩ 09:26 ──┤             │",
    "          │   └─ edit: ↩ 09:37 ──┤             │",
    "          │                      ├─ 1 repair ──┘",
    "          │                      ├─▶ blocked · stop",
    "          │                      ├┄▶ failed · stop",
    "          │                      ┊ proven",
    "○ Ship    │                 [ ○ ship ]",
    "          └───── edit: ↩ 09:41 ──┘",
  ],
  busy44: [
    "✓ Plan",
    "[ ✓ intent ]",
    "redone ×1",
    "│",
    "[ ✓ contracts ]",
    "redone ×5",
    "│",
    "< ✓ reviewers? >",
    "├─ +1 earlier",
    "├─ no ─▶ ↩ 09:08 to contracts",
    "├─ no ─▶ ↩ 09:11 to contracts",
    "├─ no ─▶ ↩ 09:14 to contracts",
    "│ yes",
    "[ ✓ plan ]",
    "redone ×1",
    "│",
    "< ✓ approval? >",
    "├─ no ─▶ ↩ 09:20 to plan",
    "│ yes",
    "✗ Prove",
    "[ ✓ code+proof ]",
    "redone ×1",
    "│",
    "< ✗ security? >",
    "├─ edit ─▶ ↩ 09:26 to intent",
    "├─ edit ─▶ ↩ 09:37 to code+proof",
    "├─ 1 repair ─▶ try again",
    "├─ blocked ─▶ stop",
    "├┄ failed ┄▶ stop",
    "┊ proven",
    "○ Ship",
    "[ ○ ship ]",
    "└─ edit ─▶ ↩ 09:41 to contracts",
  ],
};

for (const [name, state, selected] of [["A", stateA, selectedA], ["B", stateB, selectedB]] as const) {
  for (const width of [104, 84, 64, 44]) {
    test(`state ${name} at ${width} columns draws the flow chart the design shows`, () => {
      assert.deepEqual(text(draw(state, selected, width)), expected[`${name}${width}`]);
    });
  }
}

test("in ASCII, the flow chart swaps only the symbols", () => {
  assert.deepEqual(text(draw(stateB, selectedB, 84, { ascii: true })), expected.B84ascii);
});

test("return lines into four boxes cross where they must, and a run blocked in security takes its blocked exit", () => {
  assert.deepEqual(text(draw(busy, selectedBusy, 84)), expected.busy84);
  assert.deepEqual(text(draw(busy, selectedBusy, 44)), expected.busy44);
});

const states = [["A", stateA, selectedA], ["B", stateB, selectedB], ["busy", busy, selectedBusy]] as const;

test("no row is wider than the width, at every width from 1 to 120, in Unicode and ASCII", () => {
  for (const [name, state, selected] of states) {
    for (const ascii of [false, true]) {
      for (let width = 1; width <= 120; width++) {
        for (const row of text(draw(state, selected, width, { ascii }))) {
          assert.ok([...row].length <= width, `${name} ${ascii ? "ASCII" : "Unicode"} ${width}: ${row}`);
          if (ascii) assert.match(row, /^[\x20-\x7e]*$/, `${name} ASCII ${width}: ${row}`);
        }
      }
    }
  }
});

/** The text that names an item in the chart: a box's mark and name, a jump's time, or a fold's count. */
function anchor(item: ProgressItem, style: RenderStyle): string {
  if (item.jump !== undefined) return `${style.ascii ? "<-" : "↩"} ${clockOf(item.jump.at)}`;
  if (item.folded !== undefined) return `+${item.folded} earlier`;
  const question = item.milestone === 2 || item.milestone === 4 || item.milestone === 6;
  return `${statusMark(item.status, style)} ${milestoneShortNames[item.milestone!]}${question ? "?" : ""}`;
}

const keyed = (groups: readonly ProgressGroup[]) => groups.flatMap(group => group.items).filter(item => item.key !== undefined);

test("each item that has a key is drawn exactly once, in the order progressGroups lists them", () => {
  for (const [name, state, selected] of states) {
    for (const style of [{}, { ascii: true }]) {
      for (let width = 40; width <= 120; width++) {
        const rows = text(draw(state, selected, width, style));
        const places = keyed(groupsOf(state)).map(item => {
          const found = rows.flatMap((row, y) => [...row.matchAll(new RegExp(anchor(item, style).replace(/[.*+?^${}()|[\]\\]/g, "\\$&"), "g"))].map(match => [y, match.index] as const));
          assert.equal(found.length, 1, `${name} ${width}: ${anchor(item, style)} drawn ${found.length} times`);
          return found[0]!;
        });
        for (let k = 1; k < places.length; k++) {
          const [before, after] = [places[k - 1]!, places[k]!];
          assert.ok(before[0] < after[0] || (before[0] === after[0] && before[1] < after[1]), `${name} ${width}: item ${k} out of order`);
        }
      }
    }
  }
});

test("the selected item's label, and only it, has the tone selected", () => {
  const cases = [[stateA, selectedA, "reviewers?"], [stateB, selectedB, "↩ 16:40"], [busy, selectedBusy, "+1 earlier"]] as const;
  for (const [state, selected, label] of cases) {
    for (const width of [104, 64, 44]) {
      const chosen = draw(state, selected, width).flat().filter(span => span.tone === "selected");
      assert.deepEqual(chosen, [{ text: label, tone: "selected" }], `${label} at ${width}`);
    }
  }
});

test("colour goes on marks, travelled lines and status words; labels are plain when done, strong now, muted to do", () => {
  const rows = draw(stateA, "", 84);
  assert.deepEqual(rows[0], [
    { text: "●", tone: "now" }, { text: " " }, { text: "Plan", tone: "strong" }, { text: " ".repeat(21) },
    { text: "[ ", tone: "muted" }, { text: "✓", tone: "done" }, { text: " intent" }, { text: " ]", tone: "muted" },
  ]);
  assert.deepEqual(rows[4], [
    { text: " ".repeat(8) }, { text: "│", tone: "done" }, { text: " ".repeat(16) }, { text: "< ●", tone: "now" }, { text: " " },
    { text: "reviewers?", tone: "strong" }, { text: " >", tone: "now" }, { text: "  " }, { text: "⟲ 2 of 5", tone: "now" },
  ]);
  assert.deepEqual(rows[5], [{ text: " ".repeat(8) }, { text: "└─ no: ↩ 14:02 ──────────┤", tone: "done" }]);
  assert.deepEqual(rows[6], [{ text: " ".repeat(33) }, { text: "┊ yes", tone: "muted" }]);
  assert.deepEqual(rows[7], [{ text: " ".repeat(28) }, { text: "[ ", tone: "muted" }, { text: "○", tone: "to-do" }, { text: " " }, { text: "plan ]", tone: "muted" }]);
});

test("a plan with no milestones draws nothing", () => {
  assert.deepEqual(flowRows({ groups: [] }, 80, {}), []);
});
