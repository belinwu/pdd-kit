/**
 * The plan as a Mermaid flow chart, on plain values, proven with LemmaScript: each milestone a node, the three that decide
 * something a diamond, each step to the next an arrow (solid once the next is under way, dotted while it is ahead), each
 * move back a thick arrow labelled with its time, and every label cleaned so it can't end its node. graph.ts's
 * mermaidGraph reads the record, takes the stations and moves back from progressGroups, and joins these lines.
 *
 * The contracts name the pure helpers below, which lsc carries only within this file, so the proof tests live here too.
 */
import { milestoneShortName, statusMarkOf } from "./marks.ts";

/**
 * A milestone as the chart draws it: which it is, where it stands (render.ts's StepStatus, spelled out as marks.ts's
 * statusMarkOf says why), its tries in words ("" for none), and how often it was redone.
 */
export interface Station { milestone: number; status: "done" | "now" | "to-do" | "stopped"; tries: string; redone: number }

/** A move back the plan recorded: the milestone it left, the one it went back to, and its time as the chart prints it. */
export interface MoveBack { from: number; to: number; clock: string }

/** Whether `c` is white space as JavaScript's `\s` and `trim` read it. */
//@ pure
export function isLabelSpace(c: string): boolean {
  return c === " " || c === "\t" || c === "\n" || c === "\u000b" || c === "\u000c" || c === "\r" || c === "\u00a0" || c === "\u1680"
    || (c >= "\u2000" && c <= "\u200a") || c === "\u2028" || c === "\u2029" || c === "\u202f" || c === "\u205f" || c === "\u3000" || c === "\ufeff";
}

/** Whether `c` could end a quoted Mermaid label or its node: a quote, a line break, a backslash, a bracket, `<`, `>`, `|`, `#` or `;`. */
//@ pure
export function isLabelSyntax(c: string): boolean {
  return c === "\"" || c === "\r" || c === "\n" || c === "\\" || c === "[" || c === "]" || c === "{" || c === "}" || c === "(" || c === ")"
    || c === "<" || c === ">" || c === "|" || c === "#" || c === ";";
}

/**
 * The cleaned label of `text` from its character `i` on: each character that could end the node counts as a space, each
 * run of spaces becomes one, and none starts or ends it. `started` says a character was kept before `i`, and `pending`
 * that a space came after it.
 */
//@ pure
export function labelFrom(text: string, i: number, started: boolean, pending: boolean): string {
  //@ type i nat
  //@ decreases text.length - i
  if (i >= text.length) return "";
  const c = text.slice(i, i + 1);
  if (isLabelSpace(c) || isLabelSyntax(c)) return labelFrom(text, i + 1, started, started);
  return (pending ? " " : "") + c + labelFrom(text, i + 1, true, false);
}

/** `text` as Mermaid shows it inside a quoted label: no quote, no line break, and no character that could close the node. */
//@ pure
export function mermaidLabel(text: string): string {
  // Labels are quoted, so a slug can't break the flowchart
  //@ ensures forall(k: nat, k < \result.length ==> !isLabelSyntax(\result.slice(k, k + 1)))
  return labelFrom(text, 0, false, false);
}

/** Whether milestone `milestone` decides something: the reviewers', the person's approval and security testing. */
//@ pure
export function isDecision(milestone: number): boolean {
  return milestone === 2 || milestone === 4 || milestone === 6;
}

/** The Mermaid class a status draws with: its own name, and todo for to do. */
//@ pure
export function mermaidClass(status: "done" | "now" | "to-do" | "stopped"): string {
  return status === "done" ? "done" : status === "now" ? "now" : status === "stopped" ? "stopped" : "todo";
}

/** What a station's label says before it is cleaned: its mark, its short name, a question mark on a decision, its tries and its redos. */
//@ pure
export function stationText(station: Station): string {
  return statusMarkOf(station.status, false) + " " + milestoneShortName(station.milestone) + (isDecision(station.milestone) ? "?" : "")
    + (station.tries === "" ? "" : " · " + station.tries) + (station.redone > 0 ? " · redone ×" + station.redone : "");
}

/** A station as a Mermaid node: a diamond for a decision and a rounded box for every other milestone, with its label and class. */
//@ pure
export function stationNode(station: Station): string {
  // Note: the call is the function itself, which mermaidChart's proof relies on.
  //@ ensures \result === stationNode(station)
  return isDecision(station.milestone)
    ? "m" + station.milestone + "{\"" + mermaidLabel(stationText(station)) + "\"}:::" + mermaidClass(station.status)
    : "m" + station.milestone + "([\"" + mermaidLabel(stationText(station)) + "\"]):::" + mermaidClass(station.status);
}

/** The answer a decision's arrow to the next station carries: proven after security testing, yes after the other two. */
//@ pure
export function answerOf(milestone: number): string {
  return isDecision(milestone) ? (milestone === 6 ? "|proven|" : "|yes|") : "";
}

/** The arrow from a station to the next: solid once the next is under way, dotted while it is still to do. */
//@ pure
export function stepLine(station: Station, next: Station): string {
  // Note: the call is the function itself, which mermaidChart's proof relies on.
  //@ ensures \result === stepLine(station, next)
  return "  " + stationNode(station) + " " + (next.status === "to-do" ? "-.->" : "-->") + answerOf(station.milestone) + " " + stationNode(next);
}

/** A move back as a thick arrow from the milestone it left to the one it went back to, labelled with its time. */
//@ pure
export function moveLine(move: MoveBack): string {
  // Note: the call is the function itself, which mermaidChart's proof relies on.
  //@ ensures \result === moveLine(move)
  return "  m" + move.from + " ==>|\"↩ " + move.clock + "\"| m" + move.to;
}

/** How many lines the stations take: one per arrow between them, or one for a station alone. */
//@ pure
export function stepCount(stations: number): number {
  //@ type stations nat
  //@ type \result nat
  return stations >= 2 ? stations - 1 : stations;
}

/**
 * Line `i` of `lines`, and "" past its end. The contract below reads the moves back's lines with it: lsc's faithful
 * subset shows an element read in range only at an index of one term and a number, and theirs has two.
 */
//@ pure
export function lineAt(lines: string[], i: number): string {
  //@ type i nat
  return i < lines.length ? lines[i]! : "";
}

/**
 * The plan as the lines of a Mermaid flow chart: its heading, each station's arrow to the next, the way out of security
 * testing when it stops, each move back in order, and the four classes the nodes use.
 */
export function mermaidChart(stations: Station[], moves: MoveBack[]): string[] {
  //@ type at nat
  //@ type j nat
  // Note: the chart is a top-down flow chart.
  //@ ensures \result.length === 6 + stepCount(stations.length) + moves.length
  //@ ensures \result[0] === "flowchart TD"
  // Each milestone is one node, drawn the same wherever the chart names it, and each step leads to the next
  //@ ensures forall(k: nat, k + 1 < stations.length ==> 1 + k < \result.length && \result[1 + k] === stepLine(stations[k], stations[k + 1]))
  //@ ensures stations.length === 1 ==> 1 < \result.length && \result[1] === "  " + stationNode(stations[0])
  // Security testing can stop the plan when it is blocked or fails
  //@ ensures \result[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| stop([\"stops\"]):::todo"
  // Each move back is an arrow from the milestone it left to the one it went back to, labelled with its time
  //@ ensures forall(k: nat, k < moves.length ==> lineAt(\result, 2 + stepCount(stations.length) + k) === moveLine(moves[k]))
  // Note: the four classes the nodes use.
  //@ ensures \result[2 + stepCount(stations.length) + moves.length] === "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37"
  //@ ensures \result[3 + stepCount(stations.length) + moves.length] === "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px"
  //@ ensures \result[4 + stepCount(stations.length) + moves.length] === "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e"
  //@ ensures \result[5 + stepCount(stations.length) + moves.length] === "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3"
  const lines: string[] = [];
  lines.push("flowchart TD");
  let at = 0;
  while (at + 1 < stations.length) {
    //@ invariant at + 1 <= stations.length || at === 0
    //@ invariant lines.length === 1 + at
    //@ invariant lines[0] === "flowchart TD"
    //@ invariant forall(k: nat, k < at ==> k + 1 < stations.length && 1 + k < lines.length && lines[1 + k] === stepLine(stations[k], stations[k + 1]))
    //@ decreases stations.length - at
    lines.push(stepLine(stations[at]!, stations[at + 1]!));
    at = at + 1;
  }
  if (stations.length === 1) lines.push("  " + stationNode(stations[0]!));
  lines.push("  m6 -.->|blocked or failed| stop([\"stops\"]):::todo");
  let j = 0;
  while (j < moves.length) {
    //@ invariant j <= moves.length
    //@ invariant lines.length === 2 + stepCount(stations.length) + j
    //@ invariant lines[0] === "flowchart TD"
    //@ invariant forall(k: nat, k + 1 < stations.length ==> 1 + k < lines.length && lines[1 + k] === stepLine(stations[k], stations[k + 1]))
    //@ invariant stations.length === 1 ==> 1 < lines.length && lines[1] === "  " + stationNode(stations[0])
    //@ invariant lines[1 + stepCount(stations.length)] === "  m6 -.->|blocked or failed| stop([\"stops\"]):::todo"
    //@ invariant forall(k: nat, k < j ==> k < moves.length && lineAt(lines, 2 + stepCount(stations.length) + k) === moveLine(moves[k]))
    //@ decreases moves.length - j
    lines.push(moveLine(moves[j]!));
    j = j + 1;
  }
  lines.push("  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37");
  lines.push("  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px");
  lines.push("  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e");
  lines.push("  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3");
  return lines;
}

// The proof tests of the chart live here: their contracts name the helpers above, which lsc carries only within this file.
// pdd_spot: The reviewers, on their second try, are a diamond marked now, with the question mark and the try.
//@ ensures \result === "m2{\"● reviewers? · try 2 of 5\"}:::now"
export function spotReviewersDiamond(): string {
  return stationNode({ milestone: 2, status: "now", tries: "try 2 of 5", redone: 0 });
}

// pdd_spot: A redone milestone that decides nothing is a rounded box that says how often it was redone.
//@ ensures \result === "m1([\"✓ contracts · redone ×2\"]):::done"
export function spotRedoneBox(): string {
  return stationNode({ milestone: 1, status: "done", tries: "", redone: 2 });
}

// pdd_spot: Stopped security testing is a diamond in the stopped class, with its tries.
//@ ensures \result === "m6{\"✗ security? · try 3 of 10\"}:::stopped"
export function spotStoppedSecurity(): string {
  return stationNode({ milestone: 6, status: "stopped", tries: "try 3 of 10", redone: 0 });
}

// pdd_spot: The step from the reviewers to a plan still to do is dotted and answers yes.
//@ ensures \result === "  m2{\"● reviewers? · try 2 of 5\"}:::now -.->|yes| m3([\"○ plan\"]):::todo"
export function spotDottedAhead(): string {
  return stepLine({ milestone: 2, status: "now", tries: "try 2 of 5", redone: 0 }, { milestone: 3, status: "to-do", tries: "", redone: 0 });
}

// pdd_spot: Once shipping is under way, the step from security testing is solid and answers proven.
//@ ensures \result === "  m6{\"✓ security? · 2 tries\"}:::done -->|proven| m7([\"● ship\"]):::now"
export function spotSolidProven(): string {
  return stepLine({ milestone: 6, status: "done", tries: "2 tries", redone: 0 }, { milestone: 7, status: "now", tries: "", redone: 0 });
}

// pdd_spot: A move back from the reviewers to the contracts is a thick arrow from m2 to m1 with its time.
//@ ensures \result === "  m2 ==>|\"↩ 14:02\"| m1"
export function spotMoveBack(): string {
  return moveLine({ from: 2, to: 1, clock: "14:02" });
}

// pdd_spot: A label loses its quotes, brackets and line breaks, and its spaces close up.
//@ ensures \result === "a b c"
export function spotLabelCleaned(): string {
  return mermaidLabel("  a \"b\"\n[c] ");
}

// pdd_spot: Two stations and a move back make a chart of eight lines: the step, the way out, the move back, then the classes.
//@ ensures \result.length === 8 && \result[1] === "  m0([\"✓ intent\"]):::done --> m1([\"● contracts · redone ×1\"]):::now" && \result[2] === "  m6 -.->|blocked or failed| stop([\"stops\"]):::todo" && \result[3] === "  m1 ==>|\"↩ 14:02\"| m0"
export function spotTwoStations(): string[] {
  return mermaidChart([{ milestone: 0, status: "done", tries: "", redone: 0 }, { milestone: 1, status: "now", tries: "", redone: 1 }], [{ from: 1, to: 0, clock: "14:02" }]);
}
