/**
 * The compact line (§5.7 of the /pdd-graph design), on plain values, proven with LemmaScript: the eight milestones as
 * marks on one line, the hooks above the stations moves went back to, the label of the station the run is at, and the
 * stage names below. compact-rules.ts decides every column and row, and this file places the pieces of text there.
 * compact-drawing.ts reads progressGroups' items into these values and turns the pieces into rows of spans.
 *
 * A piece has a row, a column, a text and a tone. A piece with no text draws nothing: each slot of the line, the
 * label, the stage row and each station's hook has its piece, drawn or not, so every slot keeps its index.
 */
import { compactColumn, hookGlyph, hookRowCount, hookRows, isRunAt, labelFor, lineGlyph, lineMarkOf, pitchFor, runStation, stageOf, stagesShown } from "./compact-rules.ts";
import { milestoneShortName } from "./marks.ts";

/** A piece of text the compact line places: its row from the top, its column, its text and how it is painted. */
export interface CompactPiece { row: number; col: number; text: string; tone: string }

/**
 * The compact line's pieces. The hooks take the top `hookRows` rows, and the line, the label and the stage names the
 * three rows below them. `line` holds a lead slot, then each station's mark followed by the three slots of the gap to
 * the next station, then a trail slot: 31 pieces. `label` holds the name and the words, `stages` Plan, Prove and Ship,
 * and `hooks` three slots for each station: its left bracket, its hook and its right bracket.
 */
export interface CompactDrawing { rows: number; hookRows: number; line: CompactPiece[]; label: CompactPiece[]; stages: CompactPiece[]; hooks: CompactPiece[] }

/** Piece `i` of `pieces`, and an empty piece past its end. The contracts read the slots with it. */
//@ pure
export function pieceAt(pieces: CompactPiece[], i: number): CompactPiece {
  //@ type i nat
  return i < pieces.length ? pieces[i]! : { row: 0, col: 0, text: "", tone: "plain" };
}

/** Ten columns of the line between two stations, solid once the next is reached and dotted before: the middle of a gap is its first columns. */
//@ pure
export function lineRun(reached: boolean, ascii: boolean): string {
  // Note: ━ and ┄ in Unicode, = and - in ASCII, ten times over; a gap's middle is at most 12 − 3 columns.
  //@ ensures \result === (reached ? (ascii ? "==========" : "━━━━━━━━━━") : (ascii ? "----------" : "┄┄┄┄┄┄┄┄┄┄"))
  return reached ? (ascii ? "==========" : "━━━━━━━━━━") : (ascii ? "----------" : "┄┄┄┄┄┄┄┄┄┄");
}

/** The column of a gap's slot after station `k`'s mark: 1 its first column, 2 its middle, 3 its last. */
//@ pure
export function gapColumn(k: number, slot: number, pitch: number): number {
  // Note: at the narrowest gap of 2, the gap has one column, so the middle and the last slot are empty and stand at the next mark.
  //@ ensures \result === (slot === 1 ? 2 + pitch * k + 1 : slot === 2 ? 2 + pitch * k + 2 : pitch >= 3 ? 2 + pitch * k + pitch - 1 : 2 + pitch * k + 2)
  if (slot === 1) return compactColumn(k, pitch) + 1;
  if (slot === 2) return compactColumn(k, pitch) + 2;
  return pitch >= 3 ? compactColumn(k, pitch) + pitch - 1 : compactColumn(k, pitch) + 2;
}

/** Status `k` of `statuses`, and to do past its end. */
//@ pure
export function statusAt(statuses: ("done" | "now" | "to-do" | "stopped")[], k: number): "done" | "now" | "to-do" | "stopped" {
  return k >= 0 && k < statuses.length ? statuses[k]! : "to-do";
}

/** The status of station `k` of eight, read at a literal index, and to do past the eighth. */
//@ pure
export function pickStatus(statuses: ("done" | "now" | "to-do" | "stopped")[], k: number): "done" | "now" | "to-do" | "stopped" {
  if (statuses.length !== 8) return "to-do";
  return k === 0 ? statuses[0]! : k === 1 ? statuses[1]! : k === 2 ? statuses[2]! : k === 3 ? statuses[3]! : k === 4 ? statuses[4]! : k === 5 ? statuses[5]! : k === 6 ? statuses[6]! : k === 7 ? statuses[7]! : "to-do";
}

/** The checklist's words for station `k` of eight, read at a literal index, and none past the eighth. */
//@ pure
export function pickWords(words: string[][], k: number): string[] {
  if (words.length !== 8) return [];
  return k === 0 ? words[0]! : k === 1 ? words[1]! : k === 2 ? words[2]! : k === 3 ? words[3]! : k === 4 ? words[4]! : k === 5 ? words[5]! : k === 6 ? words[6]! : k === 7 ? words[7]! : [];
}

/** Station `k`'s mark on the line, in its status's tone, or reverse video when it is selected. */
//@ pure
export function markPiece(statuses: ("done" | "now" | "to-do" | "stopped")[], k: number, row: number, pitch: number, selected: number, ascii: boolean): CompactPiece {
  //@ type k nat
  return { row: row, col: compactColumn(k, pitch), text: lineMarkOf(statusAt(statuses, k), ascii), tone: selected === k ? "selected" : statusAt(statuses, k) };
}

/**
 * Slot `slot` (1 to 3) of the gap after station `k`'s mark: the line, solid once station k + 1 is reached and dotted
 * before. Without colour, the first column holds station k's right bracket when it is selected, and the last column
 * station k + 1's left bracket, or the one column of a gap of 2.
 */
//@ pure
export function gapPiece(statuses: ("done" | "now" | "to-do" | "stopped")[], k: number, slot: number, row: number, pitch: number, selected: number, ascii: boolean, colour: boolean): CompactPiece {
  //@ type k nat
  const reached = statusAt(statuses, k + 1) !== "to-do";
  const glyph = lineGlyph(reached, ascii);
  const tone = reached ? "done" : "muted";
  const col = gapColumn(k, slot, pitch);
  if (slot === 1) {
    if (!colour && selected === k) return { row: row, col: col, text: "]", tone: "plain" };
    if (!colour && pitch < 3 && selected === k + 1) return { row: row, col: col, text: "[", tone: "plain" };
    return { row: row, col: col, text: glyph, tone: tone };
  }
  if (slot === 2) return { row: row, col: col, text: pitch >= 3 ? lineRun(reached, ascii).slice(0, pitch - 3) : "", tone: tone };
  if (pitch < 3) return { row: row, col: col, text: "", tone: tone };
  if (!colour && selected === k + 1) return { row: row, col: col, text: "[", tone: "plain" };
  return { row: row, col: col, text: glyph, tone: tone };
}

/** Redone count `k` of `counts`, and 0 past its end. */
//@ pure
export function countAt(counts: number[], k: number): number {
  //@ type k nat
  return k < counts.length ? counts[k]! : 0;
}

/** Text `k` of `texts`, and "" past its end. */
//@ pure
export function stringAt(texts: string[], k: number): string {
  //@ type k nat
  return k < texts.length ? texts[k]! : "";
}

/** Flag `k` of `flags`, and false past its end. */
//@ pure
export function flagAt(flags: boolean[], k: number): boolean {
  //@ type k nat
  return k < flags.length ? flags[k]! : false;
}

/** Hook row `k` of `rows`, and -1 past its end. */
//@ pure
export function hookRowAt(rows: number[], k: number): number {
  //@ type k nat
  return k < rows.length ? rows[k]! : -1;
}

/** Station `k`'s hook text: ↩× and its count, or nothing when it has no hook. */
//@ pure
export function hookText(rows: number[], countTexts: string[], k: number, ascii: boolean): string {
  //@ type k nat
  return hookRowAt(rows, k) >= 0 ? hookGlyph(ascii) + stringAt(countTexts, k) : "";
}

/**
 * Slot `slot` (0 to 2) of station `k`'s hook, on its row counted down from the top: the left bracket, the hook, and the
 * right bracket. A station with no hook draws nothing, so its empty slots stand on the line's row. The brackets show only without colour, around a selected hook. A hook is green, or reverse video when
 * selected.
 */
//@ pure
export function hookPiece(rows: number[], countTexts: string[], chosen: boolean[], k: number, slot: number, height: number, pitch: number, ascii: boolean, colour: boolean): CompactPiece {
  //@ type k nat
  const x = compactColumn(k, pitch);
  const row = height - 1 - hookRowAt(rows, k);
  const text = hookText(rows, countTexts, k, ascii);
  const framed = !colour && flagAt(chosen, k) && hookRowAt(rows, k) >= 0;
  if (slot === 0) return { row: row, col: x - 1, text: framed ? "[" : "", tone: "plain" };
  if (slot === 1) return { row: row, col: x, text: text, tone: flagAt(chosen, k) ? "selected" : "done" };
  return { row: row, col: x + text.length, text: framed ? "]" : "", tone: "plain" };
}

/** A stage name's piece under its first station, or an empty one when the stage row leaves it out. */
//@ pure
export function stagePiece(name: string, shown: boolean, col: number, row: number, strong: boolean): CompactPiece {
  return { row: row, col: col, text: shown ? name : "", tone: strong ? "strong" : "muted" };
}

/**
 * The compact line, `width` columns wide, for the eight milestones' `statuses`, how often each was redone (`redone`,
 * with each count's digits in `redoneTexts`), the checklist's words for each (`words`), the selected station
 * (`selected`, -1 for none) and the stations whose hook holds the selected move back or fold (`chosen`).
 */
export function compactDrawing(statuses: ("done" | "now" | "to-do" | "stopped")[], redone: number[], redoneTexts: string[], words: string[][], selected: number, chosen: boolean[], width: number, ascii: boolean, colour: boolean): CompactDrawing {
  //@ requires statuses.length === 8 && redone.length === 8 && redoneTexts.length === 8 && words.length === 8 && chosen.length === 8
  //@ requires width >= 20
  //@ requires forall(k: nat, k < 8 ==> statuses[k] === "done" || statuses[k] === "now" || statuses[k] === "to-do" || statuses[k] === "stopped")
  // Note: the hooks take the top rows, then the line, the label and the stage names, one row each; every slot keeps its index.
  //@ ensures \result.hookRows >= 0 && \result.rows === \result.hookRows + 3
  //@ ensures \result.line.length === 31 && \result.label.length === 2 && \result.stages.length === 3 && \result.hooks.length === 24
  // The line holds the eight stations once each, in milestone order, at column 2 + pitch × i
  //@ ensures forall(k: nat, k < 8 ==> pieceAt(\result.line, 1 + 4 * k).col === 2 + pitchFor(width) * k && pieceAt(\result.line, 1 + 4 * k).text === lineMarkOf(statusAt(statuses, k), ascii))
  // No row is wider than the width
  //@ ensures forall(i: nat, i < 31 ==> pieceAt(\result.line, i).col >= 0 && pieceAt(\result.line, i).col + pieceAt(\result.line, i).text.length <= width)
  //@ ensures forall(i: nat, i < 2 ==> pieceAt(\result.label, i).col >= 0 && pieceAt(\result.label, i).col + pieceAt(\result.label, i).text.length <= width)
  //@ ensures forall(i: nat, i < 3 ==> pieceAt(\result.stages, i).col >= 0 && pieceAt(\result.stages, i).col + pieceAt(\result.stages, i).text.length <= width)
  //@ ensures forall(i: nat, i < 24 ==> pieceAt(\result.hooks, i).col >= 0 && pieceAt(\result.hooks, i).col + pieceAt(\result.hooks, i).text.length <= width)
  // Nothing is drawn over another part
  //@ ensures forall(i: nat, i < 31 ==> pieceAt(\result.line, i).row === \result.hookRows)
  //@ ensures forall(i: nat, i < 30 ==> pieceAt(\result.line, i).col + pieceAt(\result.line, i).text.length <= pieceAt(\result.line, i + 1).col)
  //@ ensures forall(i: nat, i < 2 ==> pieceAt(\result.label, i).row === \result.hookRows + 1)
  //@ ensures pieceAt(\result.label, 1).col === pieceAt(\result.label, 0).col + pieceAt(\result.label, 0).text.length
  //@ ensures forall(i: nat, i < 3 ==> pieceAt(\result.stages, i).row === \result.hookRows + 2)
  //@ ensures forall(i: nat, forall(j: nat, i < j && j < 3 && pieceAt(\result.stages, i).text !== "" && pieceAt(\result.stages, j).text !== "" ==> pieceAt(\result.stages, i).col + pieceAt(\result.stages, i).text.length < pieceAt(\result.stages, j).col))
  //@ ensures forall(i: nat, i < 24 && pieceAt(\result.hooks, i).text !== "" ==> pieceAt(\result.hooks, i).row >= 0 && pieceAt(\result.hooks, i).row < \result.hookRows)
  //@ ensures forall(a: nat, forall(b: nat, a < b && b < 8 && pieceAt(\result.hooks, 3 * a + 1).text !== "" && pieceAt(\result.hooks, 3 * b + 1).text !== "" && pieceAt(\result.hooks, 3 * a + 1).row === pieceAt(\result.hooks, 3 * b + 1).row ==> pieceAt(\result.hooks, 3 * a + 2).col + 1 <= pieceAt(\result.hooks, 3 * b).col))
  //@ ensures forall(k: nat, k < 8 ==> pieceAt(\result.hooks, 3 * k).row === pieceAt(\result.hooks, 3 * k + 1).row && pieceAt(\result.hooks, 3 * k + 2).row === pieceAt(\result.hooks, 3 * k + 1).row && pieceAt(\result.hooks, 3 * k).col + pieceAt(\result.hooks, 3 * k).text.length <= pieceAt(\result.hooks, 3 * k + 1).col && pieceAt(\result.hooks, 3 * k + 1).col + pieceAt(\result.hooks, 3 * k + 1).text.length <= pieceAt(\result.hooks, 3 * k + 2).col)
  // A hook stands above station k exactly when a move went back to it and it fits, and it reads ↩× and the count
  //@ ensures forall(k: nat, k < 8 ==> (pieceAt(\result.hooks, 3 * k + 1).text !== "" <==> (countAt(redone, k) > 0 && 2 + pitchFor(width) * k + 3 + stringAt(redoneTexts, k).length < width)))
  //@ ensures forall(k: nat, k < 8 && pieceAt(\result.hooks, 3 * k + 1).text !== "" ==> pieceAt(\result.hooks, 3 * k + 1).text === hookGlyph(ascii) + stringAt(redoneTexts, k) && pieceAt(\result.hooks, 3 * k + 1).col === 2 + pitchFor(width) * k)
  // Exactly one station is labelled: the run's station, from its column, with its whole short name when that fits
  //@ ensures pieceAt(\result.label, 0).col === 2 + pitchFor(width) * runStation(statuses)
  //@ ensures milestoneShortName(runStation(statuses)).length <= width - (2 + pitchFor(width) * runStation(statuses)) ==> pieceAt(\result.label, 0).text === milestoneShortName(runStation(statuses))
  // The selection moves nothing: every slot's column and row are the same whatever is selected, and only its tone and brackets change
  //@ ensures pieceAt(\result.line, 0).col === 1 && pieceAt(\result.line, 30).col === 2 + pitchFor(width) * 7 + 1
  //@ ensures forall(k: nat, k < 7 ==> pieceAt(\result.line, 2 + 4 * k).col === 2 + pitchFor(width) * k + 1 && pieceAt(\result.line, 3 + 4 * k).col === 2 + pitchFor(width) * k + 2 && pieceAt(\result.line, 4 + 4 * k).col === (pitchFor(width) >= 3 ? 2 + pitchFor(width) * k + pitchFor(width) - 1 : 2 + pitchFor(width) * k + 2))
  //@ ensures forall(k: nat, k < 8 ==> pieceAt(\result.hooks, 3 * k).col === 2 + pitchFor(width) * k - 1 && pieceAt(\result.hooks, 3 * k + 1).col === 2 + pitchFor(width) * k)
  //@ ensures forall(k: nat, k < 8 ==> (pieceAt(\result.line, 1 + 4 * k).tone === "selected" <==> selected === k))
  //@ ensures forall(k: nat, k < 7 ==> pieceAt(\result.line, 2 + 4 * k).tone !== "selected" && pieceAt(\result.line, 3 + 4 * k).tone !== "selected" && pieceAt(\result.line, 4 + 4 * k).tone !== "selected")
  //@ ensures pieceAt(\result.line, 0).tone !== "selected" && pieceAt(\result.line, 30).tone !== "selected"
  //@ ensures forall(k: nat, k < 8 ==> (pieceAt(\result.hooks, 3 * k + 1).tone === "selected" <==> flagAt(chosen, k)) && pieceAt(\result.hooks, 3 * k).tone !== "selected" && pieceAt(\result.hooks, 3 * k + 2).tone !== "selected")
  //@ ensures forall(i: nat, i < 2 ==> pieceAt(\result.label, i).tone !== "selected")
  //@ ensures forall(i: nat, i < 3 ==> pieceAt(\result.stages, i).tone !== "selected")
  // Brackets show only without colour
  //@ ensures colour ==> pieceAt(\result.line, 0).text === "" && pieceAt(\result.line, 30).text === ""
  //@ ensures colour ==> forall(k: nat, k < 7 ==> pieceAt(\result.line, 2 + 4 * k).text === lineGlyph(statusAt(statuses, k + 1) !== "to-do", ascii) && pieceAt(\result.line, 4 + 4 * k).text === (pitchFor(width) >= 3 ? lineGlyph(statusAt(statuses, k + 1) !== "to-do", ascii) : ""))
  //@ ensures colour ==> forall(k: nat, k < 8 ==> pieceAt(\result.hooks, 3 * k).text === "" && pieceAt(\result.hooks, 3 * k + 2).text === "")
  const pitch = pitchFor(width);
  const rows = hookRows(redone, redoneTexts, pitch, width);
  const height = hookRowCount(rows);
  const lineRow = height;
  const runAt = runStation(statuses);
  const x = compactColumn(runAt, pitch);
  const status = pickStatus(statuses, runAt);
  const label = labelFor(milestoneShortName(runAt), pickWords(words, runAt), width - x, ascii);
  const shown = stagesShown(pitch, width, stageOf(runAt));
  const strongStage = isRunAt(status) ? stageOf(runAt) : 3;
  const leadText = !colour && selected === 0 ? "[" : "";
  const trailText = !colour && selected === 7 ? "]" : "";
  const line: CompactPiece[] = [
    { row: lineRow, col: 1, text: leadText, tone: "plain" },
    markPiece(statuses, 0, lineRow, pitch, selected, ascii), gapPiece(statuses, 0, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 0, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 0, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 1, lineRow, pitch, selected, ascii), gapPiece(statuses, 1, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 1, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 1, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 2, lineRow, pitch, selected, ascii), gapPiece(statuses, 2, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 2, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 2, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 3, lineRow, pitch, selected, ascii), gapPiece(statuses, 3, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 3, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 3, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 4, lineRow, pitch, selected, ascii), gapPiece(statuses, 4, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 4, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 4, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 5, lineRow, pitch, selected, ascii), gapPiece(statuses, 5, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 5, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 5, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 6, lineRow, pitch, selected, ascii), gapPiece(statuses, 6, 1, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 6, 2, lineRow, pitch, selected, ascii, colour), gapPiece(statuses, 6, 3, lineRow, pitch, selected, ascii, colour),
    markPiece(statuses, 7, lineRow, pitch, selected, ascii),
    { row: lineRow, col: compactColumn(7, pitch) + 1, text: trailText, tone: "plain" },
  ];
  const labelPieces: CompactPiece[] = [
    { row: lineRow + 1, col: x, text: label.head, tone: status === "now" ? "strong" : status === "to-do" ? "muted" : "plain" },
    { row: lineRow + 1, col: x + label.head.length, text: label.tail, tone: status === "to-do" ? "muted" : status },
  ];
  const stages: CompactPiece[] = [
    stagePiece("Plan", shown.plan, 2, lineRow + 2, strongStage === 0),
    stagePiece("Prove", shown.prove, compactColumn(5, pitch), lineRow + 2, strongStage === 1),
    stagePiece("Ship", shown.ship, compactColumn(7, pitch), lineRow + 2, strongStage === 2),
  ];
  const hooks: CompactPiece[] = [
    hookPiece(rows, redoneTexts, chosen, 0, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 0, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 0, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 1, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 1, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 1, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 2, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 2, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 2, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 3, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 3, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 3, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 4, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 4, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 4, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 5, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 5, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 5, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 6, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 6, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 6, 2, height, pitch, ascii, colour),
    hookPiece(rows, redoneTexts, chosen, 7, 0, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 7, 1, height, pitch, ascii, colour), hookPiece(rows, redoneTexts, chosen, 7, 2, height, pitch, ascii, colour),
  ];
  return { rows: height + 3, hookRows: height, line: line, label: labelPieces, stages: stages, hooks: hooks };
}

// The proof tests of the compact line live here, beside the helpers the drawing's contract names, which lsc carries
// only within this file. Each returns one value of state A of the design, the reviewers on their second try after one
// move back to the contracts, so compact.test.ts can refute its wrong twin through this contract alone.

// pdd_spot: At 40 columns the reviewers' mark, the third, stands at column 10: the gap is 4.
//@ ensures \result === 10
export function spotReviewersMarkColumn(): number {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).line, 9).col;
}

// pdd_spot: The reviewers' mark says they are under way.
//@ ensures \result === "●"
export function spotReviewersMarkText(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).line, 9).text;
}

// pdd_spot: At 20 columns the gap is 2, so ship's mark stands at column 16.
//@ ensures \result === 16
export function spotShipColumnNarrowest(): number {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 20, false, true).line, 29).col;
}

// pdd_spot: The contracts, moved back to once, have the hook ↩×1.
//@ ensures \result === "↩×1"
export function spotContractsHookText(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).hooks, 4).text;
}

// pdd_spot: The contracts' hook stands at their column, 6.
//@ ensures \result === 6
export function spotContractsHookColumn(): number {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).hooks, 4).col;
}

// pdd_spot: No move went back to intent, so it has no hook.
//@ ensures \result === ""
export function spotIntentHookText(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).hooks, 1).text;
}

// pdd_spot: The label starts at the column of the reviewers, the run's station, 10.
//@ ensures \result === 10
export function spotLabelColumn(): number {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).label, 0).col;
}

// pdd_spot: The label names the reviewers.
//@ ensures \result === "reviewers"
export function spotLabelName(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).label, 0).text;
}

// pdd_spot: With the reviewers selected, their mark is in the selected tone.
//@ ensures \result === "selected"
export function spotSelectedTone(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).line, 9).tone;
}

// pdd_spot: The contracts' mark keeps its own tone, done.
//@ ensures \result === "done"
export function spotUnselectedTone(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 2, [false, false, false, false, false, false, false, false], 40, false, true).line, 5).tone;
}

// pdd_spot: With colour, intent selected shows no bracket before its mark.
//@ ensures \result === ""
export function spotNoBracketWithColour(): string {
  return pieceAt(compactDrawing(["done", "done", "now", "to-do", "to-do", "to-do", "to-do", "to-do"], [0, 1, 0, 0, 0, 0, 0, 0], ["0", "1", "0", "0", "0", "0", "0", "0"], [["done"], ["done", "redone ×1"], ["now", "try 2 of 5"], ["to do"], ["to do"], ["to do"], ["to do"], ["to do"]], 0, [false, false, false, false, false, false, false, false], 40, false, true).line, 0).text;
}
