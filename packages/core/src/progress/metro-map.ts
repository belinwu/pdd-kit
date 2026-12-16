/**
 * The metro map of /pdd-graph (§5.5 of the design), drawn from plain values in LemmaScript's faithful subset and proven
 * in place. metro.ts reads a plan's groups into these values and turns the drawing back into spans.
 *
 * The map is drawn in three steps. metroLayout places everything from the widths of both styles' texts and never reads
 * the style, so Unicode and ASCII share one layout. metroDraw turns the layout into commands that write text at a line
 * and a column. metroCompose carries the commands out on a canvas of lines, each line's characters with a string of one
 * tone code a character beside it.
 *
 * Tone codes: " " none, "d" done, "n" now, "t" to do, "s" stopped, "m" muted, "g" strong and "S" selected.
 */

import { milestoneShortName, statusMarkOf } from "./marks.ts";
import { clearOfLeg, column, cutKeep, fitsWidth, gap, labelRoom, margin, narrowMap, perRowChoice, rowLength, runsLeft, sharedEnd, shownWidth, stationsPerRow, stubRoom, tagShowsCount, trackLabelGap, trackLabelStart, trackLabelWidth, turnAt, turnColumn } from "./metro-rules.ts";

/**
 * A milestone of the plan, drawn as a station: its status, whether it is selected, its tries in the checklist's words
 * ("" for none), the most tries its loop takes (0 for no loop), and how often it was redone and repaired (0 for none).
 */
export interface MapStation {
  milestone: number;
  status: "done" | "now" | "to-do" | "stopped";
  selected: boolean;
  tries: string;
  cap: number;
  redone: number;
  repairs: number;
}

/**
 * A move back, drawn above the station it left: `from` and `to` are stations' places in the list, `to` -1 for the
 * "+N earlier" fold of the station's oldest moves back, which folds `folded` of them. `clock` is when it moved.
 */
export interface MapMove {
  from: number;
  to: number;
  clock: string;
  folded: number;
  selected: boolean;
}

/** A stage's tag, drawn above its first station: the stage's name and status, and how many of its steps are done. */
export interface MapTag {
  station: number;
  name: string;
  status: "done" | "now" | "to-do" | "stopped";
  done: number;
  total: number;
}

/** Each text of the map in one style, as cut to its room, with the tone codes of each character of a tag. */
export interface MapTexts {
  labels: string[];
  noteStation: number[];
  notes: string[];
  noteTones: string[];
  tags: string[];
  tagTones: string[];
  tagWhole: boolean[];
  moves: string[];
}

/**
 * Where everything of the map is, in either style: how many stations each row holds, each station's row, slot and
 * column, each row's first station, length, stage-tag line (-1 for none), station line and last line, each move's line
 * and the column its text starts at, whether it crosses rows, whether each tag shows its count, each line that runs
 * down to a station (its column, its first line and the line of its station), each text a line down may end at, the
 * turn's column and the map's height in lines.
 */
export interface MetroLayout {
  narrow: boolean;
  perRow: number;
  turn: number;
  height: number;
  stationRow: number[];
  stationSlot: number[];
  stationX: number[];
  rowStart: number[];
  rowSize: number[];
  rowTagLine: number[];
  rowLine: number[];
  rowBottom: number[];
  moveLine: number[];
  moveStart: number[];
  moveCrosses: boolean[];
  tagCount: boolean[];
  legX: number[];
  legFrom: number[];
  legTo: number[];
  startX: number[];
  startY: number[];
}

/** One step of drawing: write `text` (one tone code a character in `tones`) at column `x` of line `y`, run a line down column `x` from line `y` to line `to`, or mark where a text a line down may end at starts. */
export interface MapCommand {
  kind: "put" | "down" | "start";
  x: number;
  y: number;
  text: string;
  tones: string;
  to: number;
}

/** The drawn map: its lines, each line's tone codes, and whether one part was drawn over another or a line ran into text. */
export interface MetroDrawing {
  lines: string[];
  tones: string[];
  overlap: boolean;
}

/** A place past every list's ends, for a lookup that finds nothing. */
export const noStation = -1;

/** Another place past every list's ends, so two lookups that find nothing never compare equal. */
export const otherStation = -2;

/** The larger of two numbers. */
export function larger(a: number, b: number): number {
  return a > b ? a : b;
}

/** The smaller of two numbers. */
export function smaller(a: number, b: number): number {
  return a < b ? a : b;
}

/**
 * Element `i` of a list, or `fallback` past its ends. It finds the element by counting, so a number read from data is
 * only ever compared, never used as a key.
 */
export function numberAt(xs: number[], i: number, fallback: number): number {
  let found = fallback;
  let k = 0;
  while (k < xs.length) {
    if (k === i) found = xs[k]!;
    k = k + 1;
  }
  return found;
}

/** Element `i` of a list of strings, or "" past its ends, found by counting. */
export function textAt(xs: string[], i: number): string {
  let found = "";
  let k = 0;
  while (k < xs.length) {
    if (k === i) found = xs[k]!;
    k = k + 1;
  }
  return found;
}

/** Element `i` of a list of flags, or false past its ends, found by counting. */
export function flagAt(xs: boolean[], i: number): boolean {
  let found = false;
  let k = 0;
  while (k < xs.length) {
    if (k === i) found = xs[k]!;
    k = k + 1;
  }
  return found;
}

/** Station `i`'s milestone, or -1 past the list's ends, found by counting. */
export function milestoneAt(stations: MapStation[], i: number): number {
  let found = 0 - 1;
  let k = 0;
  while (k < stations.length) {
    if (k === i) found = stations[k]!.milestone;
    k = k + 1;
  }
  return found;
}

/** Whether station `i`'s line has reached it, done, now or stopped, found by counting. */
export function reached(stations: MapStation[], i: number): boolean {
  let found = false;
  let k = 0;
  while (k < stations.length) {
    if (k === i) found = stations[k]!.status !== "to-do";
    k = k + 1;
  }
  return found;
}

/** `text` written `count` times. */
export function repeated(text: string, count: number): string {
  let out = "";
  let made = 0;
  while (made < count) {
    out = out + text;
    made = made + 1;
  }
  return out;
}

/** A symbol of the map, in Unicode or in ASCII. Only the symbols differ between the two styles. */
export function glyph(name: string, ascii: boolean): string {
  if (name === "solid") return ascii ? "=" : "━";
  if (name === "dotted") return ascii ? "-" : "┄";
  if (name === "up") return ascii ? "|" : "┃";
  if (name === "upDotted") return ascii ? ":" : "┊";
  if (name === "back") return ascii ? "<" : "◀";
  if (name === "forth") return ascii ? ">" : "▶";
  if (name === "down") return ascii ? "v" : "▼";
  if (name === "ellipsis") return ascii ? "." : "…";
  if (name === "trackLeft") return ascii ? "+" : "┏";
  if (name === "trackRight") return ascii ? "+" : "┓";
  if (name === "cross") return ascii ? "+" : "╋";
  if (name === "joinLeft") return ascii ? "+" : "┣";
  if (name === "joinRight") return ascii ? "+" : "┫";
  if (name === "turnRightTop") return ascii ? "+" : "┓";
  if (name === "turnRightBottom") return ascii ? "+" : "┛";
  if (name === "turnRightDottedTop") return ascii ? "+" : "╮";
  if (name === "turnRightDottedBottom") return ascii ? "+" : "╯";
  if (name === "turnLeftTop") return ascii ? "+" : "┏";
  if (name === "turnLeftBottom") return ascii ? "+" : "┗";
  if (name === "turnLeftDottedTop") return ascii ? "+" : "╭";
  if (name === "turnLeftDottedBottom") return ascii ? "+" : "╰";
  if (name === "jump") return ascii ? "<- " : "↩ ";
  if (name === "dot") return ascii ? " - " : " · ";
  if (name === "times") return ascii ? "x" : "×";
  if (name === "loop") return ascii ? "" : "⟲ ";
  if (name === "repair") return ascii ? "" : "⇄ ";
  return "";
}

/** A station's mark on the line, one column wide: ✓ ● ○ ✗, or x * o ! in ASCII. */
export function stationMark(status: "done" | "now" | "to-do" | "stopped", ascii: boolean): string {
  if (status === "done") return ascii ? "x" : "✓";
  if (status === "now") return ascii ? "*" : "●";
  if (status === "to-do") return ascii ? "o" : "○";
  return ascii ? "!" : "✗";
}

/** A status's tone code. */
export function statusTone(status: "done" | "now" | "to-do" | "stopped"): string {
  if (status === "done") return "d";
  if (status === "now") return "n";
  if (status === "to-do") return "t";
  return "s";
}

/** A station label's tone code, as the checklist's: plain when done or stopped, strong when now and muted when to do. */
export function labelTone(status: "done" | "now" | "to-do" | "stopped"): string {
  if (status === "now") return "g";
  if (status === "to-do") return "m";
  return " ";
}

/** `text` cut to `room` columns by metro-rules.ts's cutKeep, ending in an ellipsis when cut. */
export function cut(text: string, room: number, ascii: boolean): string {
  const length = text.length;
  const keep = cutKeep(length, room);
  if (keep === length) return text;
  if (room < 1 || keep < 0) return "";
  return text.slice(0, keep) + glyph("ellipsis", ascii);
}

/** The notes under a station, uncut: its tries, how often it was redone, its repairs, and "may stop" under security testing. */
export function noteTexts(station: MapStation, ascii: boolean): string[] {
  const notes: string[] = [];
  const word = ascii ? station.tries : (station.tries.indexOf("try ") === 0 ? station.tries.slice(4) : station.tries);
  if (station.tries !== "") notes.push(glyph("loop", ascii) + word);
  else if (station.cap > 0 && station.status === "to-do") notes.push(`${glyph("loop", ascii)}up to ${station.cap}`);
  if (station.redone > 0) notes.push(`redone ${glyph("times", ascii)}${station.redone}`);
  if (station.repairs > 0) notes.push(`${glyph("repair", ascii)}${station.repairs} repair${station.repairs === 1 ? "" : "s"}`);
  if (station.milestone === 6 && (station.status === "to-do" || station.status === "now")) notes.push("may stop");
  return notes;
}

/** The tone code of each note under a station, in either style: the tries in the now tone while running, the rest muted. */
export function noteTones(station: MapStation): string[] {
  const tones: string[] = [];
  if (station.tries !== "") tones.push(station.status === "now" ? "n" : "m");
  else if (station.cap > 0 && station.status === "to-do") tones.push("m");
  if (station.redone > 0) tones.push("m");
  if (station.repairs > 0) tones.push("m");
  if (station.milestone === 6 && (station.status === "to-do" || station.status === "now")) tones.push("m");
  return tones;
}

/** The text of a move back above its station, uncut: "+N earlier" for a fold, else where it went and when. */
export function moveText(move: MapMove, stations: MapStation[], ascii: boolean): string {
  if (move.to < 0) return `+${move.folded} earlier`;
  const target = milestoneShortName(milestoneAt(stations, move.to));
  return glyph("jump", ascii) + "to " + target + glyph("dot", ascii) + move.clock;
}

/** Every text of the map in one style, cut to the room `width` gives it. */
export function mapTexts(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MapTexts {
  const room = labelRoom(width);
  const longRoom = stubRoom(width);
  const labels: string[] = [];
  const noteStation: number[] = [];
  const notes: string[] = [];
  const toneList: string[] = [];
  let i = 0;
  while (i < stations.length) {
    const station = stations[i]!;
    labels.push(cut(milestoneShortName(station.milestone), room, ascii));
    const texts = noteTexts(station, ascii);
    const noteCodes = noteTones(station);
    let n = 0;
    while (n < texts.length) {
      noteStation.push(i);
      notes.push(cut(texts[n]!, room, ascii));
      toneList.push(textAt(noteCodes, n));
      n = n + 1;
    }
    i = i + 1;
  }
  const tagTexts: string[] = [];
  const tagToneList: string[] = [];
  const tagWhole: boolean[] = [];
  let t = 0;
  while (t < tags.length) {
    const tag = tags[t]!;
    const mark = statusMarkOf(tag.status, ascii);
    const shown = cut(mark + " " + tag.name, room, ascii);
    const tagCodes = repeated(statusTone(tag.status), mark.length) + " " + repeated("g", tag.name.length);
    tagTexts.push(shown);
    tagToneList.push(tagCodes.slice(0, shown.length));
    tagWhole.push(shown.length > mark.length + 1);
    t = t + 1;
  }
  const moveTexts: string[] = [];
  let k = 0;
  while (k < moves.length) {
    moveTexts.push(cut(moveText(moves[k]!, stations, ascii), longRoom, ascii));
    k = k + 1;
  }
  return { labels: labels, noteStation: noteStation, notes: notes, noteTones: toneList, tags: tagTexts, tagTones: tagToneList, tagWhole: tagWhole, moves: moveTexts };
}

/** How many columns a station's label and notes take in one style, at least 1 for its mark. */
export function stationWidth(texts: MapTexts, station: number): number {
  let widest = larger(1, textAt(texts.labels, station).length);
  let n = 0;
  while (n < texts.notes.length) {
    if (numberAt(texts.noteStation, n, noStation) === station) widest = larger(widest, textAt(texts.notes, n).length);
    n = n + 1;
  }
  return widest;
}

/** How many notes a station has. */
export function noteCount(texts: MapTexts, station: number): number {
  let count = 0;
  let n = 0;
  while (n < texts.noteStation.length) {
    if (numberAt(texts.noteStation, n, noStation) === station) count = count + 1;
    n = n + 1;
  }
  return count;
}

/** The row each station stands on with `perRow` stations a row, in the order the run reaches them. */
export function stationRows(count: number, perRow: number): number[] {
  //@ requires perRow >= 1
  const rows: number[] = [];
  let start = 0;
  let row = 0;
  while (start < count) {
    const size = rowLength(start, count, perRow);
    let slot = 0;
    while (slot < size) {
      rows.push(row);
      slot = slot + 1;
    }
    start = start + size;
    row = row + 1;
  }
  return rows;
}

/** Each station's slot on its row with `perRow` stations a row. */
export function stationSlots(count: number, perRow: number): number[] {
  //@ requires perRow >= 1
  const slots: number[] = [];
  let start = 0;
  while (start < count) {
    const size = rowLength(start, count, perRow);
    let slot = 0;
    while (slot < size) {
      slots.push(slot);
      slot = slot + 1;
    }
    start = start + size;
  }
  return slots;
}

/** Each station's column with `perRow` stations a row: 0 on a narrow map, else by metro-rules.ts's column. */
export function stationColumns(rows: number[], slots: number[], perRow: number, narrow: boolean): number[] {
  const xs: number[] = [];
  let i = 0;
  while (i < rows.length) {
    const slot = numberAt(slots, i, 0);
    const row = numberAt(rows, i, 0);
    xs.push(narrow ? 0 : column(slot, perRow, runsLeft(row)));
    i = i + 1;
  }
  return xs;
}

/** Whether a move back's two stations stand on different rows, as a fold, which has no target, does. */
export function crossesRows(move: MapMove, rows: number[]): boolean {
  return move.to < 0 || numberAt(rows, move.from, noStation) !== numberAt(rows, move.to, otherStation);
}

/**
 * Where each fold's and stub's text starts with `perRow` stations a row: at its station's column, or past each line
 * that runs down from a move above it on its row and that the text would cover, left to right, by clearOfLeg.
 * A side track keeps its station's column.
 */
export function moveStarts(moves: MapMove[], rows: number[], xs: number[], uni: MapTexts, asc: MapTexts, perRow: number, narrow: boolean): number[] {
  const starts: number[] = [];
  let legs: number[] = [];
  let legRow = noStation;
  let k = 0;
  while (k < moves.length) {
    const move = moves[k]!;
    const row = numberAt(rows, move.from, noStation);
    if (row !== legRow) {
      legs = [];
      legRow = row;
    }
    const x = numberAt(xs, move.from, 0);
    if (!crossesRows(move, rows)) {
      legs.push(x);
      legs.push(numberAt(xs, move.to, 0));
      starts.push(x);
    } else {
      const textWidth = larger(textAt(uni.moves, k).length, textAt(asc.moves, k).length);
      let start = x;
      let slot = 0;
      while (slot < perRow) {
        const leg = narrow ? 0 : margin + gap * slot;
        let seen = false;
        let l = 0;
        while (l < legs.length) {
          if (legs[l]! === leg) seen = true;
          l = l + 1;
        }
        if (leg !== x && seen) start = clearOfLeg(start, textWidth, leg);
        slot = slot + 1;
      }
      starts.push(start);
      if (move.to >= 0) legs.push(x);
    }
    k = k + 1;
  }
  return starts;
}

/** Where each text of the map ends with `perRow` stations a row, in both styles: each station's, each tag's and each fold's and stub's. */
export function textEnds(moves: MapMove[], tags: MapTag[], rows: number[], xs: number[], starts: number[], uni: MapTexts, asc: MapTexts, width: number): number[] {
  const room = labelRoom(width);
  const ends: number[] = [];
  let i = 0;
  while (i < xs.length) {
    ends.push(sharedEnd(numberAt(xs, i, 0), stationWidth(uni, i), stationWidth(asc, i)));
    i = i + 1;
  }
  let t = 0;
  while (t < tags.length) {
    const tag = tags[t]!;
    const reserve = smaller(room, tag.name.length + 4);
    ends.push(sharedEnd(numberAt(xs, tag.station, 0), larger(textAt(uni.tags, t).length, reserve), larger(textAt(asc.tags, t).length, reserve)));
    t = t + 1;
  }
  let k = 0;
  while (k < moves.length) {
    if (crossesRows(moves[k]!, rows)) ends.push(sharedEnd(numberAt(starts, k, 0), textAt(uni.moves, k).length, textAt(asc.moves, k).length));
    k = k + 1;
  }
  return ends;
}

/** Whether the map fits `width` columns with `perRow` stations a row. */
export function layoutFits(stations: MapStation[], moves: MapMove[], tags: MapTag[], uni: MapTexts, asc: MapTexts, width: number, perRow: number, narrow: boolean): boolean {
  //@ requires perRow >= 1
  const rows = stationRows(stations.length, perRow);
  const slots = stationSlots(stations.length, perRow);
  const xs = stationColumns(rows, slots, perRow, narrow);
  const starts = moveStarts(moves, rows, xs, uni, asc, perRow, narrow);
  return fitsWidth(turnColumn(textEnds(moves, tags, rows, xs, starts, uni, asc, width)), width);
}

/** The first and last station of each row, as a list of first stations, from each station's row. */
export function rowStarts(rows: number[]): number[] {
  const starts: number[] = [];
  let i = 0;
  while (i < rows.length) {
    if (i === 0 || numberAt(rows, i, 0) !== numberAt(rows, i - 1, 0)) starts.push(i);
    i = i + 1;
  }
  return starts;
}

/** Whether each move back crosses rows. */
export function crossings(moves: MapMove[], rows: number[]): boolean[] {
  const out: boolean[] = [];
  let k = 0;
  while (k < moves.length) {
    out.push(crossesRows(moves[k]!, rows));
    k = k + 1;
  }
  return out;
}

/** A tag's count, as "  2 of 5 done". */
export function tagCountText(tag: MapTag): string {
  return `  ${tag.done} of ${tag.total} done`;
}

/**
 * Whether each stage tag shows its count, by metro-rules.ts's tagShowsCount: only when neither style cut its mark and
 * name, and the whole tag ends a blank column before the next tag on its row and before the turn.
 */
export function tagCounts(tags: MapTag[], rows: number[], xs: number[], uni: MapTexts, asc: MapTexts, turn: number): boolean[] {
  const out: boolean[] = [];
  let t = 0;
  while (t < tags.length) {
    const tag = tags[t]!;
    const x = numberAt(xs, tag.station, 0);
    const row = numberAt(rows, tag.station, noStation);
    let nextTag = turn;
    let u = 0;
    while (u < tags.length) {
      const other = numberAt(xs, tags[u]!.station, 0);
      if (numberAt(rows, tags[u]!.station, otherStation) === row && other > x) nextTag = smaller(nextTag, other);
      u = u + 1;
    }
    const bare = larger(textAt(uni.tags, t).length, textAt(asc.tags, t).length);
    out.push(flagAt(uni.tagWhole, t) && flagAt(asc.tagWhole, t) && tagShowsCount(x, bare, tagCountText(tag).length, nextTag, turn));
    t = t + 1;
  }
  return out;
}

/**
 * The metro map's layout: each station's place and each move's, from both styles' texts, so it never reads the style.
 * metro-rules.ts decides each number: how many stations a row holds, each column, each room, the turn and the starts.
 */
export function metroLayout(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number): MetroLayout {
  const uni = mapTexts(stations, moves, tags, width, false);
  const asc = mapTexts(stations, moves, tags, width, true);
  const narrow = narrowMap(width);
  const fits: boolean[] = [];
  let j = 0;
  while (j < 7) {
    const choice = perRowChoice(j);
    fits.push(choice >= 1 && layoutFits(stations, moves, tags, uni, asc, width, choice, narrow));
    j = j + 1;
  }
  const perRow = larger(1, stationsPerRow(fits));
  const rows = stationRows(stations.length, perRow);
  const slots = stationSlots(stations.length, perRow);
  const xs = stationColumns(rows, slots, perRow, narrow);
  const starts = moveStarts(moves, rows, xs, uni, asc, perRow, narrow);
  const ends = textEnds(moves, tags, rows, xs, starts, uni, asc, width);
  const turn = turnColumn(ends);
  const firsts = rowStarts(rows);
  const rowSize: number[] = [];
  const rowTagLine: number[] = [];
  const rowLine: number[] = [];
  const rowBottom: number[] = [];
  const moveLine: number[] = [];
  const legX: number[] = [];
  const legFrom: number[] = [];
  const legTo: number[] = [];
  const startX: number[] = [];
  const startY: number[] = [];
  let y = 0;
  let r = 0;
  let moveAt = 0;
  while (r < firsts.length) {
    const first = numberAt(firsts, r, 0);
    const next = r + 1 < firsts.length ? numberAt(firsts, r + 1, 0) : stations.length;
    rowSize.push(next - first);
    if (r > 0) y = y + 1;
    let hasTag = false;
    let t = 0;
    while (t < tags.length) {
      if (tags[t]!.station >= first && tags[t]!.station < next) hasTag = true;
      t = t + 1;
    }
    rowTagLine.push(hasTag ? y : noStation);
    if (hasTag) y = y + 1;
    const legsFromHere = legX.length;
    while (moveAt < moves.length && moves[moveAt]!.from < next) {
      const move = moves[moveAt]!;
      const x = numberAt(xs, move.from, 0);
      moveLine.push(y);
      if (move.to < 0) {
        startX.push(numberAt(starts, moveAt, 0));
        startY.push(y);
        y = y + 1;
      } else if (crossesRows(move, rows)) {
        startX.push(numberAt(starts, moveAt, 0));
        startY.push(y);
        legX.push(x);
        legFrom.push(y + 2);
        y = y + 2;
      } else {
        const other = numberAt(xs, move.to, 0);
        legX.push(smaller(x, other));
        legFrom.push(y + 2);
        legX.push(larger(x, other));
        legFrom.push(y + 2);
        y = y + 2;
      }
      moveAt = moveAt + 1;
    }
    let leg = legsFromHere;
    while (leg < legX.length) {
      legTo.push(y);
      leg = leg + 1;
    }
    rowLine.push(y);
    let most = 0;
    let s = first;
    while (s < next) {
      most = larger(most, noteCount(uni, s));
      s = s + 1;
    }
    rowBottom.push(y + 1 + most);
    y = y + 2 + most;
    r = r + 1;
  }
  return {
    narrow: narrow, perRow: perRow, turn: turn, height: y,
    stationRow: rows, stationSlot: slots, stationX: xs,
    rowStart: firsts, rowSize: rowSize, rowTagLine: rowTagLine, rowLine: rowLine, rowBottom: rowBottom,
    moveLine: moveLine, moveStart: starts, moveCrosses: crossings(moves, rows),
    tagCount: tagCounts(tags, rows, xs, uni, asc, turn), legX: legX, legFrom: legFrom, legTo: legTo, startX: startX, startY: startY,
  };
}

/** A command that writes `text`, each character in the tone `tone`, at column `x` of line `y`. */
export function putCommand(x: number, y: number, text: string, tone: string): MapCommand {
  return { kind: "put", x: x, y: y, text: text, tones: repeated(tone, text.length), to: 0 };
}

/** The commands that draw a row's stage tags, its moves back and the lines down from them, its stations' line and its turns. */
export function rowCommands(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, texts: MapTexts, r: number, ascii: boolean): MapCommand[] {
  const out: MapCommand[] = [];
  const first = numberAt(layout.rowStart, r, 0);
  const size = numberAt(layout.rowSize, r, 0);
  const line = numberAt(layout.rowLine, r, 0);
  const tagLine = numberAt(layout.rowTagLine, r, noStation);
  const leftward = runsLeft(r);
  const solid = glyph("solid", ascii);
  if (tagLine >= 0) {
    let t = 0;
    while (t < tags.length) {
      const tag = tags[t]!;
      if (tag.station >= first && tag.station < first + size) {
        const count = flagAt(layout.tagCount, t) ? tagCountText(tag) : "";
        const text = textAt(texts.tags, t) + count;
        const tones = textAt(texts.tagTones, t) + repeated("m", count.length);
        out.push({ kind: "put", x: numberAt(layout.stationX, tag.station, 0), y: tagLine, text: text, tones: tones, to: 0 });
      }
      t = t + 1;
    }
  }
  let k = 0;
  while (k < moves.length) {
    const move = moves[k]!;
    if (move.from >= first && move.from < first + size) {
      const x = numberAt(layout.stationX, move.from, 0);
      const start = numberAt(layout.moveStart, k, x);
      const y = numberAt(layout.moveLine, k, 0);
      const moveWords = textAt(texts.moves, k);
      if (flagAt(layout.moveCrosses, k)) {
        out.push({ kind: "start", x: start, y: y, text: "", tones: "", to: 0 });
        if (start > x) out.push(putCommand(x, y, (move.to < 0 ? solid : glyph("trackLeft", ascii)) + repeated(solid, start - x - 2), "d"));
        if (move.to < 0) out.push(putCommand(start, y, moveWords, move.selected ? "S" : "m"));
        else {
          out.push(putCommand(start, y, moveWords, move.selected ? "S" : "d"));
          out.push(putCommand(x, y + 1, glyph("up", ascii), "d"));
        }
      } else {
        const toX = numberAt(layout.stationX, move.to, 0);
        const a = smaller(x, toX);
        const b = larger(x, toX);
        const fromSlot = numberAt(layout.stationSlot, move.from, 0);
        const toSlot = numberAt(layout.stationSlot, move.to, 0);
        const span = fromSlot > toSlot ? fromSlot - toSlot : toSlot - fromSlot;
        const left = a + gap * trackLabelGap(span);
        const label = ascii ? ` <-${move.clock} ` : ` ${glyph("jump", ascii)}${move.clock} `;
        const shown = trackLabelWidth(left, left + gap, label.length);
        const labelStart = trackLabelStart(left, gap - 1 - shown);
        out.push(putCommand(a, y, glyph("trackLeft", ascii) + repeated(solid, labelStart - a - 1), "d"));
        out.push(putCommand(labelStart, y, cut(label, shown, ascii), move.selected ? "S" : "d"));
        out.push(putCommand(labelStart + shown, y, repeated(solid, b - labelStart - shown) + glyph("trackRight", ascii), "d"));
        out.push(putCommand(toX, y + 1, glyph("down", ascii), "d"));
        out.push(putCommand(x, y + 1, glyph("up", ascii), "d"));
      }
    }
    k = k + 1;
  }
  let leg = 0;
  while (leg < layout.legX.length) {
    if (numberAt(layout.legTo, leg, noStation) === line) out.push({ kind: "down", x: numberAt(layout.legX, leg, 0), y: numberAt(layout.legFrom, leg, 0), text: "", tones: "", to: line });
    leg = leg + 1;
  }
  let slot = 0;
  while (slot + 1 < size) {
    const station = first + slot;
    const markX = numberAt(layout.stationX, station, 0);
    const nextX = numberAt(layout.stationX, station + 1, 0);
    const reach = reached(stations, station + 1);
    const segment = repeated(reach ? solid : glyph("dotted", ascii), gap - 1);
    out.push(putCommand(smaller(markX, nextX) + 1, line, leftward ? glyph("back", ascii) + segment.slice(1) : segment, reach ? "d" : "m"));
    slot = slot + 1;
  }
  if (r > 0 && !layout.narrow) {
    const firstX = numberAt(layout.stationX, first, 0);
    const isSolid = reached(stations, first);
    const tone = isSolid ? "d" : "m";
    const along = isSolid ? solid : glyph("dotted", ascii);
    const down = isSolid ? glyph("up", ascii) : glyph("upDotted", ascii);
    const edge = turnAt(r - 1, layout.turn);
    if (edge === 0) out.push(putCommand(0, line, glyph(isSolid ? "turnLeftBottom" : "turnLeftDottedBottom", ascii) + glyph("forth", ascii), tone));
    else out.push(putCommand(firstX + 1, line, (leftward ? glyph("back", ascii) : along) + repeated(along, edge - firstX - 2) + glyph(isSolid ? "turnRightBottom" : "turnRightDottedBottom", ascii), tone));
    let between = numberAt(layout.rowLine, r - 1, 0) + 1;
    while (between < line) {
      out.push(putCommand(edge, between, down, tone));
      between = between + 1;
    }
  }
  if (r + 1 < layout.rowStart.length && !layout.narrow) {
    const lastX = numberAt(layout.stationX, first + size - 1, 0);
    const nextFirst = numberAt(layout.rowStart, r + 1, 0);
    const reachNext = reached(stations, nextFirst);
    const tone = reachNext ? "d" : "m";
    const along = reachNext ? solid : glyph("dotted", ascii);
    const edge = turnAt(r, layout.turn);
    if (edge === 0) out.push(putCommand(0, line, glyph(reachNext ? "turnLeftTop" : "turnLeftDottedTop", ascii) + repeated(along, lastX - 1), tone));
    else out.push(putCommand(lastX + 1, line, repeated(along, edge - lastX - 1) + glyph(reachNext ? "turnRightTop" : "turnRightDottedTop", ascii), tone));
  }
  return out;
}

/** The commands that draw each station's label and notes under its mark. */
export function labelCommands(stations: MapStation[], layout: MetroLayout, texts: MapTexts): MapCommand[] {
  const out: MapCommand[] = [];
  let i = 0;
  while (i < stations.length) {
    const station = stations[i]!;
    const x = numberAt(layout.stationX, i, 0);
    const line = numberAt(layout.rowLine, numberAt(layout.stationRow, i, 0), 0);
    out.push(putCommand(x, line + 1, textAt(texts.labels, i), station.selected ? "S" : labelTone(station.status)));
    let below = 0;
    let n = 0;
    while (n < texts.notes.length) {
      if (numberAt(texts.noteStation, n, noStation) === i) {
        out.push(putCommand(x, line + 2 + below, textAt(texts.notes, n), textAt(texts.noteTones, n)));
        below = below + 1;
      }
      n = n + 1;
    }
    i = i + 1;
  }
  return out;
}

/** The commands that draw each station's mark, at its column on its row's line, in its status's tone. */
export function markCommands(stations: MapStation[], layout: MetroLayout, ascii: boolean): MapCommand[] {
  const out: MapCommand[] = [];
  let i = 0;
  while (i < stations.length) {
    const station = stations[i]!;
    const line = numberAt(layout.rowLine, numberAt(layout.stationRow, i, 0), 0);
    out.push(putCommand(numberAt(layout.stationX, i, 0), line, stationMark(station.status, ascii), statusTone(station.status)));
    i = i + 1;
  }
  return out;
}

/** Every command that draws the map in one style: each row's tags, moves, lines down, stations' line and turns, then the labels and notes, then the marks. */
export function metroDraw(stations: MapStation[], moves: MapMove[], tags: MapTag[], layout: MetroLayout, width: number, ascii: boolean): MapCommand[] {
  const texts = mapTexts(stations, moves, tags, width, ascii);
  let out: MapCommand[] = [];
  let r = 0;
  while (r < layout.rowStart.length) {
    out = [...out, ...rowCommands(stations, moves, tags, layout, texts, r, ascii)];
    r = r + 1;
  }
  return [...out, ...labelCommands(stations, layout, texts), ...markCommands(stations, layout, ascii)];
}

/** `text` with spaces after it up to `count` characters. */
export function padded(text: string, count: number): string {
  let out = text;
  while (out.length < count) out = out + " ";
  return out;
}

/** A canvas of lines: each line's characters and its tone codes, whether one part was drawn over another, and where texts a line down may end at start. */
export interface MapCanvas {
  chars: string[];
  tones: string[];
  overlap: boolean;
  startX: number[];
  startY: number[];
}

/** `lines` with line `y` replaced by `line`. */
export function withLine(lines: string[], y: number, line: string): string[] {
  const out: string[] = [];
  let i = 0;
  while (i < lines.length) {
    out.push(i === y ? line : lines[i]!);
    i = i + 1;
  }
  return out;
}

/**
 * The canvas with `text` written at column `x` of line `y`. A space never covers a character. A character over a
 * different one marks an overlap, which the layout rules out.
 */
export function canvasPut(canvas: MapCanvas, x: number, y: number, text: string, tones: string): MapCanvas {
  if (y < 0 || y >= canvas.chars.length || x < 0 || text.length === 0) return canvas;
  const chars = padded(textAt(canvas.chars, y), x + text.length);
  const codes = padded(textAt(canvas.tones, y), x + text.length);
  let mergedChars = "";
  let mergedTones = "";
  let overlap = canvas.overlap;
  let k = 0;
  while (k < text.length) {
    const ch = text.slice(k, k + 1);
    const old = chars.slice(x + k, x + k + 1);
    if (ch !== " " && old !== " " && old !== ch) overlap = true;
    if (ch !== " " || old === " ") {
      mergedChars = mergedChars + ch;
      mergedTones = mergedTones + (k < tones.length ? tones.slice(k, k + 1) : " ");
    } else {
      mergedChars = mergedChars + old;
      mergedTones = mergedTones + codes.slice(x + k, x + k + 1);
    }
    k = k + 1;
  }
  const lineChars = chars.slice(0, x) + mergedChars + chars.slice(x + text.length);
  const lineTones = codes.slice(0, x) + mergedTones + codes.slice(x + text.length);
  return { chars: withLine(canvas.chars, y, lineChars), tones: withLine(canvas.tones, y, lineTones), overlap: overlap, startX: canvas.startX, startY: canvas.startY };
}

/** Whether a text a line down may end at starts at column `x` of line `y`. */
export function startsAt(canvas: MapCanvas, x: number, y: number): boolean {
  let found = false;
  let i = 0;
  while (i < canvas.startX.length) {
    if (numberAt(canvas.startX, i, noStation) === x && numberAt(canvas.startY, i, noStation) === y) found = true;
    i = i + 1;
  }
  return found;
}

/**
 * The canvas with a line run down column `x` from line `y` to the line before `to`: it crosses a side track's or a
 * stub's line, joins a corner it meets and runs on past another line down. It stops at a text a line down may end
 * at, and any other text it meets marks an overlap.
 */
export function canvasDown(canvas: MapCanvas, x: number, y: number, to: number, ascii: boolean): MapCanvas {
  let out = canvas;
  let below = y;
  let going = true;
  while (going && below < to) {
    const line = textAt(out.chars, below);
    const ch = x < line.length ? line.slice(x, x + 1) : " ";
    const up = glyph("up", ascii);
    if (ch === up || ch === glyph("down", ascii) || ch === glyph("cross", ascii) || ch === glyph("joinLeft", ascii) || ch === glyph("joinRight", ascii)) {
      below = below + 1;
    } else {
      const drawn = ch === " " ? up : ch === glyph("solid", ascii) ? glyph("cross", ascii) : ch === glyph("trackLeft", ascii) ? glyph("joinLeft", ascii) : ch === glyph("trackRight", ascii) ? glyph("joinRight", ascii) : "";
      if (drawn === "") {
        if (!startsAt(out, x, below)) out = { chars: out.chars, tones: out.tones, overlap: true, startX: out.startX, startY: out.startY };
        going = false;
      } else {
        const chars = padded(line, x + 1);
        const codes = padded(textAt(out.tones, below), x + 1);
        out = { chars: withLine(out.chars, below, chars.slice(0, x) + drawn + chars.slice(x + 1)), tones: withLine(out.tones, below, codes.slice(0, x) + "d" + codes.slice(x + 1)), overlap: out.overlap, startX: out.startX, startY: out.startY };
        below = below + 1;
      }
    }
  }
  return out;
}

/** How long a line is once the blank characters after its last drawn one are left off: a selected space is drawn. */
export function drawnLength(chars: string, tones: string, end: number): number {
  let length = end;
  while (length > 0 && chars.slice(length - 1, length) === " " && tones.slice(length - 1, length) !== "S") length = length - 1;
  return length;
}

/** The map the commands draw on `height` lines, each line cut to `width` columns by metro-rules.ts's shownWidth. */
export function metroCompose(commands: MapCommand[], height: number, width: number, ascii: boolean): MetroDrawing {
  const empty: string[] = [];
  let made = 0;
  while (made < height) {
    empty.push("");
    made = made + 1;
  }
  let canvas: MapCanvas = { chars: empty, tones: empty, overlap: false, startX: [], startY: [] };
  let c = 0;
  while (c < commands.length) {
    const command = commands[c]!;
    if (command.kind === "put") canvas = canvasPut(canvas, command.x, command.y, command.text, command.tones);
    else if (command.kind === "start") canvas = { chars: canvas.chars, tones: canvas.tones, overlap: canvas.overlap, startX: [...canvas.startX, command.x], startY: [...canvas.startY, command.y] };
    else canvas = canvasDown(canvas, command.x, command.y, command.to, ascii);
    c = c + 1;
  }
  const lines: string[] = [];
  const tones: string[] = [];
  let y = 0;
  while (y < canvas.chars.length) {
    const chars = textAt(canvas.chars, y);
    const codes = textAt(canvas.tones, y);
    const natural = drawnLength(chars, codes, chars.length);
    const shown = drawnLength(chars, codes, shownWidth(natural, width));
    lines.push(chars.slice(0, shown));
    tones.push(codes.slice(0, shown));
    y = y + 1;
  }
  return { lines: lines, tones: tones, overlap: canvas.overlap };
}

/** The metro map: laid out once from both styles' texts, drawn in `ascii`'s symbols, each line at most `width` columns. */
export function metroMap(stations: MapStation[], moves: MapMove[], tags: MapTag[], width: number, ascii: boolean): MetroDrawing {
  if (stations.length === 0) return { lines: [], tones: [], overlap: false };
  const layout = metroLayout(stations, moves, tags, width);
  return metroCompose(metroDraw(stations, moves, tags, layout, width, ascii), layout.height, width, ascii);
}
