import type { GraphContent, GraphRows } from "./graph-view.ts";
import { tryCaps } from "./progress-rules.ts";
import { clockOf, milestoneShortNames, statusMark, type ProgressGroup, type ProgressItem, type RenderStyle, type Span, type StepStatus, type Tone } from "./render.ts";
import { clearOfLeg, column, cutKeep, fitsWidth, gap, labelRoom, narrowMap, perRowChoice, rowLength, runsLeft, sharedEnd, shownWidth, stationsPerRow, stubRoom, tagShowsCount, trackLabelGap, trackLabelStart, trackLabelWidth, turnAt, turnColumn } from "./metro-rules.ts";

/** The characters a map is drawn with, in Unicode or ASCII. Only the symbols differ between the two. */
interface Glyphs {
  solid: string; dotted: string; up: string; upDotted: string; back: string; forth: string; down: string; ellipsis: string;
  trackLeft: string; trackRight: string; cross: string; joinLeft: string; joinRight: string;
  turnRight: [string, string]; turnRightDotted: [string, string]; turnLeft: [string, string]; turnLeftDotted: [string, string];
  marks: Record<StepStatus, string>; jump: string; dot: string; times: string; loop: string; repair: string;
}

const unicode: Glyphs = {
  solid: "━", dotted: "┄", up: "┃", upDotted: "┊", back: "◀", forth: "▶", down: "▼", ellipsis: "…",
  trackLeft: "┏", trackRight: "┓", cross: "╋", joinLeft: "┣", joinRight: "┫",
  turnRight: ["┓", "┛"], turnRightDotted: ["╮", "╯"], turnLeft: ["┏", "┗"], turnLeftDotted: ["╭", "╰"],
  marks: { done: "✓", now: "●", "to-do": "○", stopped: "✗" }, jump: "↩ ", dot: " · ", times: "×", loop: "⟲ ", repair: "⇄ ",
};

const ascii: Glyphs = {
  solid: "=", dotted: "-", up: "|", upDotted: ":", back: "<", forth: ">", down: "v", ellipsis: ".",
  trackLeft: "+", trackRight: "+", cross: "+", joinLeft: "+", joinRight: "+",
  turnRight: ["+", "+"], turnRightDotted: ["+", "+"], turnLeft: ["+", "+"], turnLeftDotted: ["+", "+"],
  marks: { done: "x", now: "*", "to-do": "o", stopped: "!" }, jump: "<- ", dot: " - ", times: "x", loop: "", repair: "",
};

const columns = (text: string) => [...text].length;

/**
 * Stops the drawing at a column or a count that isn't a safe integer, which metro-rules.ts's proofs don't cover. Only
 * a width that isn't one can make one, and metroRows draws nothing for that width, so this never happens.
 */
const unsafe = (what: string): never => {
  throw new Error(`metro map: ${what} isn't a safe integer`);
};

/** `text` cut to `room` columns by metro-rules.ts's cutKeep, ending in an ellipsis when cut. */
function cut(text: string, room: number, glyphs: Glyphs): string {
  const length = columns(text);
  if (!Number.isSafeInteger(length) || !Number.isSafeInteger(room)) return unsafe("a text's length or room");
  const keep = cutKeep(length, room);
  if (keep === length) return text;
  return room >= 1 ? `${[...text].slice(0, keep).join("")}${glyphs.ellipsis}` : "";
}

/** Spans cut together to `room` columns, the last span shown ending in an ellipsis when cut. */
function cutSpans(spans: readonly Span[], room: number, glyphs: Glyphs): Span[] {
  const whole = spans.map(span => span.text).join("");
  const shown = cut(whole, room, glyphs);
  if (shown === whole) return [...spans];
  const out: Span[] = [];
  let left = [...shown];
  for (const span of spans) {
    if (left.length === 0) break;
    const take = left.slice(0, columns(span.text));
    left = left.slice(take.length);
    out.push(toned(take.join(""), span.tone));
  }
  return out;
}

const toned = (text: string, tone: Tone | undefined): Span => tone === undefined ? { text } : { text, tone };

/** A milestone of the plan drawn as a station: its item, its label and the notes under it. */
interface Station { item: ProgressItem; label: string; notes: Span[] }

/**
 * A move back drawn above the station it left: a side track or a stub, or the "+N earlier" fold of its oldest moves.
 * Moves keep progressGroups' order, which is the history's, so a clock set back never reorders them.
 */
interface Move { from: number; item: ProgressItem; to?: number; clock?: string }

/** A stage's tag above its first station: the stage's mark and name, and its count when there's room. */
interface Tag { station: number; name: string; bare: Span[]; count: Span }

/** How a loop milestone counts its tries: the reviewers' rounds or the security tests. */
const loopCaps: Readonly<Record<number, number>> = { 2: tryCaps.review, 6: tryCaps.attack };

/** The notes under a station: its tries, how often it was redone, its repairs, and "may stop" under security testing. */
function notesOf(item: ProgressItem, glyphs: Glyphs, style: RenderStyle): Span[] {
  const notes: Span[] = [];
  const milestone = item.milestone!;
  const cap = loopCaps[milestone];
  const loop = style.ascii ? item.tries : item.tries?.replace(/^try /, "");
  if (loop !== undefined) notes.push(toned(`${glyphs.loop}${loop}`, item.status === "now" ? "now" : "muted"));
  else if (cap !== undefined && item.status === "to-do") notes.push(toned(`${glyphs.loop}up to ${cap}`, "muted"));
  if (item.redone !== undefined) notes.push(toned(`redone ${glyphs.times}${item.redone}`, "muted"));
  if (item.repairs !== undefined) notes.push(toned(`${glyphs.repair}${item.repairs} repair${item.repairs === 1 ? "" : "s"}`, "muted"));
  if (milestone === 6 && (item.status === "to-do" || item.status === "now")) notes.push(toned("may stop", "muted"));
  return notes;
}

const labelTone: Record<StepStatus, Tone | undefined> = { done: undefined, now: "strong", "to-do": "muted", stopped: undefined };

/** The Plan, Prove and Ship groups read as stations, the moves back out of each, and each stage's tag. */
function readGroups(groups: readonly ProgressGroup[], glyphs: Glyphs, style: RenderStyle) {
  const stations: Station[] = [];
  const moves: Move[] = [];
  const tags: Tag[] = [];
  for (const group of groups) {
    let tagged = false;
    for (const item of group.items) {
      if (item.milestone !== undefined) {
        if (!tagged && group.total !== undefined) {
          tags.push({ station: stations.length, name: group.label, bare: [toned(style.ascii ? statusMark(group.status, style) : group.mark, group.status), { text: " " }, toned(group.label, "strong")], count: toned(`  ${group.done} of ${group.total} done`, "muted") });
          tagged = true;
        }
        stations.push({ item, label: milestoneShortNames[item.milestone]!, notes: notesOf(item, glyphs, style) });
      } else if (stations.length > 0 && (item.jump !== undefined || item.folded !== undefined)) {
        const from = stations.length - 1;
        if (item.jump === undefined) moves.push({ from, item });
        else moves.push({ from, item, to: item.jump.to, clock: clockOf(item.jump.at) });
      }
    }
  }
  for (const move of moves) if (move.to !== undefined) move.to = stations.findIndex(station => station.item.milestone === move.to);
  return { stations, moves: moves.filter(move => move.to !== -1), tags };
}

/** Text placed on the map: where it starts, its line, and its spans. */
interface Placed { x: number; y: number; spans: Span[] }

/** The map's characters, line by line, each a list of cells with their tone. */
class Canvas {
  private readonly lines = new Map<number, { char: string; tone: Tone | undefined }[]>();
  last = -1;

  /** Writes `text` from column `x` of line `y`. Drawing over another part of the map is a layout fault, so it throws. */
  put(x: number, y: number, text: string, tone: Tone | undefined): void {
    const line = this.lines.get(y) ?? [];
    [...text].forEach((char, k) => {
      while (line.length <= x + k) line.push({ char: " ", tone: undefined });
      const old = line[x + k]!.char;
      if (char !== " " && old !== " " && old !== char) throw new Error(`metro map: two parts overlap at column ${x + k} of line ${y}`);
      if (char !== " " || old === " ") line[x + k] = { char, tone };
    });
    this.lines.set(y, line);
    this.last = Math.max(this.last, y);
  }

  /**
   * A line running down column `x` through line `y` to a station: it crosses a side track's or a stub's line, joins a
   * corner it meets and runs on past another line down. It returns false at any other character, which is text.
   */
  down(x: number, y: number, glyphs: Glyphs): boolean {
    const char = this.lines.get(y)?.[x]?.char ?? " ";
    if ([glyphs.up, glyphs.down, glyphs.cross, glyphs.joinLeft, glyphs.joinRight].includes(char)) return true;
    const through: Record<string, string> = { " ": glyphs.up, [glyphs.solid]: glyphs.cross, [glyphs.trackLeft]: glyphs.joinLeft, [glyphs.trackRight]: glyphs.joinRight };
    const drawn = through[char];
    if (drawn === undefined) return false;
    const line = this.lines.get(y) ?? [];
    while (line.length <= x) line.push({ char: " ", tone: undefined });
    line[x] = { char: drawn, tone: "done" };
    this.lines.set(y, line);
    return true;
  }

  place({ x, y, spans }: Placed): void {
    let at = x;
    for (const span of spans) {
      this.put(at, y, span.text, span.tone);
      at += columns(span.text);
    }
  }

  /** The lines as spans, each cut to `width` columns by metro-rules.ts's shownWidth. */
  rows(width: number): Span[][] {
    if (!Number.isSafeInteger(width)) return unsafe("the width");
    const rows: Span[][] = [];
    for (let y = 0; y <= this.last; y++) {
      const cells = this.lines.get(y) ?? [];
      const blank = (end: number) => end > 0 && cells[end - 1]!.char === " " && cells[end - 1]!.tone !== "selected";
      let natural = cells.length;
      while (blank(natural)) natural--;
      let shown = shownWidth(natural, width);
      while (blank(shown)) shown--;
      const spans: Span[] = [];
      for (const cell of cells.slice(0, shown)) {
        const previous = spans.at(-1);
        if (previous !== undefined && previous.tone === cell.tone) previous.text += cell.char;
        else spans.push(toned(cell.char, cell.tone));
      }
      rows.push(spans);
    }
    return rows;
  }
}

/**
 * Where each station stands with `perRow` stations a row: its row and its slot, in the order the run reaches them. On
 * a narrow map every station stands at column 0.
 */
function placeStations(count: number, perRow: number, narrow: boolean) {
  const rows: number[][] = [];
  const rowOf: number[] = [];
  const slotOf: number[] = [];
  let start = 0;
  while (start < count) {
    if (!Number.isSafeInteger(start)) return unsafe("a row's first station");
    const length = rowLength(start, count, perRow);
    const row: number[] = [];
    for (let slot = 0; slot < length; slot++) {
      rowOf.push(rows.length);
      slotOf.push(slot);
      row.push(start + slot);
    }
    rows.push(row);
    start += length;
  }
  const at = (station: number) => {
    const slot = slotOf[station]!;
    const row = rowOf[station]!;
    if (!Number.isSafeInteger(slot) || !Number.isSafeInteger(row)) return unsafe("a station's slot or row");
    return narrow ? 0 : column(slot, perRow, runsLeft(row));
  };
  return { rows, rowOf, slotOf, at };
}

const spanColumns = (spans: readonly Span[]) => spans.reduce((sum, span) => sum + columns(span.text), 0);

/**
 * The metro map (§5.5 of the /pdd-graph design): each milestone a station on one line that snakes down the map, each
 * move back a side track above its row or a stub above the station it left, and each loop a note under its station.
 * metro-rules.ts decides every position and room.
 */
export const metroRows: GraphRows = (content: GraphContent, width: number, style: RenderStyle) => {
  // A width that isn't a safe integer, such as NaN, Infinity or 2.5, draws nothing: the layout rules hold only for those.
  if (!Number.isSafeInteger(width)) return [];
  const glyphs = style.ascii ? ascii : unicode;
  const { stations, moves, tags } = readGroups(content.groups, glyphs, style);
  if (stations.length === 0) return [];
  const room = labelRoom(width);
  const longRoom = stubRoom(width);
  const selected = (item: ProgressItem) => item.key !== undefined && item.key === content.selected;

  // Each text in this style, and its width in Unicode and in ASCII, which the layout reads so both styles share it.
  const texts = (inStyle: RenderStyle) => {
    const own = inStyle.ascii ? ascii : unicode;
    const read = readGroups(content.groups, own, inStyle);
    const tagsCut = read.tags.map(tag => cutSpans(tag.bare, room, own));
    return {
      labels: read.stations.map(station => cut(station.label, room, own)),
      notes: read.stations.map(station => station.notes.map(note => toned(cut(note.text, room, own), note.tone))),
      bareTags: tagsCut,
      tagWhole: read.tags.map((tag, k) => tagsCut[k]!.length === tag.bare.length),
      moveTexts: read.moves.map(move => move.to === undefined
        ? cut(`+${move.item.folded} earlier`, longRoom, own)
        : cut(`${own.jump}to ${read.stations[move.to]!.label}${own.dot}${move.clock}`, longRoom, own)),
    };
  };
  const drawn = texts(style);
  const uni = style.ascii ? texts({ ascii: false }) : drawn;
  const asc = style.ascii ? drawn : texts({ ascii: true });
  const { labels, notes, bareTags } = drawn;
  const widest = (set: ReturnType<typeof texts>, station: number) => Math.max(1, columns(set.labels[station]!), ...set.notes[station]!.map(note => columns(note.text)));
  const tagReserve = (set: ReturnType<typeof texts>, k: number) => Math.max(spanColumns(set.bareTags[k]!), Math.min(room, columns(tags[k]!.name) + 4));
  const moveWidth = (k: number) => Math.max(columns(uni.moveTexts[k]!), columns(asc.moveTexts[k]!));

  const narrow = narrowMap(width);
  /**
   * The layout with `perRow` stations a row: each station's column, where each stub and fold starts, clear of the
   * lines that run down from the moves above it, and the turn.
   */
  const layoutFor = (perRow: number) => {
    const placed = placeStations(stations.length, perRow, narrow);
    const crosses = (move: Move) => move.to === undefined || placed.rowOf[move.from] !== placed.rowOf[move.to];
    const ends: number[] = [];
    for (const [station] of stations.entries()) {
      const x = placed.at(station);
      const unicodeWidth = widest(uni, station);
      const asciiWidth = widest(asc, station);
      if (!Number.isSafeInteger(x) || !Number.isSafeInteger(unicodeWidth) || !Number.isSafeInteger(asciiWidth)) return unsafe("a station's text");
      ends.push(sharedEnd(x, unicodeWidth, asciiWidth));
    }
    for (const [k, tag] of tags.entries()) {
      const x = placed.at(tag.station);
      const unicodeWidth = tagReserve(uni, k);
      const asciiWidth = tagReserve(asc, k);
      if (!Number.isSafeInteger(x) || !Number.isSafeInteger(unicodeWidth) || !Number.isSafeInteger(asciiWidth)) return unsafe("a stage tag");
      ends.push(sharedEnd(x, unicodeWidth, asciiWidth));
    }
    const starts: number[] = moves.map(move => placed.at(move.from));
    for (const row of placed.rows) {
      const legs: number[] = [];
      moves.forEach((move, k) => {
        if (!row.includes(move.from)) return;
        const x = placed.at(move.from);
        if (!crosses(move)) {
          legs.push(x, placed.at(move.to!));
          return;
        }
        const textWidth = moveWidth(k);
        let start = x;
        for (const leg of legs.filter(leg => leg !== x).sort((one, other) => one - other)) {
          if (!Number.isSafeInteger(start) || !Number.isSafeInteger(textWidth) || !Number.isSafeInteger(leg)) return unsafe("a stub's start");
          start = clearOfLeg(start, textWidth, leg);
        }
        starts[k] = start;
        const unicodeWidth = columns(uni.moveTexts[k]!);
        const asciiWidth = columns(asc.moveTexts[k]!);
        if (!Number.isSafeInteger(start) || !Number.isSafeInteger(unicodeWidth) || !Number.isSafeInteger(asciiWidth)) return unsafe("a stub's text");
        ends.push(sharedEnd(start, unicodeWidth, asciiWidth));
        if (move.to !== undefined) legs.push(x);
      });
    }
    const turn = turnColumn(ends);
    if (!Number.isSafeInteger(width)) return unsafe("the width");
    return { ...placed, crosses, starts, ends, fits: fitsWidth(turn, width) };
  };
  const fits: boolean[] = [];
  for (let j = 0; perRowChoice(j) > 0; j++) fits.push(layoutFor(perRowChoice(j)).fits);
  const perRow = stationsPerRow(fits);
  const { rows, at, slotOf, crosses, starts, ends } = layoutFor(perRow);
  const turn = turnColumn(ends);

  const canvas = new Canvas();
  const reached = (station: number) => stations[station]!.item.status !== "to-do";
  const lineTone = (station: number): Tone => reached(station) ? "done" : "muted";
  let y = 0;
  let previousLine = 0;
  for (const [r, row] of rows.entries()) {
    const leftward = runsLeft(r);
    if (r > 0) y++;
    const rowTags = tags.map((tag, k) => ({ tag, bare: bareTags[k]! })).filter(({ tag }) => row.includes(tag.station));
    if (rowTags.length > 0) {
      const xs = rowTags.map(({ tag }) => at(tag.station));
      for (const { tag, bare } of rowTags) {
        const x = at(tag.station);
        const nextTag = Math.min(turn, ...xs.filter(other => other > x));
        const k = tags.indexOf(tag);
        const bareWidth = Math.max(spanColumns(uni.bareTags[k]!), spanColumns(asc.bareTags[k]!));
        const countWidth = columns(tag.count.text);
        if (!Number.isSafeInteger(x) || !Number.isSafeInteger(bareWidth) || !Number.isSafeInteger(countWidth) || !Number.isSafeInteger(nextTag)) return unsafe("a stage tag");
        const withCount = uni.tagWhole[k]! && asc.tagWhole[k]! && tagShowsCount(x, bareWidth, countWidth, nextTag, turn);
        canvas.place({ x, y, spans: withCount ? [...bare, tag.count] : bare });
      }
      y++;
    }
    const downs: { x: number; from: number }[] = [];
    const textStarts = new Set<string>();
    moves.forEach((move, k) => {
      if (!row.includes(move.from)) return;
      const tone: Tone = selected(move.item) ? "selected" : "done";
      const x = at(move.from);
      const start = starts[k]!;
      if (move.to === undefined || crosses(move)) {
        textStarts.add(`${start},${y}`);
        if (start > x) canvas.put(x, y, `${move.to === undefined ? glyphs.solid : glyphs.trackLeft}${glyphs.solid.repeat(start - x - 2)}`, "done");
      }
      if (move.to === undefined) {
        canvas.put(start, y, drawn.moveTexts[k]!, selected(move.item) ? "selected" : "muted");
        y++;
        return;
      }
      if (crosses(move)) {
        canvas.put(start, y, drawn.moveTexts[k]!, tone);
        canvas.put(x, y + 1, glyphs.up, "done");
        downs.push({ x, from: y + 2 });
        y += 2;
        return;
      }
      const a = Math.min(x, at(move.to));
      const b = Math.max(x, at(move.to));
      const span = Math.abs(slotOf[move.from]! - slotOf[move.to]!);
      if (!Number.isSafeInteger(span)) return unsafe("a side track's span");
      const left = a + gap * trackLabelGap(span);
      const right = left + gap;
      const label = style.ascii ? ` <-${move.clock} ` : ` ${glyphs.jump}${move.clock} `;
      const labelWidth = columns(label);
      if (!Number.isSafeInteger(left) || !Number.isSafeInteger(right) || !Number.isSafeInteger(labelWidth)) return unsafe("a side track's label");
      const shown = trackLabelWidth(left, right, labelWidth);
      const spare = gap - 1 - shown;
      if (!Number.isSafeInteger(spare)) return unsafe("a side track's label");
      const labelStart = trackLabelStart(left, spare);
      canvas.put(a, y, `${glyphs.trackLeft}${glyphs.solid.repeat(labelStart - a - 1)}`, "done");
      canvas.put(labelStart, y, cut(label, shown, glyphs), tone);
      canvas.put(labelStart + shown, y, `${glyphs.solid.repeat(b - labelStart - shown)}${glyphs.trackRight}`, "done");
      canvas.put(at(move.to), y + 1, glyphs.down, "done");
      canvas.put(x, y + 1, glyphs.up, "done");
      downs.push({ x: a, from: y + 2 }, { x: b, from: y + 2 });
      y += 2;
    });
    for (const { x, from } of downs) {
      for (let below = from; below < y; below++) {
        if (canvas.down(x, below, glyphs)) continue;
        if (!textStarts.has(`${x},${below}`)) throw new Error(`metro map: a line down column ${x} runs into text on line ${below}`);
        break;
      }
    }
    const line = y;
    row.forEach((station, slot) => {
      const { item } = stations[station]!;
      const x = at(station);
      canvas.put(x, line, glyphs.marks[item.status], item.status);
      const next = row[slot + 1];
      if (next !== undefined) {
        const segment = (reached(next) ? glyphs.solid : glyphs.dotted).repeat(gap - 1);
        canvas.put(Math.min(x, at(next)) + 1, line, leftward ? `${glyphs.back}${segment.slice(1)}` : segment, lineTone(next));
      }
      canvas.put(x, line + 1, labels[station]!, selected(item) ? "selected" : labelTone[item.status]);
      notes[station]!.forEach((note, k) => canvas.put(x, line + 2 + k, note.text, note.tone));
    });
    const bottom = line + 1 + Math.max(...row.map(station => notes[station]!.length));
    if (r > 0 && !narrow) {
      const first = row[0]!;
      const tone = lineTone(first);
      const solid = reached(first);
      const along = solid ? glyphs.solid : glyphs.dotted;
      const down = solid ? glyphs.up : glyphs.upDotted;
      const edge = turnAt(r - 1, turn);
      if (edge === 0) canvas.put(edge, line, `${(solid ? glyphs.turnLeft : glyphs.turnLeftDotted)[1]}${glyphs.forth}`, tone);
      else canvas.put(at(first) + 1, line, `${leftward ? glyphs.back : along}${along.repeat(edge - at(first) - 2)}${(solid ? glyphs.turnRight : glyphs.turnRightDotted)[1]}`, tone);
      for (let between = previousLine + 1; between < line; between++) canvas.put(edge, between, down, tone);
    }
    if (r + 1 < rows.length && !narrow) {
      const last = row.at(-1)!;
      const next = rows[r + 1]![0]!;
      const tone = lineTone(next);
      const along = reached(next) ? glyphs.solid : glyphs.dotted;
      const edge = turnAt(r, turn);
      if (edge === 0) canvas.put(edge, line, `${(reached(next) ? glyphs.turnLeft : glyphs.turnLeftDotted)[0]}${along.repeat(at(last) - 1)}`, tone);
      else canvas.put(at(last) + 1, line, `${along.repeat(edge - at(last) - 1)}${(reached(next) ? glyphs.turnRight : glyphs.turnRightDotted)[0]}`, tone);
    }
    previousLine = line;
    y = bottom + 1;
  }
  return canvas.rows(width);
};
