import type { GraphContent, GraphRows } from "./graph-view.ts";
import { armColumn, arrowLength, boxLeft, boxRow, freeColumn, halfOf, jumpFill, keptChars, railColumn, shapeIndex, spineBand, spineColumn, stopsBeside, wideFits } from "./flow-rules.ts";
import { clockOf, milestoneShortNames, statusMark, type ProgressGroup, type ProgressItem, type RenderStyle, type Span, type StepStatus, type Tone } from "./render.ts";

/**
 * The flow chart of /pdd-graph: the plan's milestones as boxes on one vertical spine, read top to bottom. A step is a
 * box, `[ ✓ intent ]`, and a step that decides something is a question, `< ● reviewers? >`, whose answers are labelled
 * exits. Every jump back into the same box shares one return line on the left. Security has its repair loop on the
 * right and its two stops as dead ends. Below 57 columns there is no room for the return lines, and each jump is a
 * branch under its box that names where it went. flow-rules.ts decides where each part goes.
 */

/** The milestones that decide something, drawn as questions, and the answer that leads down the spine from each. */
const exits: Readonly<Record<number, string>> = { 2: "yes", 4: "yes", 6: "proven" };

/** The milestone with the repair loop and the two stops. */
const security = 6;

/**
 * The longest label the repair loop has while security testing stays within its ten tries, which sets where its arm
 * stands, so the arm doesn't move as repairs happen.
 */
const widestRepairs = " 9 repairs ";

interface Glyphs {
  solid: string; dotted: string; up: string; upDotted: string; topLeft: string; bottomLeft: string; tee: string;
  teeLeft: string; cross: string; topRight: string; bottomRight: string; right: string; left: string; back: string;
  dot: string; times: string; ellipsis: string; loop?: string;
}

const unicode: Glyphs = {
  solid: "─", dotted: "┄", up: "│", upDotted: "┊", topLeft: "┌", bottomLeft: "└", tee: "├", teeLeft: "┤", cross: "┼",
  topRight: "┐", bottomRight: "┘", right: "▶", left: "◀", back: "↩", dot: "·", times: "×", ellipsis: "…", loop: "⟲",
};

const ascii: Glyphs = {
  solid: "=", dotted: ".", up: "|", upDotted: ":", topLeft: "+", bottomLeft: "+", tee: "+", teeLeft: "+", cross: "+",
  topRight: "+", bottomRight: "+", right: ">", left: "<", back: "<-", dot: "-", times: "x", ellipsis: "...",
};

/**
 * Each milestone's shortest distinct name: the shortest start of its short name that starts no other, as `con` for the
 * contracts and `cod` for the code and its proof. A narrow branch ends in it, so branches to different boxes differ.
 */
const shortest: readonly string[] = milestoneShortNames.map(name => {
  let length = 1;
  while (milestoneShortNames.some(other => other !== name && other.startsWith(name.slice(0, length)))) length++;
  return name.slice(0, length);
});

/** The ASCII marks that take one column, for a row too narrow for `[x]`. */
const narrowMarks: Readonly<Record<StepStatus, string>> = { done: "x", now: "*", "to-do": "o", stopped: "!" };

/** A box of the chart: its milestone, the "+N earlier" fold after it, its jumps back, and the stage it starts. */
interface Box { item: ProgressItem; milestone: number; fold?: ProgressItem; jumps: ProgressItem[]; stage?: ProgressGroup }

/** Text placed at a column of a row. */
interface Piece { col: number; spans: Span[] }

const len = (spans: readonly Span[]) => spans.reduce((sum, span) => sum + [...span.text].length, 0);

/** The text of spans, joined. A rule takes its length as `[...textOf(spans)].length`, a length by how it is made. */
const textOf = (spans: readonly Span[]) => spans.map(piece => piece.text).join("");

/** Of texts, the first of the longest, or "" for none. */
const longest = (texts: readonly string[]) => texts.reduce((most, text) => [...text].length > [...most].length ? text : most, "");

/** The pieces of a row as spans, each at its column, with spaces between them. Pieces never overlap. */
function place(pieces: readonly Piece[]): Span[] {
  const row: Span[] = [];
  let at = 0;
  for (const piece of [...pieces].sort((a, b) => a.col - b.col)) {
    if (piece.col < at) throw new Error(`flow chart: two parts overlap at column ${piece.col}`);
    if (piece.col > at) row.push({ text: " ".repeat(piece.col - at) });
    row.push(...piece.spans);
    at = piece.col + len(piece.spans);
  }
  return merged(row);
}

/** Spans with neighbours of one tone joined, and none empty. */
function merged(spans: readonly Span[]): Span[] {
  const out: Span[] = [];
  for (const span of spans) {
    if (span.text === "") continue;
    const last = out.at(-1);
    if (last !== undefined && last.tone === span.tone) out[out.length - 1] = { ...last, text: last.text + span.text };
    else out.push({ ...span });
  }
  return out;
}

const span = (text: string, tone?: Tone): Span => tone === undefined ? { text } : { text, tone };

/**
 * A row cut to `width` columns, ending in an ellipsis when it is cut and there is room for one. A cut row keeps its
 * first character, a step's mark. When the cut leaves nothing of the selected label, what is left shows the selection.
 */
function cut(spans: readonly Span[], width: number, glyphs: Glyphs): Span[] {
  // A width that isn't a whole number of columns, or is below one, keeps nothing.
  if (!Number.isSafeInteger(width) || width < 1) return [];
  const total = [...textOf(spans)].length;
  const ellipsis = [...glyphs.ellipsis].length;
  const kept = keptChars(total, width, ellipsis);
  if (kept === total) return [...spans];
  const out: Span[] = [];
  let left = kept;
  let tone: Tone | undefined;
  for (const piece of spans) {
    const chars = [...piece.text];
    if (left <= 0) break;
    tone = piece.tone;
    out.push(span(chars.slice(0, left).join(""), piece.tone));
    left -= Math.min(left, chars.length);
  }
  if (width > ellipsis) out.push(span(glyphs.ellipsis, tone));
  const row = merged(out);
  while (row.length > 0 && row.at(-1)!.text.trimEnd() === "") row.pop();
  if (row.length > 0 && row.at(-1)!.text !== row.at(-1)!.text.trimEnd()) row[row.length - 1] = { ...row.at(-1)!, text: row.at(-1)!.text.trimEnd() };
  const lost = spans.some(piece => piece.tone === "selected") && !row.some(piece => piece.tone === "selected");
  if (lost && row.length > 0) row[row.length - 1] = { text: row.at(-1)!.text, tone: "selected" };
  return row;
}

/** The boxes of the chart in milestone order, each with the items progressGroups lists after it. */
function boxesOf(groups: readonly ProgressGroup[]): Box[] {
  const boxes: Box[] = [];
  for (const group of groups) {
    let first = true;
    for (const item of group.items) {
      if (item.milestone !== undefined) {
        boxes.push({ item, milestone: item.milestone, jumps: [], ...first ? { stage: group } : {} });
        first = false;
      } else if (item.folded !== undefined) boxes.at(-1)!.fold = item;
      else if (item.jump !== undefined) boxes.at(-1)!.jumps.push(item);
    }
  }
  return boxes;
}

/** What draws each part of the chart in the style's symbols and tones. */
class Painter {
  readonly g: Glyphs;
  readonly style: RenderStyle;
  readonly selected: string | undefined;
  constructor(style: RenderStyle, selected: string | undefined) {
    this.style = style;
    this.selected = selected;
    this.g = style.ascii ? ascii : unicode;
  }

  tone(item: ProgressItem, tone: Tone | undefined): Tone | undefined {
    return item.key !== undefined && item.key === this.selected ? "selected" : tone;
  }

  /** A stage's tag: its mark and name. With `oneColumn`, the mark takes one column in ASCII too. */
  stage(group: ProgressGroup, oneColumn = false): Span[] {
    const mark = oneColumn && this.style.ascii ? narrowMarks[group.status] : statusMark(group.status, this.style);
    return [span(mark, group.status), span(" "), span(group.label, "strong")];
  }

  box(box: Box): Span[] {
    const { item } = box;
    const question = exits[box.milestone] !== undefined;
    const bracket: Tone = item.status === "now" ? "now" : "muted";
    const name = item.status === "now" ? "strong" : item.status === "to-do" ? "muted" : undefined;
    return [
      span(question ? "< " : "[ ", bracket), span(statusMark(item.status, this.style), item.status), span(" "),
      span(`${milestoneShortNames[box.milestone]}${question ? "?" : ""}`, this.tone(item, name)), span(question ? " >" : " ]", bracket),
    ];
  }

  /**
   * A box without its brackets, as a narrow row shows it: its mark first, so a cut row keeps it. With `oneColumn`, the
   * mark takes one column in ASCII too, as on the metro line: x, *, o and !.
   */
  bareBox(box: Box, oneColumn: boolean): Span[] {
    const { item } = box;
    const question = exits[box.milestone] !== undefined;
    const name = item.status === "now" ? "strong" : item.status === "to-do" ? "muted" : undefined;
    const mark = oneColumn && this.style.ascii ? narrowMarks[item.status] : statusMark(item.status, this.style);
    return [span(mark, item.status), span(" "), span(`${milestoneShortNames[box.milestone]}${question ? "?" : ""}`, this.tone(item, name))];
  }

  /** The facts beside a box: its tries, and how often it was redone. */
  note(box: Box): Span[] {
    const { item } = box;
    const facts: Span[] = [];
    if (item.tries !== undefined) {
      const counting = item.status === "now";
      const words = counting && this.g.loop !== undefined && box.milestone !== security ? item.tries.replace(/^try /, `${this.g.loop} `) : item.tries;
      facts.push(span(words, counting ? "now" : "muted"));
    }
    if (item.redone !== undefined) facts.push(span(`redone ${this.g.times}${item.redone}`, "muted"));
    return facts.flatMap((fact, index) => index === 0 ? [fact] : [span(", ", "muted"), fact]);
  }

  /** The answer a jump back takes out of its box: no, from a question that can refuse, else an edit. */
  word(box: Box): string {
    return box.milestone === 2 || box.milestone === 4 ? "no" : "edit";
  }

  stamp(jump: ProgressItem): Span {
    const clock = clockOf(jump.jump!.at);
    return span(clock === "" ? this.g.back : `${this.g.back} ${clock}`, this.tone(jump, "done"));
  }

  /** A jump's time alone, or its arrow when the record has no time. */
  clock(jump: ProgressItem): Span {
    const clock = clockOf(jump.jump!.at);
    return span(clock === "" ? this.g.back : clock, this.tone(jump, "done"));
  }

  fold(fold: ProgressItem): Span {
    return span(`+${fold.folded} earlier`, this.tone(fold, "muted"));
  }

  repairs(box: Box): string {
    const repairs = box.item.repairs ?? 0;
    return repairs === 0 ? "repair" : `${repairs} repair${repairs === 1 ? "" : "s"}`;
  }

  /** Which stop the run ended in, when security testing stopped it. */
  stopped(box: Box): string | undefined {
    if (box.item.status !== "stopped") return undefined;
    return box.item.stop;
  }

  line(count: number, solid: boolean): string {
    return (solid ? this.g.solid : this.g.dotted).repeat(Math.max(0, count));
  }
}

/** Whether the run reached the box after `box`: the spine down to it is travelled. */
const reached = (boxes: readonly Box[], box: Box) => {
  const next = boxes[boxes.indexOf(box) + 1];
  return next !== undefined && next.item.status !== "to-do";
};

/** The answer the spine leads down from a box, after a space, or nothing. */
const exitWords = (box: Box) => exits[box.milestone] === undefined ? "" : ` ${exits[box.milestone]}`;

/** Where the chart with its return lines puts things in one style: the labels' column, the spine and the left stop. */
interface Geometry { free: number; axis: number; leftStop: number }

/** The return lines' targets, lowest first, and the last jump into each, counted in chart order. */
function returns(boxes: readonly Box[]) {
  const jumps = boxes.flatMap(box => box.jumps);
  const targets = [...new Set(jumps.map(jump => jump.jump!.to))].sort((a, b) => a - b);
  return { targets, lastInto: new Map(jumps.map((jump, index) => [jump.jump!.to, index])) };
}

const jumpLabel = (paint: Painter, box: Box, jump: ProgressItem): Span[] => [span(` ${paint.word(box)}: `, "done"), paint.stamp(jump), span(" ", "done")];
const foldLabel = (paint: Painter, fold: ProgressItem): Span[] => [span(" "), paint.fold(fold)];

/** Where the chart puts its labels' column and its spine at `width` in one style, or undefined for a width that isn't a safe integer. */
function geometry(boxes: readonly Box[], width: number, paint: Painter): Geometry | undefined {
  if (!Number.isSafeInteger(width)) return undefined;
  const isAscii = paint.style.ascii === true;
  const { targets } = returns(boxes);
  const free = freeColumn(targets.length, isAscii);
  const label = longest(boxes.flatMap(box => [...box.fold === undefined ? [] : [textOf(foldLabel(paint, box.fold))], ...box.jumps.map(jump => textOf(jumpLabel(paint, box, jump)))]));
  const half = halfOf([...longest(boxes.map(box => textOf(paint.box(box))))].length);
  const band = spineBand(width, isAscii);
  if (!Number.isSafeInteger(band)) return undefined;
  const axis = spineColumn(band, free, [...label].length, half);
  return { free, axis, leftStop: [...`blocked ${paint.g.dot} stop ${paint.g.left}${paint.g.dotted.repeat(3)}`].length };
}

/**
 * The chart with a return line for each box jumped back to, its labels from the column `free` and its spine at `axis`,
 * its stops side by side when `beside`; undefined for a column that isn't a safe integer.
 */
function wideRows(boxes: readonly Box[], paint: Painter, free: number, axis: number, beside: boolean): Span[][][] | undefined {
  if (!Number.isSafeInteger(free) || !Number.isSafeInteger(axis)) return undefined;
  const { g } = paint;
  const isAscii = paint.style.ascii === true;
  const { targets, lastInto } = returns(boxes);
  const rail = (target: number) => railColumn(targets.indexOf(target), isAscii);
  // The return lines that pass a row of a box's part, `drawn` jumps in: those into a box above, or into this one below
  // its own row, with a jump still to come.
  const passing = (milestone: number, drawn: number, own: boolean) =>
    targets.filter(target => (target < milestone || (own && target === milestone)) && lastInto.get(target)! >= drawn);
  const rails = (targetsShown: readonly number[]): Piece[] => targetsShown.map(target => ({ col: rail(target), spans: [span(g.up, "done")] }));
  let drawn = 0;
  const sections: Span[][][] = [];
  for (const [index, box] of boxes.entries()) {
    const rows: Piece[][] = [];
    const m = box.milestone;
    const shape = paint.box(box);
    const shapeLen = [...textOf(shape)].length;
    const left = boxLeft(axis, shapeLen, halfOf(shapeLen), free);
    const right = left + shapeLen;
    if (!Number.isSafeInteger(left) || !Number.isSafeInteger(right)) return undefined;
    const note = paint.note(box);
    const looped = (box.item.repairs ?? 0) > 0;
    const loopTone: Tone = looped ? "done" : "muted";
    const repairWords = ` ${paint.repairs(box)} `;
    const arm = m === security ? armColumn(axis, right, Math.max([...repairWords].length, [...widestRepairs].length)) : undefined;
    const armPiece = (): Piece[] => arm === undefined ? [] : [{ col: arm, spans: [span(looped ? g.up : g.upDotted, loopTone)] }];
    const head: Piece[] = [...rails(passing(m, drawn, false)), { col: left, spans: shape }];
    if (box.stage !== undefined) head.push({ col: 0, spans: paint.stage(box.stage) });
    if (targets.includes(m)) head.push({ col: rail(m), spans: [span(`${g.topLeft}${g.solid.repeat(arrowLength(railColumn(targets.indexOf(m), isAscii), left))}${g.right}`, "done")] });
    if (arm !== undefined) head.push({ col: right, spans: [span(`${g.left}${paint.line(arm - right - 1, looped)}${g.topRight}`, loopTone)] });
    if (note.length > 0) head.push({ col: (arm ?? right) + 2, spans: note });
    rows.push(head);
    if (box.fold !== undefined) rows.push([...rails(passing(m, drawn, true)), { col: free, spans: foldLabel(paint, box.fold) }, { col: axis, spans: [span(g.up, "done")] }, ...armPiece()]);
    for (const [k, jump] of box.jumps.entries()) {
      const target = jump.jump!.to;
      const others = passing(m, drawn, true).filter(other => other !== target);
      const crossing = new Set(others.filter(other => rail(other) > rail(target)).map(rail));
      let across = lastInto.get(target) === drawn ? g.bottomLeft : g.tee;
      for (let col = rail(target) + 1; col < free; col++) across += crossing.has(col) ? g.cross : g.solid;
      const label = jumpLabel(paint, box, jump);
      const end = index === boxes.length - 1 && k === box.jumps.length - 1 ? g.bottomRight : g.teeLeft;
      rows.push([
        ...rails(others.filter(other => rail(other) < rail(target))),
        { col: rail(target), spans: [span(across, "done")] },
        { col: free, spans: [...label, span(`${g.solid.repeat(jumpFill(axis, free, [...textOf(label)].length))}${end}`, "done")] },
        ...armPiece(),
      ]);
      drawn++;
    }
    if (arm !== undefined) {
      const passed = rails(passing(m, drawn, true));
      rows.push([...passed, { col: axis, spans: [span(`${g.tee}${paint.line(1, looped)}${repairWords}${paint.line(arm - axis - 2 - [...repairWords].length, looped)}${g.bottomRight}`, loopTone)] }]);
      const stop = paint.stopped(box);
      const stopTone = (outcome: string): Tone => stop === outcome ? "stopped" : "muted";
      const stopLine = (outcome: string, count: number) => paint.line(count, stop === outcome);
      const blocked = `blocked ${g.dot} stop`;
      const failed = `failed ${g.dot} stop`;
      if (beside) {
        const leftStop = [span(`${blocked} ${g.left}${stopLine("blocked", 3)}`, stopTone("blocked"))];
        rows.push([...passed, { col: axis - len(leftStop), spans: [...leftStop, span(g.cross, stop === undefined ? "muted" : "stopped"), span(`${stopLine("failed", 3)}${g.right} ${failed}`, stopTone("failed"))] }]);
      } else {
        for (const [outcome, words] of [["blocked", blocked], ["failed", failed]] as const) {
          rows.push([...passed, { col: axis, spans: [span(`${g.tee}${stopLine(outcome, 1)}${g.right} ${words}`, stopTone(outcome))] }]);
        }
      }
    }
    if (index < boxes.length - 1) {
      const travelled = reached(boxes, box);
      rows.push([...rails(passing(m, drawn, true)), { col: axis, spans: [span(`${travelled ? g.up : g.upDotted}${exitWords(box)}`, travelled ? "done" : "muted")] }]);
    }
    sections.push(rows.map(place));
  }
  return sections;
}

/**
 * The chart without return lines: each jump is a branch under its box that names the box it went back to. Each row is
 * its shapes, fullest first: a row too narrow for one drops what it can spare, so a box keeps its mark and a branch
 * its time and the box it went to, before the row is cut.
 */
function branchShapes(boxes: readonly Box[], paint: Painter): Span[][][][] {
  const { g } = paint;
  return boxes.map((box, index) => {
    const rows: Span[][][] = [];
    const last = index === boxes.length - 1;
    if (box.stage !== undefined) rows.push([paint.stage(box.stage), paint.stage(box.stage, true)]);
    rows.push([paint.box(box), paint.bareBox(box, false), paint.bareBox(box, true)]);
    const note = paint.note(box);
    if (note.length > 0) rows.push([note]);
    if (box.fold !== undefined) rows.push([[span(`${box.jumps.length === 0 && last ? g.bottomLeft : g.tee}${g.solid} `, "done"), paint.fold(box.fold)], [paint.fold(box.fold)]]);
    box.jumps.forEach((jump, k) => {
      const joint = last && k === box.jumps.length - 1 ? g.bottomLeft : g.tee;
      const target = milestoneShortNames[jump.jump!.to];
      rows.push([
        [span(`${joint}${g.solid} ${paint.word(box)} ${g.solid}${g.right} `, "done"), paint.stamp(jump), span(` to ${target}`, "done")],
        [span(`${joint}${g.solid} `, "done"), paint.stamp(jump), span(` to ${target}`, "done")],
        [span(`${joint} `, "done"), paint.stamp(jump), span(` ${target}`, "done")],
        [paint.stamp(jump), span(` ${target}`, "done")],
        [span(`${target} `, "done"), paint.clock(jump)],
        [span(`${shortest[jump.jump!.to]} `, "done"), paint.clock(jump)],
        [span(shortest[jump.jump!.to]!, paint.tone(jump, "done"))],
      ]);
    });
    if (box.milestone === security) {
      const looped = (box.item.repairs ?? 0) > 0;
      const loopTone: Tone = looped ? "done" : "muted";
      const repairs = paint.repairs(box);
      rows.push([
        [span(`${g.tee}${paint.line(1, looped)} ${repairs} ${paint.line(1, looped)}${g.right} try again`, loopTone)],
        [span(`${g.tee} ${repairs}: try again`, loopTone)],
        [span(`${repairs}: try again`, loopTone)],
        [span(`${repairs}: retry`, loopTone)],
      ]);
      const stop = paint.stopped(box);
      // The exit the run stopped in is solid where the row has room for its line, and leads with the stopped mark where
      // it hasn't, so it never rests on colour alone.
      for (const outcome of ["blocked", "failed"]) {
        const taken = stop === outcome;
        const tone: Tone = taken ? "stopped" : "muted";
        const mark = (oneColumn: boolean) => taken ? `${oneColumn && paint.style.ascii ? narrowMarks.stopped : statusMark("stopped", paint.style)} ` : "";
        rows.push([
          [span(`${g.tee}${paint.line(1, taken)} ${outcome} ${paint.line(1, taken)}${g.right} stop`, tone)],
          [span(`${g.tee} ${mark(false)}${outcome}: stop`, tone)],
          [span(`${mark(false)}${outcome}: stop`, tone)],
          [span(`${mark(true)}${outcome}: stop`, tone)],
        ]);
      }
    }
    if (!last) {
      const travelled = reached(boxes, box);
      rows.push([[span(`${travelled ? g.up : g.upDotted}${exitWords(box)}`, travelled ? "done" : "muted")]]);
    }
    return rows.map(shapes => shapes.map(merged));
  });
}

/**
 * The flow chart's rows for a plan's groups, each within `width` columns: with a return line on the left for each box
 * jumped back to when the width has room, else with each jump as a named branch under its box. Every choice between
 * layouts weighs the rows in both styles, so ASCII changes only the symbols.
 */
export const flowRows: GraphRows = (content: GraphContent, width: number, style: RenderStyle): Span[][] => {
  // A width that isn't a whole number of columns, or is below one, draws nothing.
  if (!Number.isSafeInteger(width) || width < 1) return [];
  const boxes = boxesOf(content.groups);
  if (boxes.length === 0) return [];
  const shown = new Painter({ ...style, ascii: false }, content.selected);
  const plain = new Painter({ ...style, ascii: true }, content.selected);
  const chosen = style.ascii === true ? plain : shown;
  const [unicodeAt, asciiAt] = [geometry(boxes, width, shown), geometry(boxes, width, plain)];
  if (unicodeAt === undefined || asciiAt === undefined) return [];
  if (!Number.isSafeInteger(unicodeAt.axis) || !Number.isSafeInteger(unicodeAt.free) || !Number.isSafeInteger(unicodeAt.leftStop)
    || !Number.isSafeInteger(asciiAt.axis) || !Number.isSafeInteger(asciiAt.free) || !Number.isSafeInteger(asciiAt.leftStop)) return [];
  const beside = stopsBeside(width, unicodeAt.axis, unicodeAt.free, unicodeAt.leftStop, asciiAt.axis, asciiAt.free, asciiAt.leftStop);
  const [unicodeWide, asciiWide] = [wideRows(boxes, shown, unicodeAt.free, unicodeAt.axis, beside), wideRows(boxes, plain, asciiAt.free, asciiAt.axis, beside)];
  if (unicodeWide === undefined || asciiWide === undefined) return [];
  const wide = wideFits(width, unicodeWide.flat().map(len), asciiWide.flat().map(len));
  let sections: Span[][][];
  if (wide) sections = style.ascii === true ? asciiWide : unicodeWide;
  else {
    const asciiShapes = branchShapes(boxes, plain);
    const shapes = style.ascii === true ? asciiShapes : branchShapes(boxes, shown);
    sections = [];
    for (const [b, section] of shapes.entries()) {
      const cutRows: Span[][] = [];
      for (const [r, row] of section.entries()) {
        const k = shapeIndex(width, row.map(len), asciiShapes[b]![r]!.map(len));
        cutRows.push(cut(row[k]!, width, chosen.g));
      }
      sections.push(cutRows);
    }
  }
  // The row each box goes on, from the rows each part of the chart takes: the box leads its part, after its stage tag
  // when the jumps are branches.
  const heights = sections.map(section => section.length);
  const rows: Span[][] = [];
  for (const [index, section] of sections.entries()) {
    const lead = !wide && boxes[index]!.stage !== undefined ? 1 : 0;
    const start = boxRow(heights, index, lead) - lead;
    section.forEach((row, k) => { rows[start + k] = row; });
  }
  return rows;
};
