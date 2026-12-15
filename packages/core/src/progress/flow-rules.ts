/**
 * Where the flow chart of /pdd-graph puts things, on plain numbers, proven with LemmaScript: the spine's column, each
 * box's column, the return lines on the left, the labels between them and the spine, the security loop on the right,
 * which row each box goes on, and when the chart keeps its return lines or lists each jump as a branch instead.
 * flow.ts draws the chart and calls these rules for each of those decisions. Columns count from 0 at the left.
 */

/** How wide a stage tag is at most: its mark, a space and the stage's name, as `● Prove`, or `[>] Prove` in ASCII. */
//@ pure
export function tagWidth(ascii: boolean): number {
  return ascii ? 9 : 7;
}

/** The narrowest width at which the chart keeps its return lines: below it, each jump is a branch under its box. */
//@ pure
export function wideFrom(ascii: boolean): number {
  // Note: a call is the width itself, which wideFits's proof uses.
  //@ ensures \result === (ascii ? 59 : 57)
  return ascii ? 59 : 57;
}

/** The column the spine stands at for a width: further right from 70 columns, where the two stops fit side by side. */
//@ pure
export function spineBand(width: number, ascii: boolean): number {
  return (width >= 70 ? 33 : 29) + (ascii ? 2 : 0);
}

/** Half a length, rounded down. */
//@ pure
export function halfOf(len: number): number {
  //@ type len nat
  //@ decreases len
  if (len <= 1) return 0;
  return 1 + halfOf(len - 2);
}

/** The column of the return line with rank `rank`, counted from the left: one column apart, right of the stage tags. */
//@ pure
export function railColumn(rank: number, ascii: boolean): number {
  return tagWidth(ascii) + 1 + 2 * rank;
}

/** The first column right of the stage tags and of `rails` return lines, where the labels of the jumps start. */
//@ pure
export function freeColumn(rails: number, ascii: boolean): number {
  return tagWidth(ascii) + 1 + 2 * rails;
}

/**
 * The column of the spine: its column for the width, or further right when the jumps' labels, `labelLen` long at most,
 * or the boxes, `half` wide on each side at most, need the room between the return lines and the spine.
 */
export function spineColumn(width: number, ascii: boolean, rails: number, labelLen: number, half: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= freeColumn(rails, ascii) + labelLen + 1
  //@ ensures \result >= freeColumn(rails, ascii) + half
  // Note: the spine stays at its column for the width unless the labels or boxes need it further right.
  //@ ensures \result >= spineBand(width, ascii)
  //@ ensures \result === spineBand(width, ascii) || \result === freeColumn(rails, ascii) + labelLen + 1 || \result === freeColumn(rails, ascii) + half
  const free = freeColumn(rails, ascii);
  const band = spineBand(width, ascii);
  const byLabel = free + labelLen + 1;
  const byBox = free + half;
  const most = byLabel >= byBox ? byLabel : byBox;
  return most >= band ? most : band;
}

/** The column a box `len` long starts at: centred on the spine at `axis`, and never left of `free`. */
export function boxLeft(axis: number, len: number, free: number): number {
  //@ type len nat
  // No two labels or lines overlap
  //@ ensures \result >= free
  // Note: each box is centred on the spine when there is room, as `axis - halfOf(len)`.
  //@ ensures \result === (axis - halfOf(len) >= free ? axis - halfOf(len) : free)
  //@ ensures \result === free || (2 * (axis - \result) <= len && len <= 2 * (axis - \result) + 1)
  const left = axis - halfOf(len);
  return left >= free ? left : free;
}

/** How many line characters the arrow from the return line at `rail` into the box starting at `left` has. */
export function arrowLength(rail: number, left: number): number {
  //@ requires left >= rail + 2
  // Each return line ends at the box its jumps went back to
  //@ ensures rail + 1 + \result + 1 === left
  //@ ensures \result >= 0
  return left - rail - 2;
}

/** How many line characters follow a jump's label, `labelLen` long from `free`, before the line meets the spine. */
export function jumpFill(axis: number, free: number, labelLen: number): number {
  //@ requires axis >= free + labelLen + 1
  // No two labels or lines overlap
  //@ ensures free + labelLen + \result === axis
  //@ ensures \result >= 1
  return axis - free - labelLen;
}

/** The column of the security loop's arm, right of the security box ending before `right` and of its repair label. */
export function armColumn(axis: number, right: number, repairLen: number): number {
  // No two labels or lines overlap
  //@ ensures \result >= right + 3
  //@ ensures \result >= axis + repairLen + 3
  // Note: the arm is as close as both allow.
  //@ ensures \result === right + 3 || \result === axis + repairLen + 3
  const byBox = right + 3;
  const byLabel = axis + repairLen + 3;
  return byBox >= byLabel ? byBox : byLabel;
}

/** Whether blocked and failed stand side by side, the one `leftLen` long left of the spine; else one under the other. */
export function stopsBeside(width: number, axis: number, free: number, leftLen: number): boolean {
  // No two labels or lines overlap
  //@ ensures \result ==> axis - leftLen >= free + 1
  // Note: side by side from 70 columns, whenever they clear the return lines.
  //@ ensures \result <==> (width >= 70 && axis - leftLen >= free + 1)
  return width >= 70 && axis - leftLen >= free + 1;
}

/** Whether the chart with its return lines fits, its rows `lengths` long: else each jump is a branch under its box. */
export function wideFits(width: number, ascii: boolean, lengths: number[]): boolean {
  //@ type k nat
  // No row is wider than the width
  //@ ensures \result ==> forall(j: nat, j < lengths.length ==> lengths[j] <= width)
  // Note: the return lines need the width the chart starts them at, and are kept whenever every row fits.
  //@ ensures \result ==> width >= wideFrom(ascii)
  //@ ensures (width >= wideFrom(ascii) && forall(j: nat, j < lengths.length ==> lengths[j] <= width)) ==> \result
  let fits = width >= wideFrom(ascii);
  let k = 0;
  while (k < lengths.length) {
    //@ invariant k <= lengths.length
    //@ invariant fits <==> (width >= wideFrom(ascii) && forall(j: nat, j < k ==> lengths[j] <= width))
    //@ decreases lengths.length - k
    if (lengths[k]! > width) fits = false;
    k = k + 1;
  }
  return fits;
}

/** How many characters of a text `len` long a row keeps in `room`: all, or as many as leave room for the ellipsis. */
export function keptChars(len: number, room: number, ellipsis: number): number {
  //@ requires len >= 0 && room >= 0 && ellipsis >= 1
  // No row is wider than the width
  //@ ensures \result + (len > room && room > ellipsis ? ellipsis : 0) <= room
  //@ ensures \result >= 0
  // Note: the text is cut only when it doesn't fit, and ends in the ellipsis when there is room for one.
  //@ ensures len <= room ==> \result === len
  //@ ensures len > room && room > ellipsis ==> \result === room - ellipsis
  //@ ensures len > room && room <= ellipsis ==> \result === room
  if (len <= room) return len;
  if (room > ellipsis) return room - ellipsis;
  return room;
}

/** How many rows the first `n` boxes' parts of the chart take, each part `heights[k]` rows. */
//@ pure
export function rowsBefore(heights: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  if (n === 0 || n > heights.length) return 0;
  return rowsBefore(heights, n - 1) + heights[n - 1]!;
}

/** The row of box `i`, `lead` rows into its part of the chart, each box's part `heights[k]` rows. */
export function boxRow(heights: number[], i: number, lead: number): number {
  //@ type i nat
  //@ type k nat
  //@ requires i < heights.length && lead >= 0 && lead < heights[i]
  // Reading top to bottom visits the boxes in milestone order, none dropped or repeated
  //@ ensures rowsBefore(heights, i) <= \result && \result < rowsBefore(heights, i + 1)
  // Note: the row itself.
  //@ ensures \result === rowsBefore(heights, i) + lead
  let row = 0;
  let k = 0;
  while (k < i) {
    //@ invariant k <= i
    //@ invariant row === rowsBefore(heights, k)
    //@ decreases i - k
    row = row + heights[k]!;
    k = k + 1;
  }
  return row + lead;
}

// The proof tests of these rules live here: their contracts name the helpers above, which lsc carries only within this file.

// pdd_spot: At 84 columns, the spine of a chart with one return line stands at column 33.
//@ ensures \result === 33
export function spotSpineAt84(): number {
  return spineColumn(84, false, 1, 15, 8);
}

// pdd_spot: Below 70 columns, the spine moves in to column 29.
//@ ensures \result === 29
export function spotSpineAt64(): number {
  return spineColumn(64, false, 1, 13, 8);
}

// pdd_spot: Four return lines push the spine right of their labels, to column 32 at 64 columns.
//@ ensures \result === 32
export function spotSpinePushedByRails(): number {
  return spineColumn(64, false, 4, 15, 8);
}

// pdd_spot: In ASCII, the third return line stands at column 14.
//@ ensures \result === 14
export function spotThirdRailAscii(): number {
  return railColumn(2, true);
}

// pdd_spot: The contracts box, 15 long, starts at column 22 on a spine at column 29.
//@ ensures \result === 22
export function spotContractsBox(): number {
  return boxLeft(29, 15, 10);
}

// pdd_spot: The arrow from the return line at column 8 into a box at column 22 has 12 line characters.
//@ ensures \result === 12
export function spotArrowIntoContracts(): number {
  return arrowLength(8, 22);
}

// pdd_spot: The security loop's arm stands at column 47 when it says "2 repairs" on a spine at column 33.
//@ ensures \result === 47
export function spotRepairArm(): number {
  return armColumn(33, 41, 11);
}

// pdd_spot: At 69 columns, blocked and failed stand one under the other.
//@ ensures \result === false
export function spotStopsStackedAt69(): boolean {
  return stopsBeside(69, 33, 10, 18);
}

// pdd_spot: At 56 columns, the chart lists each jump as a branch, even when its rows would fit.
//@ ensures \result === false
export function spotBranchesAt56(): boolean {
  const lengths = [56, 40];
  return wideFits(56, false, lengths);
}

// pdd_spot: At 57 columns, the chart keeps its return lines when every row fits.
//@ ensures \result === true
export function spotReturnLinesAt57(): boolean {
  const lengths = [56, 57, 12];
  return wideFits(57, false, lengths);
}

// pdd_spot: A label 20 long in 10 columns keeps 9 characters and its ellipsis.
//@ ensures \result === 9
export function spotCutLabel(): number {
  return keptChars(20, 10, 1);
}

// pdd_spot: The third box, a row into its part, is on row 6 when the parts before it take 3 and 2 rows.
//@ ensures \result === 6
export function spotThirdBoxRow(): number {
  const heights = [3, 2, 4];
  return boxRow(heights, 2, 1);
}
