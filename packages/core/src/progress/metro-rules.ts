/**
 * The metro map's layout rules, on plain numbers, proven with LemmaScript: how many stations a row holds, which way
 * each row runs, the column of each station, where the line turns, how much room a label, note, tag or stub has, and
 * where a side track's label sits. metro.ts draws the map and asks these rules for every one of those decisions.
 *
 * The contracts of the rules that metro-rules.test.ts proves through name only their parameters and numbers, since
 * lsc carries no constant of this file into another file's Lean: 12 is the gap and 2 the margin.
 */

/** The columns from one station to the next on a row. A label or a note may use all of them but one. */
export const gap = 12;

/** The columns left of a row's first station, which hold the turn at the left edge. */
export const margin = 2;

/** How many choices of stations a row there are: 8, 6, 5, 4, 3, 2 and 1. */
export const perRowChoices = 7;

/**
 * Choice `j` of how many stations a row holds, most first: 8, then 6, 5, 4, 3, 2 and 1. Seven is never a choice,
 * since it would leave one station alone on a second row.
 */
//@ pure
export function perRowChoice(j: number): number {
  //@ type j nat
  //@ ensures \result === perRowChoice(j)
  if (j === 0) return 8;
  if (j < perRowChoices) return 7 - j;
  return 1;
}

/**
 * How many stations each row holds: the first choice, most first, whose rows fit the width. `fits[j]` says whether
 * the map fits with choice `j`. When none fits, each row holds one station.
 */
export function stationsPerRow(fits: boolean[]): number {
  //@ requires fits.length <= perRowChoices
  //@ type j nat
  //@ type at nat
  // The map puts as many stations on a row as fit
  //@ ensures \result >= 1 && \result <= 8 && \result !== 7
  //@ ensures forall(i: nat, i < fits.length && perRowChoice(i) > \result ==> !fits[i])
  //@ ensures \result === 1 || exists(i: nat, i < fits.length && fits[i] && perRowChoice(i) === \result)
  let chosen = 1;
  let found = false;
  //@ ghost let at = 0
  let j = 0;
  while (j < fits.length) {
    //@ invariant j <= fits.length
    //@ invariant chosen >= 1 && chosen <= 8 && chosen !== 7
    //@ invariant !found ==> (chosen === 1 && forall(i: nat, i < j ==> !fits[i]))
    //@ invariant found ==> (at < j && fits[at] && perRowChoice(at) === chosen && forall(i: nat, i < at ==> !fits[i]))
    //@ decreases fits.length - j
    if (!found && fits[j]!) {
      chosen = perRowChoice(j);
      //@ ghost at = j
      found = true;
    }
    j = j + 1;
  }
  return chosen;
}

/**
 * How many stations the row starting at station `start` holds, of `count` stations, with `perRow` a row: a full row,
 * or the stations left. The next row starts right after it.
 */
export function rowLength(start: number, count: number, perRow: number): number {
  //@ requires start >= 0 && start < count && perRow >= 1
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result >= 1 && \result <= perRow
  //@ ensures start + \result <= count
  //@ ensures \result === perRow || start + \result === count
  return count - start < perRow ? count - start : perRow;
}

/** Whether row `row` runs right to left: every second row does, so the line snakes down the map. */
export function runsLeft(row: number): boolean {
  //@ requires row >= 0
  // Rows alternate: the first runs left to right, the next right to left
  //@ ensures \result <==> row % 2 === 1
  return row % 2 === 1;
}

/**
 * The column of a row's station `slot`, counted in the order the run reaches them: from the left on a row that runs
 * left to right, and from the right on a row that runs right to left.
 */
export function column(slot: number, perRow: number, leftward: boolean): number {
  //@ requires slot >= 0 && slot < perRow
  // Each station's column follows the way its row runs
  //@ ensures \result === (leftward ? 2 + 12 * (perRow - 1 - slot) : 2 + 12 * slot)
  //@ ensures \result >= 2 && \result <= 2 + 12 * (perRow - 1)
  // No two labels, notes or tags of one row overlap: stations stand a gap apart
  //@ ensures forall(k, k >= 0 && k < perRow && k !== slot ==> (leftward ? 2 + 12 * (perRow - 1 - k) : 2 + 12 * k) >= \result + 12 || (leftward ? 2 + 12 * (perRow - 1 - k) : 2 + 12 * k) + 12 <= \result)
  return leftward ? margin + gap * (perRow - 1 - slot) : margin + gap * slot;
}

/**
 * Whether a map at `width` columns is too narrow for one station a row with its margin and turns: it then stands each
 * station at column 0 and draws no turns, so every station's mark stays in a visible column.
 */
export function narrowMap(width: number): boolean {
  // At the narrowest widths every station's mark stays visible
  //@ ensures \result <==> width < 5
  return width < margin + 3;
}

/**
 * How many columns a station's label, note or stage tag may use at a width: a column less than the gap, so it ends
 * before the next station, and little enough that one station a row still fits. A narrow map gives the whole width.
 */
export function labelRoom(width: number): number {
  // A label, note or tag ends before the next station, and one station a row still fits
  //@ ensures \result === (width >= 15 ? 11 : (width >= 5 ? width - 4 : (width > 0 ? width : 0)))
  //@ ensures \result >= 0 && \result <= 11
  //@ ensures width >= 5 ==> \result + 4 <= width
  //@ ensures width >= 1 ==> \result >= 1
  if (width - margin - 2 >= gap - 1) return gap - 1;
  if (width >= margin + 3) return width - margin - 2;
  return width > 0 ? width : 0;
}

/**
 * How many columns a stub or a "+N earlier" fold may use at a width. Each sits on a line of its own above its station,
 * so it may pass the next station, but one station a row still fits. A narrow map gives the whole width.
 */
export function stubRoom(width: number): number {
  // A stub ends before the turn when one station a row fits
  //@ ensures \result === (width >= 5 ? width - 4 : (width > 0 ? width : 0))
  //@ ensures width >= 5 ==> \result + 4 <= width
  //@ ensures width >= 1 ==> \result >= 1
  if (width >= margin + 3) return width - margin - 2;
  return width > 0 ? width : 0;
}

/** The widest of the first `n` text ends: the column just after the last character of the widest text. */
//@ pure
export function widestEnd(ends: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  if (n === 0 || n > ends.length) return margin;
  const before = widestEnd(ends, n - 1);
  return ends[n - 1]! > before ? ends[n - 1]! : before;
}

/**
 * The column where the line turns between rows, given where each label, note, tag and stub of the map ends: one
 * blank column past the widest of them.
 */
export function turnColumn(ends: number[]): number {
  //@ type k nat
  // Each turn sits past every row's widest text
  //@ ensures forall(i: nat, i < ends.length ==> ends[i] < \result)
  //@ ensures \result === widestEnd(ends, ends.length) + 1
  let widest = margin;
  let k = 0;
  while (k < ends.length) {
    //@ invariant k <= ends.length
    //@ invariant widest === widestEnd(ends, k)
    //@ invariant forall(i: nat, i < k ==> ends[i] <= widest)
    //@ decreases ends.length - k
    if (ends[k]! > widest) widest = ends[k]!;
    k = k + 1;
  }
  return widest + 1;
}

/** Whether a map whose line turns at column `turn` fits `width` columns: the turn is the widest thing on any row. */
export function fitsWidth(turn: number, width: number): boolean {
  // No row is wider than the width
  //@ ensures \result <==> turn + 1 <= width
  return turn + 1 <= width;
}

/** The column of the turn after row `row`: at the right edge after a row that runs left to right, else at the left. */
export function turnAt(row: number, turn: number): number {
  //@ requires row >= 0
  // The line turns down at the end of each row, where the row's run ends
  //@ ensures row % 2 === 0 ==> \result === turn
  //@ ensures row % 2 === 1 ==> \result === 0
  return row % 2 === 1 ? 0 : turn;
}

/**
 * Whether a stage tag at column `x`, `bare` columns wide, also shows its count, `count` columns wide: only when the
 * whole tag still ends a blank column before the next tag on its row and before the turn.
 */
export function tagShowsCount(x: number, bare: number, count: number, nextTag: number, turn: number): boolean {
  // No two tags overlap, and none reaches the turn
  //@ ensures \result <==> (x + bare + count < nextTag && x + bare + count < turn)
  return x + bare + count < nextTag && x + bare + count < turn;
}

/**
 * Which gap of a side track `span` gaps long holds its label, counted from its left corner: the middle one. Every
 * line that runs down from the track or from a track above it runs down a station's column, never through a gap, so
 * no line crosses the label.
 */
export function trackLabelGap(span: number): number {
  //@ requires span >= 1
  // A side track's label sits in one gap between two stations, so no line down to a station crosses it
  //@ ensures \result >= 0 && \result + 1 <= span
  //@ ensures \result <= span - 1 - \result && span - 1 - \result <= \result + 1
  return Math.floor((span - 1) / 2);
}

/** How many columns of a side track's label show between its corners at columns `a` and `b`. */
export function trackLabelWidth(a: number, b: number, label: number): number {
  //@ requires a < b && label >= 0
  // A side track's label stays between its two corners
  //@ ensures \result >= 0 && \result <= label && \result <= b - a - 1
  //@ ensures \result === label || \result === b - a - 1
  return label < b - a - 1 ? label : b - a - 1;
}

/**
 * The column where a side track's label starts, centred between its corners: `a` is the left corner's column and
 * `spare` the columns between the corners that the label leaves empty.
 */
export function trackLabelStart(a: number, spare: number): number {
  //@ requires spare >= 0
  // A side track's label stays between its corners, centred, with at most one column more on its right than on its left
  //@ ensures \result > a && \result - a - 1 <= spare
  //@ ensures (\result - a - 1) <= spare - (\result - a - 1) && spare - (\result - a - 1) <= (\result - a - 1) + 1
  return a + 1 + Math.floor(spare / 2);
}

/**
 * How many characters of a text `length` characters long are kept in `room` columns: all of them when they fit, else
 * one less than the room, to leave a column for the ellipsis.
 */
export function cutKeep(length: number, room: number): number {
  //@ requires length >= 0
  // A cut text and its ellipsis stay within their room
  //@ ensures length <= room ==> \result === length
  //@ ensures length > room ==> \result === (room > 1 ? room - 1 : 0)
  //@ ensures \result >= 0 && \result <= length
  if (length <= room) return length;
  return room > 1 ? room - 1 : 0;
}

/** How many columns of a drawn row `natural` columns wide are shown at a width: all of them, unless the width is less. */
export function shownWidth(natural: number, width: number): number {
  //@ requires natural >= 0
  // No row is wider than the width
  //@ ensures natural <= width ==> \result === natural
  //@ ensures natural > width ==> \result === (width > 0 ? width : 0)
  //@ ensures \result >= 0 && \result <= natural && (width >= 0 ==> \result <= width)
  if (natural <= width) return natural;
  return width > 0 ? width : 0;
}

// The proof tests of stationsPerRow and turnColumn live here: their contracts name perRowChoice and widestEnd, which
// lsc carries only within this file. metro-rules.test.ts holds the others.

// pdd_spot: All eight stations share one row when eight fit.
//@ ensures \result === 8
export function spotEightFit(): number {
  const fits = [true, true, true, true, true, true, true];
  return stationsPerRow(fits);
}

// pdd_spot: When eight don't fit but six do, each row holds six, since seven is never a choice.
//@ ensures \result === 6
export function spotSevenSkipped(): number {
  const fits = [false, true, true, true, true, true, true];
  return stationsPerRow(fits);
}

// pdd_spot: When only four or fewer fit, each row holds four.
//@ ensures \result === 4
export function spotFourFit(): number {
  const fits = [false, false, false, true, true, true, true];
  return stationsPerRow(fits);
}

// pdd_spot: When nothing fits, each row holds one station.
//@ ensures \result === 1
export function spotNothingFits(): number {
  const fits = [false, false, false, false, false, false, false];
  return stationsPerRow(fits);
}

// pdd_spot: The line turns one blank column past the widest text.
//@ ensures \result === 47
export function spotTurnPastWidest(): number {
  const ends = [10, 46, 35, 22];
  return turnColumn(ends);
}
