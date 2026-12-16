/**
 * The facts both views of a plan's progress draw, on plain values, proven with LemmaScript: each milestone's status,
 * the moves back the plan's history recorded, how often each milestone was redone, which moves back a milestone shows
 * and which it folds, and how many repairs the current round of security testing made. The checklist and the graph
 * (/pdd-status and /pdd-graph) read these same facts, so the two views can't disagree. A history is given as the
 * milestone of each recorded step, in order (step-rules.ts's milestoneOf), whether the move into each step from the one
 * before it is one step-rules.ts's transitionRefusal allows, and whether each step was a repair.
 */

/** A milestone's status, in the words the checklist uses. */
export type MilestoneStatus = "done" | "now" | "to-do" | "stopped";

/** How many moves back from one milestone are shown before the older ones fold into one "+N earlier" item. */
export const shownJumps = 3;

/**
 * The status of milestone `index` when the plan is on milestone `at` (-1 before its first step): `finished` says the
 * plan's step finishes that milestone, and `stopped` that the step is blocked or failed.
 */
export function milestoneStatus(index: number, at: number, finished: boolean, stopped: boolean): MilestoneStatus {
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures \result === "done" <==> (index < at || (index === at && finished))
  //@ ensures \result === "to-do" <==> index > at
  //@ ensures \result === "stopped" <==> (index === at && !finished && stopped)
  //@ ensures \result === "now" <==> (index === at && !finished && !stopped)
  if (index < at) return "done";
  if (index > at) return "to-do";
  if (finished) return "done";
  return stopped ? "stopped" : "now";
}

/**
 * Whether entry `k` of a history moved the plan back: the move into it is an allowed one, and it is at an earlier
 * milestone than the entry before it.
 */
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
  return k >= 1 && k < ms.length && k < legal.length && legal[k]! && ms[k]! < ms[k - 1]!;
}

/** How many of the first `n` entries of a history are moves back into milestone `m`. */
//@ pure
export function jumpsInto(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsInto(ms, legal, m, n - 1) + (isJump(ms, legal, n - 1) && ms[n - 1]! === m ? 1 : 0);
}

/** How many of the first `n` entries of a history are moves back out of milestone `m`. */
//@ pure
export function jumpsOutOf(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsOutOf(ms, legal, m, n - 1) + (n >= 2 && isJump(ms, legal, n - 1) && ms[n - 2]! === m ? 1 : 0);
}

/** How many times milestone `m` was redone: how many moves back the history records into it. */
export function redoneCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // A milestone counts once as redone for each move back into it that the history records
  //@ ensures \result === jumpsInto(ms, legal, m, ms.length)
  let count = 0;
  let k = 0;
  while (k < ms.length) {
    //@ invariant k <= ms.length
    //@ invariant count === jumpsInto(ms, legal, m, k)
    //@ decreases ms.length - k
    if (k >= 1 && legal[k]! && ms[k]! < ms[k - 1]! && ms[k]! === m) count = count + 1;
    k = k + 1;
  }
  return count;
}

/** How many moves back out of milestone `m` the history records. */
export function leftCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // Note: a call is the count itself, which foldStart's proof uses.
  //@ ensures \result === jumpsOutOf(ms, legal, m, ms.length)
  let count = 0;
  let k = 0;
  while (k < ms.length) {
    //@ invariant k <= ms.length
    //@ invariant count === jumpsOutOf(ms, legal, m, k)
    //@ decreases ms.length - k
    if (k >= 1 && legal[k]! && ms[k]! < ms[k - 1]! && ms[k - 1]! === m) count = count + 1;
    k = k + 1;
  }
  return count;
}

/**
 * The first entry of a history whose move back out of milestone `m` is shown: the moves back out of `m` from this entry
 * on are shown, and those before it fold into one "+N earlier" item.
 */
export function foldStart(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  //@ type start nat
  //@ type \result nat
  // A milestone shows its three most recent moves back and folds every older one
  //@ ensures \result <= ms.length
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) - jumpsOutOf(ms, legal, m, \result) === (jumpsOutOf(ms, legal, m, ms.length) < shownJumps ? jumpsOutOf(ms, legal, m, ms.length) : shownJumps)
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) <= shownJumps ==> \result === 0
  //@ ensures jumpsOutOf(ms, legal, m, ms.length) > shownJumps ==> (\result >= 1 && \result < ms.length && isJump(ms, legal, \result) && ms[\result - 1] === m)
  const total = leftCount(ms, legal, m);
  if (total <= shownJumps) return 0;
  const folded = total - shownJumps;
  let start = 0;
  let found = false;
  let seen = 0;
  let k = 0;
  while (k < ms.length) {
    //@ invariant k <= ms.length
    //@ invariant total === jumpsOutOf(ms, legal, m, ms.length) && total > shownJumps && folded === total - shownJumps
    //@ invariant seen === jumpsOutOf(ms, legal, m, k)
    //@ invariant found <==> seen > folded
    //@ invariant found ==> (start >= 1 && start < k && isJump(ms, legal, start) && ms[start - 1] === m && jumpsOutOf(ms, legal, m, start) === folded)
    //@ decreases ms.length - k
    if (k >= 1 && legal[k]! && ms[k]! < ms[k - 1]! && ms[k - 1]! === m) {
      if (!found && seen === folded) {
        start = k;
        found = true;
      }
      seen = seen + 1;
    }
    k = k + 1;
  }
  return start;
}

/**
 * Where the current round of proving starts among the first `n` entries of a history: the entry after the last one in
 * planning (milestones 0 to 4), or 0 when none of them is.
 */
//@ pure
export function roundStart(ms: number[], n: number): number {
  //@ type n nat
  //@ type \result nat
  //@ decreases n
  // Note: the round starts right after the last entry in planning among the first n entries, or at 0 when none is.
  //@ ensures \result <= n && \result <= ms.length
  //@ ensures \result >= 1 ==> ms[\result - 1] < 5
  //@ ensures forall(k: nat, (n <= ms.length && \result <= k && k < n && k < ms.length) ==> ms[k] >= 5)
  //@ ensures (n <= 0 || n > ms.length) ==> \result === 0
  if (n <= 0 || n > ms.length) return 0;
  if (ms[n - 1]! < 5) return n;
  return roundStart(ms, n - 1);
}

/** How many of the entries from `from` up to entry `n` are repairs. */
//@ pure
export function repairsBetween(repairs: boolean[], from: number, n: number): number {
  //@ type from nat
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > repairs.length || n <= from) return 0;
  return repairsBetween(repairs, from, n - 1) + (repairs[n - 1]! ? 1 : 0);
}

/**
 * How many repairs the current round of proving made: the repairs recorded after the plan last went back into
 * planning (milestones 0 to 4), since a changed contract starts proving over.
 */
export function repairCount(ms: number[], repairs: boolean[]): number {
  //@ requires repairs.length === ms.length
  //@ type i nat
  //@ type start nat
  //@ type k nat
  // The repair count covers only the repairs since the plan last went back into planning
  //@ ensures \result === repairsBetween(repairs, roundStart(ms, ms.length), ms.length)
  let start = 0;
  let i = 0;
  while (i < ms.length) {
    //@ invariant i <= ms.length
    //@ invariant start === roundStart(ms, i)
    //@ decreases ms.length - i
    if (ms[i]! < 5) start = i + 1;
    i = i + 1;
  }
  let count = 0;
  let k = start;
  while (k < ms.length) {
    //@ invariant start <= k && k <= ms.length
    //@ invariant count === repairsBetween(repairs, start, k)
    //@ decreases ms.length - k
    if (repairs[k]!) count = count + 1;
    k = k + 1;
  }
  return count;
}

/** The try of the last of the first `n` entries that `flags` marks, or 0 when none of them is. */
//@ pure
export function lastTryIn(flags: boolean[], tries: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > flags.length || n > tries.length) return 0;
  if (flags[n - 1]!) return tries[n - 1]!;
  return lastTryIn(flags, tries, n - 1);
}

/**
 * How many tries a loop took: the try of its last recorded step, since a round that starts over begins again at try 1.
 * `flags` marks the loop's steps (the reviewers' or the security tests') and `tries` gives each step's try.
 */
export function lastTry(flags: boolean[], tries: number[]): number {
  //@ requires tries.length === flags.length
  //@ type k nat
  // A finished loop took as many tries as its last recorded step's try
  //@ ensures \result === lastTryIn(flags, tries, flags.length)
  let last = 0;
  let k = 0;
  while (k < flags.length) {
    //@ invariant k <= flags.length
    //@ invariant last === lastTryIn(flags, tries, k)
    //@ decreases flags.length - k
    if (flags[k]!) last = tries[k]!;
    k = k + 1;
  }
  return last;
}

// jumpsInto, jumpsOutOf, roundStart, repairsBetween and lastTryIn define what the contracts above mean. They recurse once
// for each entry, so a long history can overflow the stack: the code calls the loops that the contracts tie to them.

// The proof tests of these rules live here: their contracts name the helpers above, which lsc carries only within this file.
// pdd_spot: The first entry does not count as a jump landing on its milestone.
//@ ensures \result === 0
export function spotFirstEntryNotRedone(): number {
  const ms = [2];
  const legal = [true];
  return redoneCount(ms, legal, 2);
}

// pdd_spot: Staying on a milestone does not count as a jump landing on it.
//@ ensures \result === 0
export function spotEqualMilestonesNotRedone(): number {
  const ms = [0, 1, 1];
  const legal = [true, true, true];
  return redoneCount(ms, legal, 1);
}

// pdd_spot: The redo count includes jumps landing on a milestone but not jumps leaving it.
//@ ensures \result === 2
export function spotJumpsLandingOnMilestone(): number {
  const ms = [0, 1, 2, 1, 2, 1, 0];
  const legal = [true, true, true, true, true, true, true];
  return redoneCount(ms, legal, 1);
}

// pdd_spot: A history with one entry has no jumps out of its milestone.
//@ ensures \result === 0
export function spotSingleEntryNotLeft(): number {
  const ms = [2];
  const legal = [true];
  return leftCount(ms, legal, 2);
}

// pdd_spot: Staying on a milestone does not count as a jump leaving it.
//@ ensures \result === 0
export function spotEqualMilestonesNotLeft(): number {
  const ms = [0, 1, 1];
  const legal = [true, true, true];
  return leftCount(ms, legal, 1);
}

// pdd_spot: The departure count includes jumps leaving a milestone but not jumps landing on it.
//@ ensures \result === 1
export function spotJumpsLeavingMilestone(): number {
  const ms = [0, 1, 2, 1, 2, 1, 0];
  const legal = [true, true, true, true, true, true, true];
  return leftCount(ms, legal, 1);
}

// pdd_spot: Exactly three jumps out of a milestone leave the history unfolded.
//@ ensures \result === 0
export function spotThreeJumpsDoNotFold(): number {
  const ms = [0, 1, 2, 1, 2, 1, 2, 1];
  const legal = [true, true, true, true, true, true, true, true];
  return foldStart(ms, legal, 2);
}

// pdd_spot: With four jumps out of a milestone, the visible history starts at the entry for its third most recent jump out.
//@ ensures \result === 4
export function spotFourJumpsFoldToThirdMostRecent(): number {
  const ms = [0, 2, 1, 2, 1, 2, 1, 0, 2, 1];
  const legal = [true, true, true, true, true, true, true, true, true, true];
  return foldStart(ms, legal, 2);
}

// pdd_spot: Repairs made before the last planning entry do not count in the current round.
//@ ensures \result === 1
export function spotRepairsAfterLastPlanningEntry(): number {
  const ms = [5, 6, 6, 1, 5, 6, 6, 4, 5, 6, 6];
  const repairs = [false, false, true, false, false, false, true, false, false, false, true];
  return repairCount(ms, repairs);
}

// pdd_spot: Without a planning entry, all repairs count, including one at the first entry.
//@ ensures \result === 2
export function spotRepairsWithoutPlanning(): number {
  const ms = [6, 6, 6, 7];
  const repairs = [true, false, true, false];
  return repairCount(ms, repairs);
}

// pdd_spot: Writing the code and its proof is not planning, so a repair before it still counts in the round.
//@ ensures \result === 2
export function spotCodeEntryIsNotPlanning(): number {
  const ms = [6, 5, 6];
  const repairs = [true, false, true];
  return repairCount(ms, repairs);
}

// pdd_spot: A move back that the record's rules refuse, such as from a passing proof back to writing the code, is no move back.
//@ ensures \result === 0
export function spotRefusedMoveNotRedone(): number {
  const ms = [0, 1, 2, 3, 4, 5, 6, 5];
  const legal = [true, true, true, true, true, true, true, false];
  return redoneCount(ms, legal, 5);
}

// pdd_spot: The same move counts once the record's rules allow it, as from security testing back to writing the code.
//@ ensures \result === 1
export function spotAllowedMoveRedone(): number {
  const ms = [0, 1, 2, 3, 4, 5, 6, 5];
  const legal = [true, true, true, true, true, true, true, true];
  return redoneCount(ms, legal, 5);
}

// pdd_spot: A loop that started over at try 1 took as many tries as its last round, not its longest.
//@ ensures \result === 2
export function spotTriesAfterRestart(): number {
  const flags = [false, true, true, true, false, true, true];
  const tries = [1, 1, 2, 3, 1, 1, 2];
  return lastTry(flags, tries);
}

// pdd_spot: A loop with no recorded step took no tries.
//@ ensures \result === 0
export function spotNoTries(): number {
  const flags = [false, false];
  const tries = [1, 1];
  return lastTry(flags, tries);
}
