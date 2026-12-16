# Shared progress facts Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `moves back`, `checklist`, `graph` |

# Summary

- **What it does:** Works out the facts the checklist and the graph both show for a plan: each milestone's status, its moves back, and how often it was redone, repaired and tried. LemmaScript checked each rule for every history.
- **Entrypoints:**
  - `milestoneStatus`: Gives the status that the checklist and the graph show for one milestone of a plan.
  - `isJump`: Says whether one entry of a plan's history moved the plan back to an earlier milestone.
  - `redoneCount`: Counts how many times a milestone was redone, for its "redone ×N" note.
  - `leftCount`: Counts the moves back out of a milestone, which decides whether the milestone shows any move-back rows.
  - `foldStart`: Gives the first entry whose move back out of a milestone is shown, so that older moves fold into one "+N earlier" row.
  - `repairCount`: Counts the repairs that the current round of proving made, for the "N repairs" note.
  - `lastTry`: Gives how many tries a finished review or security loop took, for its "N tries" note.

# Entrypoints

## 1. [`milestoneStatus`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L30)

- **Description:** Gives the status that the checklist and the graph show for one milestone of a plan.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:20-25`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L25)

```typescript
export function milestoneStatus(index: number, at: number, finished: boolean, stopped: boolean): MilestoneStatus {
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures \result === "done" <==> (index < at || (index === at && finished))
  //@ ensures \result === "to-do" <==> index > at
  //@ ensures \result === "stopped" <==> (index === at && !finished && stopped)
  //@ ensures \result === "now" <==> (index === at && !finished && !stopped)
```

</details>

### Invariants

<details>
<summary>Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now</summary>

```mermaid
flowchart LR
    ask["milestone index, plan on milestone at"] --> before{"index before at?"}
    before -- yes --> done1["done"]
    before -- no --> after{"index after at?"}
    after -- yes --> todo["to-do"]
    after -- no --> fin{"the plan's step finishes it?"}
    fin -- yes --> done2["done"]
    fin -- no --> stop{"the step is blocked or failed?"}
    stop -- yes --> stopped["stopped"]
    stop -- no --> now["now"]
```

**Caption:** The status of one milestone, decided from left to right. A finished milestone is done even when its step also stopped.

**Formal spec**

[`graph-rules.ts:20-25`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L25)

```typescript
export function milestoneStatus(index: number, at: number, finished: boolean, stopped: boolean): MilestoneStatus {
  // Every milestone before the plan's is done, every one after it is to do, and the plan's own is done, stopped or now
  //@ ensures \result === "done" <==> (index < at || (index === at && finished))
  //@ ensures \result === "to-do" <==> index > at
  //@ ensures \result === "stopped" <==> (index === at && !finished && stopped)
  //@ ensures \result === "now" <==> (index === at && !finished && !stopped)
```

**Tests**

<details>
<summary>Scenario: the first milestone is to do before the plan records a step</summary>

```gherkin
@test @proved @spotUnstartedMilestone
Scenario: the first milestone is to do before the plan records a step
  Given a plan with no recorded step, so at is -1
  When  milestoneStatus asks for milestone 0, not finished and not stopped
  Then  it returns "to-do"
```

</details>

<details>
<summary>Scenario: a finished milestone is done even when its step stopped</summary>

```gherkin
@test @proved @spotFinishedBeatsStopped
Scenario: a finished milestone is done even when its step stopped
  Given the plan is on milestone 5
  When  milestoneStatus asks for milestone 5, finished and stopped
  Then  it returns "done"
```

</details>

<details>
<summary>Scenario: an unfinished milestone whose step stopped is stopped</summary>

```gherkin
@test @proved @spotStoppedMilestone
Scenario: an unfinished milestone whose step stopped is stopped
  Given the plan is on milestone 6
  When  milestoneStatus asks for milestone 6, not finished and stopped
  Then  it returns "stopped"
```

</details>

<details>
<summary>Scenario: an unfinished milestone that has not stopped is now</summary>

```gherkin
@test @proved @spotCurrentMilestone
Scenario: an unfinished milestone that has not stopped is now
  Given the plan is on milestone 3
  When  milestoneStatus asks for milestone 3, not finished and not stopped
  Then  it returns "now"
```

</details>

<details>
<summary>Scenario: a finished milestone can't show as stopped</summary>

```gherkin
@test @refuted @refuteFinishedBeatsStopped
Scenario: a finished milestone can't show as stopped
  Given the plan is on milestone 5
  When  a test claims milestoneStatus returns "stopped" for milestone 5, finished and stopped
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 2. [`isJump`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L42)

- **Description:** Says whether one entry of a plan's history moved the plan back to an earlier milestone.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

</details>

## 3. [`redoneCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L78)

- **Description:** Counts how many times a milestone was redone, for its "redone ×N" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:63-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L67)

```typescript
export function redoneCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // A milestone counts once as redone for each move back into it that the history records
  //@ ensures \result === jumpsInto(ms, legal, m, ms.length)
```

</details>

### Invariants

<details>
<summary>A milestone counts once as redone for each move back into it that the history records</summary>

```mermaid
flowchart LR
    e0["0: intent"] --> e1["1: contracts"] --> e2["2: reviewers"]
    e2 -- "move back" --> e3["3: contracts, redone 1"]
    e3 --> e4["4: reviewers"]
    e4 -- "move back" --> e5["5: contracts, redone 2"]
    e5 -- "move back out of contracts" --> e6["6: intent"]
```

**Caption:** The history 0, 1, 2, 1, 2, 1, 0 moves back into the contracts twice, so the contracts were redone twice. The move from the contracts back to the intent doesn't count for the contracts.

**Formal spec**

[`graph-rules.ts:63-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L67)

```typescript
export function redoneCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // A milestone counts once as redone for each move back into it that the history records
  //@ ensures \result === jumpsInto(ms, legal, m, ms.length)
```

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

[`graph-rules.ts:45-51`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L45-L51)

```typescript
//@ pure
export function jumpsInto(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsInto(ms, legal, m, n - 1) + (isJump(ms, legal, n - 1) && ms[n - 1]! === m ? 1 : 0);
}
```

**Tests**

<details>
<summary>Scenario: the first entry is never a move back into its milestone</summary>

```gherkin
@test @proved @spotFirstEntryNotRedone
Scenario: the first entry is never a move back into its milestone
  Given a history of one entry, on milestone 2
  When  redoneCount counts milestone 2
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: staying on a milestone doesn't redo it</summary>

```gherkin
@test @proved @spotEqualMilestonesNotRedone
Scenario: staying on a milestone doesn't redo it
  Given the history 0, 1, 1
  When  redoneCount counts milestone 1
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: two moves back into the contracts redo them twice</summary>

```gherkin
@test @proved @spotJumpsLandingOnMilestone
Scenario: two moves back into the contracts redo them twice
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  redoneCount counts milestone 1
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a move back that the record's rules refuse redoes nothing</summary>

```gherkin
@test @proved @spotRefusedMoveNotRedone
Scenario: a move back that the record's rules refuse redoes nothing
  Given the history 0, 1, 2, 3, 4, 5, 6, 5
  And   the last move, from a passing proof back to writing the code, is refused
  When  redoneCount counts milestone 5
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: the same move back redoes the milestone once the rules allow it</summary>

```gherkin
@test @proved @spotAllowedMoveRedone
Scenario: the same move back redoes the milestone once the rules allow it
  Given the history 0, 1, 2, 3, 4, 5, 6, 5
  And   the last move, from security testing back to writing the code, is allowed
  When  redoneCount counts milestone 5
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: a move back out of the contracts doesn't count as redoing them</summary>

```gherkin
@test @refuted @refuteJumpsLandingOnMilestone
Scenario: a move back out of the contracts doesn't count as redoing them
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  a test claims redoneCount returns 1 for milestone 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a refused move back can't count as a redo</summary>

```gherkin
@test @refuted @refuteRefusedMoveNotRedone
Scenario: a refused move back can't count as a redo
  Given the history 0, 1, 2, 3, 4, 5, 6, 5, its last move refused
  When  a test claims redoneCount returns 1 for milestone 5
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 4. [`leftCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L96)

- **Description:** Counts the moves back out of a milestone, which decides whether the milestone shows any move-back rows.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:81-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L85)

```typescript
export function leftCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // Note: a call is the count itself, which foldStart's proof uses.
  //@ ensures \result === jumpsOutOf(ms, legal, m, ms.length)
```

</details>

## 5. [`foldStart`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L136)

- **Description:** Gives the first entry whose move back out of a milestone is shown, so that older moves fold into one "+N earlier" row.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:102-111`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L111)

```typescript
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
```

</details>

### Invariants

<details>
<summary>A milestone shows its three most recent moves back and folds every older one</summary>

```mermaid
flowchart LR
    subgraph Folded["folded: +1 earlier"]
        j2["entry 2: reviewers to contracts"]
    end
    subgraph Shown["shown"]
        j4["entry 4: reviewers to contracts"]
        j6["entry 6: reviewers to contracts"]
        j9["entry 9: reviewers to contracts"]
    end
    j2 --> j4 --> j6 --> j9
```

**Caption:** The history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1 moves back out of the reviewers four times. foldStart returns 4, so the three moves from entry 4 on are shown and the move at entry 2 folds.

**Formal spec**

[`graph-rules.ts:102-111`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L102-L111)

```typescript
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
```

[`graph-rules.ts:81-85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L81-L85)

```typescript
export function leftCount(ms: number[], legal: boolean[], m: number): number {
  //@ requires legal.length === ms.length
  //@ type k nat
  // Note: a call is the count itself, which foldStart's proof uses.
  //@ ensures \result === jumpsOutOf(ms, legal, m, ms.length)
```

[`graph-rules.ts:36-40`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L36-L40)

```typescript
//@ pure
export function isJump(ms: number[], legal: boolean[], k: number): boolean {
  //@ type k nat
  // Note: the rule itself, so the counts' proofs and their callers can rely on it.
  //@ ensures \result <==> (k >= 1 && k < ms.length && k < legal.length && legal[k] === true && ms[k] < ms[k - 1])
```

[`graph-rules.ts:54-60`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L54-L60)

```typescript
//@ pure
export function jumpsOutOf(ms: number[], legal: boolean[], m: number, n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > ms.length) return 0;
  return jumpsOutOf(ms, legal, m, n - 1) + (n >= 2 && isJump(ms, legal, n - 1) && ms[n - 2]! === m ? 1 : 0);
}
```

[`graph-rules.ts:14`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L14)

```typescript
export const shownJumps = 3;
```

**Tests**

<details>
<summary>Scenario: a history of one entry has no move back out of its milestone</summary>

```gherkin
@test @proved @spotSingleEntryNotLeft
Scenario: a history of one entry has no move back out of its milestone
  Given a history of one entry, on milestone 2
  When  leftCount counts milestone 2
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: staying on a milestone is no move back out of it</summary>

```gherkin
@test @proved @spotEqualMilestonesNotLeft
Scenario: staying on a milestone is no move back out of it
  Given the history 0, 1, 1
  When  leftCount counts milestone 1
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: the contracts have one move back out, from the contracts to the intent</summary>

```gherkin
@test @proved @spotJumpsLeavingMilestone
Scenario: the contracts have one move back out, from the contracts to the intent
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  leftCount counts milestone 1
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: exactly three moves back out of the reviewers fold nothing</summary>

```gherkin
@test @proved @spotThreeJumpsDoNotFold
Scenario: exactly three moves back out of the reviewers fold nothing
  Given the history 0, 1, 2, 1, 2, 1, 2, 1, every move allowed
  When  foldStart asks where milestone 2's shown moves start
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: with four moves back out of the reviewers, the shown moves start at the third most recent</summary>

```gherkin
@test @proved @spotFourJumpsFoldToThirdMostRecent
Scenario: with four moves back out of the reviewers, the shown moves start at the third most recent
  Given the history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1, every move allowed
  When  foldStart asks where milestone 2's shown moves start
  Then  it returns 4, the entry of the third most recent move back
```

</details>

<details>
<summary>Scenario: moves back into the contracts don't count as moves back out of them</summary>

```gherkin
@test @refuted @refuteJumpsLeavingMilestone
Scenario: moves back into the contracts don't count as moves back out of them
  Given the history 0, 1, 2, 1, 2, 1, 0, every move allowed
  When  a test claims leftCount returns 2 for milestone 1
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the shown moves can't start at the entry before the move back</summary>

```gherkin
@test @refuted @refuteFourJumpsFoldToThirdMostRecent
Scenario: the shown moves can't start at the entry before the move back
  Given the history 0, 2, 1, 2, 1, 2, 1, 0, 2, 1, every move allowed
  When  a test claims foldStart returns 3 for milestone 2
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: a move back's row keeps a key of its own when a reload replaces its entry</summary>

```gherkin
@unit @passed
Scenario: a move back's row keeps a key of its own when a reload replaces its entry
  Given a history whose move back to the contracts is recorded at 12:04
  And   the same history with that move back recorded at 12:06 in its place
  When  progressGroups builds the move-back rows of each
  Then  the two rows have different keys
  And   the same history built twice gives the same key
  And   a move replaced by another at the same place and time gets another key
  And   an entry added earlier leaves a move's key as it was
```

</details>

<details>
<summary>Scenario: a move back's key names its steps, so no other move or recorded time takes it</summary>

```gherkin
@unit @passed
Scenario: a move back's key names its steps, so no other move or recorded time takes it
  Given a move back from the reviewers to plan.spec at 12:04
  And   the same history with a move back to plan.check at 12:04 in its place
  When  progressGroups builds the move-back rows of each
  Then  the two moves have different keys
  And   adding the other move earlier at the same time leaves the first move's key
  And   a move recorded at the time "older:fold:stamp" still has a key that starts with jump:
```

</details>

</details>

## 6. [`repairCount`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L197)

- **Description:** Counts the repairs that the current round of proving made, for the "N repairs" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:171-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L177)

```typescript
export function repairCount(ms: number[], repairs: boolean[]): number {
  //@ requires repairs.length === ms.length
  //@ type i nat
  //@ type start nat
  //@ type k nat
  // The repair count covers only the repairs since the plan last went back into planning
  //@ ensures \result === repairsBetween(repairs, roundStart(ms, ms.length), ms.length)
```

</details>

### Invariants

<details>
<summary>The repair count covers only the repairs since the plan last went back into planning</summary>

```mermaid
flowchart LR
    subgraph Earlier["earlier rounds: not counted"]
        r2["entry 2: repair"]
        p3["entry 3: contracts"]
        r6["entry 6: repair"]
        p7["entry 7: you approve"]
    end
    subgraph Current["current round: counted"]
        r10["entry 10: repair"]
    end
    r2 --> p3 --> r6 --> p7 --> r10
```

**Caption:** The last entry in planning is entry 7, so only the repair at entry 10 counts, and repairCount returns 1.

**Formal spec**

[`graph-rules.ts:171-177`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L171-L177)

```typescript
export function repairCount(ms: number[], repairs: boolean[]): number {
  //@ requires repairs.length === ms.length
  //@ type i nat
  //@ type start nat
  //@ type k nat
  // The repair count covers only the repairs since the plan last went back into planning
  //@ ensures \result === repairsBetween(repairs, roundStart(ms, ms.length), ms.length)
```

[`graph-rules.ts:142-155`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L142-L155)

```typescript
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
```

[`graph-rules.ts:158-165`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L158-L165)

```typescript
//@ pure
export function repairsBetween(repairs: boolean[], from: number, n: number): number {
  //@ type from nat
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > repairs.length || n <= from) return 0;
  return repairsBetween(repairs, from, n - 1) + (repairs[n - 1]! ? 1 : 0);
}
```

**Tests**

<details>
<summary>Scenario: repairs made before the last entry in planning don't count</summary>

```gherkin
@test @proved @spotRepairsAfterLastPlanningEntry
Scenario: repairs made before the last entry in planning don't count
  Given the history 5, 6, 6, 1, 5, 6, 6, 4, 5, 6, 6
  And   repairs at entries 2, 6 and 10
  When  repairCount counts the current round's repairs
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: with no entry in planning, every repair counts, the first entry's too</summary>

```gherkin
@test @proved @spotRepairsWithoutPlanning
Scenario: with no entry in planning, every repair counts, the first entry's too
  Given the history 6, 6, 6, 7
  And   repairs at entries 0 and 2
  When  repairCount counts the current round's repairs
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: writing the code and its proof isn't planning, so a repair before it still counts</summary>

```gherkin
@test @proved @spotCodeEntryIsNotPlanning
Scenario: writing the code and its proof isn't planning, so a repair before it still counts
  Given the history 6, 5, 6
  And   repairs at entries 0 and 2
  When  repairCount counts the current round's repairs
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: the count can't start after the first entry in planning</summary>

```gherkin
@test @refuted @refuteRepairsAfterLastPlanningEntry
Scenario: the count can't start after the first entry in planning
  Given the history 5, 6, 6, 1, 5, 6, 6, 4, 5, 6, 6, with repairs at entries 2, 6 and 10
  When  a test claims repairCount returns 2
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 7. [`lastTry`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L228)

- **Description:** Gives how many tries a finished review or security loop took, for its "N tries" note.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`graph-rules.ts:213-217`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L217)

```typescript
export function lastTry(flags: boolean[], tries: number[]): number {
  //@ requires tries.length === flags.length
  //@ type k nat
  // A finished loop took as many tries as its last recorded step's try
  //@ ensures \result === lastTryIn(flags, tries, flags.length)
```

</details>

### Invariants

<details>
<summary>A finished loop took as many tries as its last recorded step's try</summary>

```mermaid
flowchart LR
    subgraph First["first round"]
        t1["try 1"] --> t2["try 2"] --> t3["try 3"]
    end
    subgraph Last["round that started over"]
        u1["try 1"] --> u2["try 2"]
    end
    First --> Last --> result["2 tries"]
```

**Caption:** A loop recorded tries 1, 2 and 3, then started over at 1 and finished at 2. lastTry returns 2, the last round's count, not the longest round's 3.

**Formal spec**

[`graph-rules.ts:213-217`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L213-L217)

```typescript
export function lastTry(flags: boolean[], tries: number[]): number {
  //@ requires tries.length === flags.length
  //@ type k nat
  // A finished loop took as many tries as its last recorded step's try
  //@ ensures \result === lastTryIn(flags, tries, flags.length)
```

[`graph-rules.ts:200-207`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L200-L207)

```typescript
//@ pure
export function lastTryIn(flags: boolean[], tries: number[], n: number): number {
  //@ type n nat
  //@ decreases n
  if (n <= 0 || n > flags.length || n > tries.length) return 0;
  if (flags[n - 1]!) return tries[n - 1]!;
  return lastTryIn(flags, tries, n - 1);
}
```

**Tests**

<details>
<summary>Scenario: a loop that started over at try 1 took as many tries as its last round</summary>

```gherkin
@test @proved @spotTriesAfterRestart
Scenario: a loop that started over at try 1 took as many tries as its last round
  Given the loop's steps are entries 1, 2, 3, 5 and 6 of seven
  And   their tries are 1, 2, 3, then 1, 2
  When  lastTry reads the loop
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a loop with no recorded step took no tries</summary>

```gherkin
@test @proved @spotNoTries
Scenario: a loop with no recorded step took no tries
  Given two entries, neither of them a step of the loop
  When  lastTry reads the loop
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: a loop that started over can't report its longest round</summary>

```gherkin
@test @refuted @refuteTriesAfterRestart
Scenario: a loop that started over can't report its longest round
  Given the loop's tries are 1, 2, 3, then 1, 2
  When  a test claims lastTry returns 3
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the checklist shows a finished review's last round, even one try after a restart</summary>

```gherkin
@unit @passed
Scenario: the checklist shows a finished review's last round, even one try after a restart
  Given a plan on plan.write whose reviews were tries 1, 2 and 3, then try 1 after a move back to the contracts
  When  progressGroups builds the reviewers' item
  Then  its tries note reads "1 try"
  And   a review of tries 1 and 2 reads "2 tries"
  And   a single review at try 1 has no tries note
```

</details>

<details>
<summary>Scenario: the checklist shows a finished review recorded once at a later try</summary>

```gherkin
@unit @passed
Scenario: the checklist shows a finished review recorded once at a later try
  Given a plan on plan.write whose only review is at try 4
  When  progressGroups builds the reviewers' item
  Then  its tries note reads "4 tries"
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Plans and their history

**Milestone**:
One of a plan's eight stages, numbered 0 to 7: 0 intent, 1 contracts, 2 reviewers, 3 plan written, 4 you approve, 5 code and its proof, 6 security testing, 7 build and CI.
_Avoid_: phase, station, box

**Planning**:
The **milestones** 0 to 4. An **entry** in planning starts a new **round** of proving.
_Avoid_: plan stage

**History**:
The steps a plan recorded, in order. The rules read only its plan steps, as three parallel arrays: **ms**, **legal** and **repairs**.
_Avoid_: log, trail

**Entry**:
One recorded step of a **history**, named by its position from 0. In the history 0, 1, 2, 1, entry 3 is on **milestone** 1.
_Avoid_: row, record

**ms**:
The **milestone** of each **entry**, in order, such as `[0, 1, 2, 1]`. The caller reads each from step-rules.ts's `milestoneOf`.
_Avoid_: milestones array

**legal**:
For each **entry**, whether step-rules.ts's `transitionRefusal` allows the move into it from the entry before it. Entry 0 is always `true`.
_Avoid_: valid, allowed flags

**repairs**:
For each **entry**, whether its step is `prove.repair`, such as `[false, false, true]`.
_Avoid_: fix flags

**Move back**:
An **entry** that moves the plan to an earlier **milestone** than the entry before it, by an allowed move. In 0, 1, 2, 1, entry 3 is a move back from the reviewers to the contracts.
_Avoid_: jump, regression, return

**isJump**:
Whether **entry** `k` is a **move back**: `k` is at least 1 and inside both arrays, **legal** marks it, and its **milestone** is lower than entry `k - 1`'s.
_Avoid_: is move

**jumpsInto**:
How many of the first `n` **entries** are **moves back** into milestone `m`. In 0, 1, 2, 1, 2, 1, 0, `jumpsInto` for milestone 1 over all seven entries is 2.
_Avoid_: redo total

**jumpsOutOf**:
How many of the first `n` **entries** are **moves back** out of milestone `m`, from the entry before. In 0, 1, 2, 1, 2, 1, 0, `jumpsOutOf` for milestone 1 over all seven entries is 1.
_Avoid_: departures

**Redone**:
How often a **milestone** was done again: the **moves back** into it. The checklist shows it as "redone ×2".
_Avoid_: retried, reopened

**shownJumps**:
The number of **moves back** out of one **milestone** that are shown: 3.
_Avoid_: page size

**Fold**:
The one "+N earlier" row that holds a **milestone**'s older **moves back**, past the three most recent. Four moves back out of the reviewers show three moves and "+1 earlier".
_Avoid_: collapse, overflow

**Round**:
The **entries** after the last entry in **planning**. A changed contract sends the plan back to planning, so proving starts over.
_Avoid_: cycle, iteration

**roundStart**:
Where the current **round** starts among the first `n` **entries**: the entry after the last one in **planning**, or 0 when none is. For 5, 6, 1, 5, 6, it is 3. Its own contract fixes that one answer. The start comes right after an entry in planning, and no entry from the start up to `n` is in planning. When `n` is outside 1 to the history's length, the start is 0.
_Avoid_: round index

**repairsBetween**:
How many **entries** from `from` up to entry `n` are repairs. For repairs `[true, false, true]`, from 1 to 3 it is 1.
_Avoid_: repair total

**Loop**:
A **milestone** whose step can repeat with a numbered try: `plan.review` for the reviewers, `prove.attack` for security testing.
_Avoid_: retry block

**Try**:
The number a loop's step records, from 1. A loop that starts over records try 1 again.
_Avoid_: attempt, round

**flags**:
For each **entry**, whether its step is the **loop**'s step, such as `[false, true, true]`.
_Avoid_: loop mask

**tries**:
For each **entry**, the **try** its step recorded, 1 when it records none, such as `[1, 1, 2]`.
_Avoid_: attempt numbers

**lastTryIn**:
The **try** of the last of the first `n` **entries** that **flags** marks, or 0 when none is. For flags `[false, true, true]` and tries `[1, 1, 2]`, it is 2.
_Avoid_: max try

**MilestoneStatus**:
A **milestone**'s status in the checklist's words: `"done"`, `"now"`, `"to-do"` or `"stopped"`.
_Avoid_: state, colour

**at**:
The **milestone** of the plan's current step, or -1 when the plan has no step.
_Avoid_: current index

**finished**:
Whether the plan's current step finishes its **milestone**: `approved`, `proved` or `ship.done`.
_Avoid_: complete

**stopped**:
Whether the plan's current step is `blocked` or `failed`.
_Avoid_: halted, error

## Checking

**Invariant**:
A rule about what the code does that must hold in every case, checked by its **tests** and, where the tools allow, by a **formal spec** or **formal model**.
_Avoid_: property, guarantee, promise

**Test**:
One concrete example of an **invariant**, with real values, checked against a **formal spec**, a **formal model**, or the running app.
_Avoid_: SPOT

**Formal spec**:
The contract written on the code itself and proven against it.

**Formal model**:
A description of the code's behaviour in a modelling language, checked in place of the code.

**LemmaScript**:
The tool that checks TypeScript against its `//@` contracts for every input. It translates the code into Lean, and Lean checks the proofs.
_Avoid_: lsc alone

**Refuted test**:
A test that states a wrong result, which the proof must show can't happen. LemmaScript checks that no proof of it is found.
_Avoid_: negative test

**//@ ensures**:
What the function promises about `\result`, the value it returns, for every input that meets its `//@ requires`.
_Avoid_: postcondition

**//@ requires**:
What every caller must make true, such as `legal.length === ms.length`.
_Avoid_: precondition

**//@ pure**:
Marks a function that a contract may call. LemmaScript reads its body as its meaning.
_Avoid_: helper

**nat**:
A whole number from 0 up. `//@ type k nat` gives a counter this type in the proof.
_Avoid_: unsigned

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**forall**:
A condition for every value: `forall(k: nat, … ==> ms[k] >= 5)` says that every entry `k` the condition picks is outside **planning**.
_Avoid_: for each

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

## Relationships

- A **history** has one **entry** per recorded plan step, and **ms**, **legal**, **repairs**, **flags** and **tries** each have one value per entry.
- A **move back** goes out of one **milestone** and into one earlier milestone, so it adds 1 to **jumpsOutOf** for the first and 1 to **jumpsInto** for the second.
- A **milestone** has at most one **fold**, holding every **move back** out of it except the **shownJumps** most recent.
- A plan has one current **round**, and **repairCount** counts the repairs inside it.
- The checklist and the graph read the same items from render.ts's `progressGroups`, so they show the same statuses and counts.

## Flagged ambiguities

- "Jump" in the code and "move back" in the views name the same thing. Settled: this plan says **move back**, and the code's names keep `jump`.
- "Tries" while a loop runs and "tries" after it finishes differ. While it runs, the checklist shows "try 2 of 10" from the plan's current step. After it finishes, it shows **lastTry**'s count.
- "Redone" counts moves back into a milestone, not out of it. A milestone the plan left by a move back isn't redone by that move.
- The rules read moves between consecutive plan entries. A setup or quick-check step that a hand-edited history holds is left out first, so the entries on either side of it count as consecutive.
- The spec's note "loop counts equal what the history records" covers the finished count only. A history that skips the loop in a later round still shows the earlier round's tries.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`graph-rules.ts:20-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L228)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. The code adds 1 to counts and subtracts from positions, and these stay exact while an array is shorter than 2^53 entries. → [`graph-rules.ts:63-136`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L63-L136)

**Plain data** *(assumed)*:
The arrays the rules read from their callers are plain data of their declared types, with no getters, setters or proxies. The JavaScript standard library is unchanged. The checker checks this only inside graph-rules.ts. → [`graph-rules.ts:20-228`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L20-L228)

**The caller in render.ts** *(assumed)*:
`progressGroups` keeps only plan steps (`isPlanStep`), hands the rules only safe whole numbers as indices, and builds **ms**, **legal**, **repairs**, **flags** and **tries** from them, one value per entry. `milestoneStatuses` passes each milestone's index with **at**, **finished** and **stopped**. `moveItems` shows the moves back from `foldStart` on and folds the older ones. A finished loop shows "N tries" from `lastTry` when that try is above 1 or the loop's step was recorded more than once. A single clean review at try 1 shows no note. A move back's key is `jump:plan:<slug>:<milestone>:<from step>><to step>@<at>#<n>`, so it names its recorded steps, and `#<n>` counts the same move earlier. A fold's key is `fold:plan:<slug>:<milestone>`. Widths count in terminal columns. Tests cover the folds, the items both views draw and the tries note. → [`render.ts:209-214`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L209-L214), [`render.ts:324-341`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L324-L341), [`render.ts:344-380`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/render.ts#L344-L380), [`progress-render.test.ts:182-190`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L182-L190), [`progress-render.test.ts:371-380`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L371-L380), [`progress-render.test.ts:437-453`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L437-L453), [`progress-render.test.ts:511-521`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-render.test.ts#L511-L521), [`progress-flow.test.ts:600`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-flow.test.ts#L600), [`progress-metro.test.ts:232`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/test/progress-metro.test.ts#L232)

**The record's rules in step-rules.ts** *(assumed)*:
`milestoneOf` gives each plan step its milestone from 0 to 7, `transitionRefusal` returns "" for an allowed move, and `isPlanStep` names the plan's steps. Their own LemmaScript unit proves them. → [`step-rules.ts:77-79`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/step-rules.ts#L77-L79), [`step-rules.ts:147-150`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/step-rules.ts#L147-L150)

**The recursive helpers** *(assumed)*:
`jumpsInto`, `jumpsOutOf`, `roundStart`, `repairsBetween` and `lastTryIn` say what the contracts mean, and the code never calls them at run time. They recurse once per entry, so a direct caller with 25,000 or more entries can run out of stack. They stay exported because tsconfig's `noUnusedLocals` refuses a function that only `//@` comments use, and LemmaScript 0.6.19 has no proof-only functions. → [`graph-rules.ts:230-231`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/graph-rules.ts#L230-L231)

</details>
