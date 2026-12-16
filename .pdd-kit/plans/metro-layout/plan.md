# Metro map layout Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `metro map`, `layout`, `graph` |

# Summary

- **What it does:** Decides, on plain numbers, how the metro map of /pdd-graph lays out its stations. It says how many a row holds, which way each row runs and each station's column. It also places the turns, the room each text has and each side track's label. LemmaScript checked each rule for every input.
- **Entrypoints:**
  - `perRowChoice`: Gives choice j of how many stations a row holds, from 8 down to 1, with 7 skipped.
  - `stationsPerRow`: Picks how many stations each row of the map holds: the first choice, most first, whose rows fit the width.
  - `rowLength`: Says how many stations the row that starts at a given station holds: a full row, or the stations left.
  - `runsLeft`: Says whether a row of the map runs right to left, which every second row does.
  - `column`: Gives the column of a station in its row, counted the way the row runs.
  - `narrowMap`: Says whether the map is too narrow for its margin and turns, so that every station stands at column 0.
  - `labelRoom`: Gives how many columns a station's label, note or stage tag may use at a width.
  - `stubRoom`: Gives how many columns a stub or a "+N earlier" fold may use at a width.
  - `turnColumn`: Gives the column where the line turns between rows, one column past the widest text of the map.
  - `fitsWidth`: Says whether a map whose line turns at a given column fits the width.
  - `turnAt`: Gives the column of the turn after a row: the right edge after a left-to-right row, else the left edge.
  - `tagShowsCount`: Says whether a stage tag has room to show its count as well as its mark and name.
  - `trackLabelGap`: Picks the gap between stations that holds a side track's label: the middle one.
  - `trackLabelWidth`: Gives how many columns of a side track's label show between its two corners.
  - `trackLabelStart`: Gives the column where a side track's label starts, centred between its corners.
  - `cutKeep`: Gives how many characters of a text a room keeps, leaving a column for the ellipsis when it cuts the text.
  - `shownWidth`: Gives how many columns of a drawn row show at a width.

# Entrypoints

## 1. [`perRowChoice`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L23-L30)

- **Description:** Gives choice j of how many stations a row holds, from 8 down to 1, with 7 skipped.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:23-26`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L23-L26)

```typescript
//@ pure
export function perRowChoice(j: number): number {
  //@ type j nat
  //@ ensures \result === perRowChoice(j)
```

</details>

## 2. [`stationsPerRow`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L36-L60)

- **Description:** Picks how many stations each row of the map holds: the first choice, most first, whose rows fit the width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:36-41`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L36-L41)

```typescript
export function stationsPerRow(fits: boolean[]): number {
  //@ type j nat
  //@ type at nat
  // The map puts as many stations on a row as fit
  //@ ensures forall(i: nat, i < fits.length && perRowChoice(i) > \result ==> !fits[i])
  //@ ensures \result === 1 || exists(i: nat, i < fits.length && fits[i] && perRowChoice(i) === \result)
```

</details>

### Invariants

<details>
<summary>The map puts as many stations on a row as fit</summary>

```mermaid
flowchart LR
    c8{"8 a row fits?"} -- no --> c6{"6 a row fits?"} -- no --> c5{"5 a row fits?"} -- no --> c4{"4 a row fits?"}
    c8 -- yes --> r8["each row holds 8"]
    c4 -- yes --> r4["each row holds 4"]
    c4 -- "no, and so on down to 1" --> r1["each row holds 1"]
```

**Caption:** The choices are tried most first, and 7 is never one. When 8, 6 and 5 don't fit and 4 does, each row holds 4.

**Formal spec**

[`metro-rules.ts:36-41`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L36-L41)

```typescript
export function stationsPerRow(fits: boolean[]): number {
  //@ type j nat
  //@ type at nat
  // The map puts as many stations on a row as fit
  //@ ensures forall(i: nat, i < fits.length && perRowChoice(i) > \result ==> !fits[i])
  //@ ensures \result === 1 || exists(i: nat, i < fits.length && fits[i] && perRowChoice(i) === \result)
```

[`metro-rules.ts:23-30`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L23-L30)

```typescript
//@ pure
export function perRowChoice(j: number): number {
  //@ type j nat
  //@ ensures \result === perRowChoice(j)
  if (j === 0) return 8;
  if (j < perRowChoices) return 7 - j;
  return 1;
}
```

[`metro-rules.ts:17`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L17)

```typescript
export const perRowChoices = 7;
```

**Tests**

<details>
<summary>Scenario: all eight stations share one row when eight fit</summary>

```gherkin
@test @proved @spotEightFit
Scenario: all eight stations share one row when eight fit
  Given the map fits with 8 stations a row, so fits is [true]
  When  stationsPerRow chooses
  Then  it returns 8
```

</details>

<details>
<summary>Scenario: six a row when eight don't fit but six do, since seven is never a choice</summary>

```gherkin
@test @proved @spotSevenSkipped
Scenario: six a row when eight don't fit but six do, since seven is never a choice
  Given the map doesn't fit with 8 a row and fits with 6, so fits is [false, true]
  When  stationsPerRow chooses
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: four a row when only four or fewer fit</summary>

```gherkin
@test @proved @spotFourFit
Scenario: four a row when only four or fewer fit
  Given the map fits with 4 a row and not with 8, 6 or 5, so fits is [false, false, false, true]
  When  stationsPerRow chooses
  Then  it returns 4
```

</details>

<details>
<summary>Scenario: one station a row when nothing fits</summary>

```gherkin
@test @proved @spotNothingFits
Scenario: one station a row when nothing fits
  Given the map fits with none of the seven choices, so fits holds seven false values
  When  stationsPerRow chooses
  Then  it returns 1
```

</details>

<details>
<summary>Scenario: eight that don't fit can't give seven a row</summary>

```gherkin
@test @refuted @refuteSevenSkipped
Scenario: eight that don't fit can't give seven a row
  Given fits is [false, true]
  When  a test claims stationsPerRow returns 7
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the map can't take the fewest stations that fit</summary>

```gherkin
@test @refuted @refuteFourFit
Scenario: the map can't take the fewest stations that fit
  Given fits is [false, false, false, true]
  When  a test claims stationsPerRow returns 1
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 3. [`rowLength`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L66-L72)

- **Description:** Says how many stations the row that starts at a given station holds: a full row, or the stations left.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:66-70`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L66-L70)

```typescript
export function rowLength(start: number, count: number, perRow: number): number {
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result <= perRow
  //@ ensures start + \result <= count
  //@ ensures \result === perRow || start + \result === count
```

</details>

### Invariants

<details>
<summary>Reading the rows in snake order visits the stations in milestone order, none dropped or repeated</summary>

```mermaid
flowchart LR
    r0["row 0: stations 0, 1, 2"] --> r1["row 1: stations 3, 4, 5"] --> r2["row 2: stations 6, 7"]
```

**Caption:** Eight stations, three a row. Each row starts right after the one before it, and the last row holds the 2 stations left.

**Formal spec**

[`metro-rules.ts:66-70`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L66-L70)

```typescript
export function rowLength(start: number, count: number, perRow: number): number {
  // Reading the rows in snake order visits the stations in milestone order, none dropped or repeated
  //@ ensures \result <= perRow
  //@ ensures start + \result <= count
  //@ ensures \result === perRow || start + \result === count
```

**Tests**

<details>
<summary>Scenario: the first row holds a full row of stations</summary>

```gherkin
@test @proved @spotFullFirstRow
Scenario: the first row holds a full row of stations
  Given 8 stations, 3 a row
  When  rowLength asks how many the row starting at station 0 holds
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: with three a row, the row starting at the seventh of eight stations holds the last two</summary>

```gherkin
@test @proved @spotShortLastRow
Scenario: with three a row, the row starting at the seventh of eight stations holds the last two
  Given 8 stations, 3 a row
  When  rowLength asks how many the row starting at station 6 holds
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: reading the rows in snake order names the stations in milestone order, each once</summary>

```gherkin
@unit @passed
Scenario: reading the rows in snake order names the stations in milestone order, each once
  Given the design's states A and B and a run with a folded move back, in Unicode and ASCII
  When  metroRows draws each at every width from 15 to 120 columns
  Then  reading the label lines in snake order names the eight stations in milestone order, each once
```

</details>

</details>

## 4. [`runsLeft`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L75-L79)

- **Description:** Says whether a row of the map runs right to left, which every second row does.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:75-77`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L75-L77)

```typescript
export function runsLeft(row: number): boolean {
  // Rows alternate: the first runs left to right, the next right to left
  //@ ensures \result <==> row % 2 === 1
```

</details>

### Invariants

<details>
<summary>Rows alternate: the first runs left to right, the next right to left</summary>

```mermaid
flowchart TD
    r0["row 0: intent to plan, left to right"] --> r1["row 1: approval to ship, right to left"] --> r2["row 2: left to right again"]
```

**Caption:** Row 0 runs left to right, row 1 right to left, and row 2 left to right, so the line snakes down the map.

**Formal spec**

[`metro-rules.ts:75-77`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L75-L77)

```typescript
export function runsLeft(row: number): boolean {
  // Rows alternate: the first runs left to right, the next right to left
  //@ ensures \result <==> row % 2 === 1
```

**Tests**

<details>
<summary>Scenario: the first row runs left to right and the second right to left</summary>

```gherkin
@test @proved @spotSecondRowRunsLeft
Scenario: the first row runs left to right and the second right to left
  Given rows 0 and 1
  When  runsLeft is asked about each
  Then  row 0 doesn't run right to left, and row 1 does
```

</details>

</details>

## 5. [`column`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L85-L89)

- **Description:** Gives the column of a station in its row, counted the way the row runs.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:85-87`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L85-L87)

```typescript
export function column(slot: number, perRow: number, leftward: boolean): number {
  // Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap
  //@ ensures \result === (leftward ? 2 + 12 * (perRow - 1 - slot) : 2 + 12 * slot)
```

</details>

### Invariants

<details>
<summary>Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap</summary>

```mermaid
flowchart LR
    subgraph Right["a left-to-right row of 4"]
        a0["slot 0 at 2"] --> a1["slot 1 at 14"] --> a2["slot 2 at 26"] --> a3["slot 3 at 38"]
    end
    subgraph Left["a right-to-left row of 4"]
        b0["slot 0 at 38"] --> b1["slot 1 at 26"] --> b2["slot 2 at 14"] --> b3["slot 3 at 2"]
    end
```

**Caption:** A row of four stations stands at columns 2, 14, 26 and 38. A right-to-left row reaches them from the right, so its slot 1 stands at column 26.

**Formal spec**

[`metro-rules.ts:85-87`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L85-L87)

```typescript
export function column(slot: number, perRow: number, leftward: boolean): number {
  // Each station's column follows the way its row runs, 12 columns from the next, so no two labels, notes or tags of one row overlap
  //@ ensures \result === (leftward ? 2 + 12 * (perRow - 1 - slot) : 2 + 12 * slot)
```

**Tests**

<details>
<summary>Scenario: the second station of a left-to-right row stands at column 14</summary>

```gherkin
@test @proved @spotRightwardColumn
Scenario: the second station of a left-to-right row stands at column 14
  Given a left-to-right row of 4 stations
  When  column asks where slot 1 stands
  Then  it returns 14
```

</details>

<details>
<summary>Scenario: the second station of a right-to-left row of four stands at column 26</summary>

```gherkin
@test @proved @spotLeftwardColumn
Scenario: the second station of a right-to-left row of four stands at column 26
  Given a right-to-left row of 4 stations
  When  column asks where slot 1 stands
  Then  it returns 26
```

</details>

<details>
<summary>Scenario: a right-to-left row can't count its stations from the left</summary>

```gherkin
@test @refuted @refuteLeftwardColumn
Scenario: a right-to-left row can't count its stations from the left
  Given a right-to-left row of 4 stations
  When  a test claims column returns 14 for slot 1
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 6. [`narrowMap`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L95-L99)

- **Description:** Says whether the map is too narrow for its margin and turns, so that every station stands at column 0.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:95-97`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L95-L97)

```typescript
export function narrowMap(width: number): boolean {
  // At the narrowest widths every station's mark stays visible
  //@ ensures \result <==> width < 5
```

</details>

### Invariants

<details>
<summary>At the narrowest widths every station's mark stays visible</summary>

```mermaid
flowchart LR
    w{"width below 5 columns?"}
    w -- yes --> n["narrow map: every station at column 0, no turns"]
    w -- no --> m["stations from column 2, with turns between rows"]
```

**Caption:** At 4 columns or fewer the map stands every station at column 0, so each mark falls in a column the width shows.

**Formal spec**

[`metro-rules.ts:95-97`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L95-L97)

```typescript
export function narrowMap(width: number): boolean {
  // At the narrowest widths every station's mark stays visible
  //@ ensures \result <==> width < 5
```

**Tests**

<details>
<summary>Scenario: at the narrowest widths every station keeps its mark in a column the width shows</summary>

```gherkin
@unit @passed
Scenario: at the narrowest widths every station keeps its mark in a column the width shows
  Given the design's states A and B, and a run whose reviewers sent the contracts back five times
  When  metroRows draws each at every width from 1 to 5 columns
  Then  the station lines show 8 station marks
  And   at 2 columns with the reviewers selected, the first lines read "●…", "✓" and "i…"
```

</details>

</details>

## 7. [`labelRoom`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L105-L111)

- **Description:** Gives how many columns a station's label, note or stage tag may use at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:105-107`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L105-L107)

```typescript
export function labelRoom(width: number): number {
  // A label, note or tag ends a column before the next station, and one station a row still fits
  //@ ensures \result === (width >= 15 ? 11 : (width >= 5 ? width - 4 : (width > 0 ? width : 0)))
```

</details>

### Invariants

<details>
<summary>A label, note or tag ends a column before the next station, and one station a row still fits</summary>

```mermaid
flowchart LR
    w{"width?"}
    w -- "15 or more" --> a["11 columns"]
    w -- "5 to 14" --> b["the width less 4"]
    w -- "1 to 4" --> c["the whole width"]
    w -- "0 or less" --> d["0 columns"]
```

**Caption:** A label gets 11 columns, one less than the 12 between stations, from 15 columns on. At 10 columns it gets 6, and at 2 columns both.

**Formal spec**

[`metro-rules.ts:105-107`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L105-L107)

```typescript
export function labelRoom(width: number): number {
  // A label, note or tag ends a column before the next station, and one station a row still fits
  //@ ensures \result === (width >= 15 ? 11 : (width >= 5 ? width - 4 : (width > 0 ? width : 0)))
```

**Tests**

<details>
<summary>Scenario: a label at 10 columns of width has 6 columns of room</summary>

```gherkin
@test @proved @spotNarrowLabelRoom
Scenario: a label at 10 columns of width has 6 columns of room
  Given a map 10 columns wide
  When  labelRoom gives a label's room
  Then  it returns 6
```

</details>

<details>
<summary>Scenario: on a map 2 columns wide, a label keeps both columns</summary>

```gherkin
@test @proved @spotNarrowMapLabelRoom
Scenario: on a map 2 columns wide, a label keeps both columns
  Given a map 2 columns wide
  When  labelRoom gives a label's room
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: a label on a map 2 columns wide can't lose all its room</summary>

```gherkin
@test @refuted @refuteNarrowMapLabelRoom
Scenario: a label on a map 2 columns wide can't lose all its room
  Given a map 2 columns wide
  When  a test claims labelRoom returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 8. [`stubRoom`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L117-L122)

- **Description:** Gives how many columns a stub or a "+N earlier" fold may use at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:117-119`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L117-L119)

```typescript
export function stubRoom(width: number): number {
  // A stub ends before the turn when one station a row fits
  //@ ensures \result === (width >= 5 ? width - 4 : (width > 0 ? width : 0))
```

</details>

### Invariants

<details>
<summary>A stub ends before the turn when one station a row fits</summary>

```mermaid
flowchart LR
    w{"width?"}
    w -- "5 or more" --> a["the width less 4"]
    w -- "1 to 4" --> b["the whole width"]
    w -- "0 or less" --> c["0 columns"]
```

**Caption:** A stub sits on a line of its own, so it may pass the next station. At 60 columns it gets 56, not a label's 11.

**Formal spec**

[`metro-rules.ts:117-119`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L117-L119)

```typescript
export function stubRoom(width: number): number {
  // A stub ends before the turn when one station a row fits
  //@ ensures \result === (width >= 5 ? width - 4 : (width > 0 ? width : 0))
```

**Tests**

<details>
<summary>Scenario: a stub at 60 columns of width has 56 columns of room</summary>

```gherkin
@test @proved @spotStubRoom
Scenario: a stub at 60 columns of width has 56 columns of room
  Given a map 60 columns wide
  When  stubRoom gives a stub's room
  Then  it returns 56
```

</details>

<details>
<summary>Scenario: a stub's room can't be a label's room</summary>

```gherkin
@test @refuted @refuteStubRoom
Scenario: a stub's room can't be a label's room
  Given a map 60 columns wide
  When  a test claims stubRoom returns 11
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 9. [`turnColumn`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L128-L146)

- **Description:** Gives the column where the line turns between rows, one column past the widest text of the map.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:128-133`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L128-L133)

```typescript
export function turnColumn(ends: number[]): number {
  //@ type k nat
  // Each turn sits past every row's widest text
  //@ ensures forall(i: nat, i < ends.length ==> ends[i] < \result)
  //@ ensures \result >= 3
  //@ ensures \result === 3 || exists(i: nat, i < ends.length && \result === ends[i] + 1)
```

</details>

### Invariants

<details>
<summary>Each turn sits past every row's widest text</summary>

```mermaid
flowchart LR
    e["texts end at 46, 45 and 10"] --> w["the widest ends at 46"] --> t["the line turns at 47"]
```

**Caption:** Texts that end at columns 46, 45 and 10 put the turn at column 47, one past the widest. With every text ending before column 2, the turn is at column 3.

**Formal spec**

[`metro-rules.ts:128-133`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L128-L133)

```typescript
export function turnColumn(ends: number[]): number {
  //@ type k nat
  // Each turn sits past every row's widest text
  //@ ensures forall(i: nat, i < ends.length ==> ends[i] < \result)
  //@ ensures \result >= 3
  //@ ensures \result === 3 || exists(i: nat, i < ends.length && \result === ends[i] + 1)
```

**Tests**

<details>
<summary>Scenario: the line turns one blank column past the widest text, even when another text ends a column before it</summary>

```gherkin
@test @proved @spotTurnPastWidest
Scenario: the line turns one blank column past the widest text, even when another text ends a column before it
  Given texts that end at columns 46, 45 and 10
  When  turnColumn places the turn
  Then  it returns 47
```

</details>

<details>
<summary>Scenario: with every text ending before column 2, the line turns at column 3, past the first station</summary>

```gherkin
@test @proved @spotTurnPastFirstStation
Scenario: with every text ending before column 2, the line turns at column 3, past the first station
  Given one text that ends at column 1
  When  turnColumn places the turn
  Then  it returns 3
```

</details>

<details>
<summary>Scenario: the turn can't touch the widest text</summary>

```gherkin
@test @refuted @refuteTurnPastWidest
Scenario: the turn can't touch the widest text
  Given texts that end at columns 46, 45 and 10
  When  a test claims turnColumn returns 46
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 10. [`fitsWidth`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L149-L153)

- **Description:** Says whether a map whose line turns at a given column fits the width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:149-151`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L149-L151)

```typescript
export function fitsWidth(turn: number, width: number): boolean {
  // No row is wider than the width
  //@ ensures \result <==> turn + 1 <= width
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    t["the line turns at column 47"] --> w{"width at least 48?"}
    w -- yes --> f["fits"]
    w -- no --> n["doesn't fit: try fewer stations a row"]
```

**Caption:** A map whose line turns at column 47 needs 48 columns, since the turn is the widest thing on any row.

**Formal spec**

[`metro-rules.ts:149-151`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L149-L151)

```typescript
export function fitsWidth(turn: number, width: number): boolean {
  // No row is wider than the width
  //@ ensures \result <==> turn + 1 <= width
```

**Tests**

<details>
<summary>Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII</summary>

```gherkin
@unit @passed
Scenario: every line of the map fits its width, at every width from 1 to 120, in Unicode and ASCII
  Given the design's states A and B and a run with a folded move back
  When  metroRows draws each at every width from 1 to 120 columns, in Unicode and ASCII
  Then  no line is longer than its width
```

</details>

</details>

## 11. [`turnAt`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L156-L161)

- **Description:** Gives the column of the turn after a row: the right edge after a left-to-right row, else the left edge.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:156-159`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L156-L159)

```typescript
export function turnAt(row: number, turn: number): number {
  // The line turns down at the end of each row, where the row's run ends
  //@ ensures row % 2 === 0 ==> \result === turn
  //@ ensures row % 2 === 1 ==> \result === 0
```

</details>

### Invariants

<details>
<summary>The line turns down at the end of each row, where the row's run ends</summary>

```mermaid
flowchart TD
    r0["row 0 runs left to right"] -- "turns down at column 47" --> r1["row 1 runs right to left"]
    r1 -- "turns down at column 0" --> r2["row 2 runs left to right"]
```

**Caption:** With the turn at column 47, the line turns down at column 47 after row 0 and at column 0 after row 1.

**Formal spec**

[`metro-rules.ts:156-159`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L156-L159)

```typescript
export function turnAt(row: number, turn: number): number {
  // The line turns down at the end of each row, where the row's run ends
  //@ ensures row % 2 === 0 ==> \result === turn
  //@ ensures row % 2 === 1 ==> \result === 0
```

**Tests**

<details>
<summary>Scenario: a row that runs left to right turns at the right edge, and the next turns at the left edge</summary>

```gherkin
@test @proved @spotTurnAtRight
Scenario: a row that runs left to right turns at the right edge, and the next turns at the left edge
  Given the turn column 47
  When  turnAt gives the turns after rows 0 and 1
  Then  the two turn columns add up to 47
```

</details>

</details>

## 12. [`tagShowsCount`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L167-L171)

- **Description:** Says whether a stage tag has room to show its count as well as its mark and name.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:167-169`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L167-L169)

```typescript
export function tagShowsCount(x: number, bare: number, count: number, nextTag: number, turn: number): boolean {
  // No two tags overlap, and none reaches the turn
  //@ ensures \result <==> (x + bare + count < nextTag && x + bare + count < turn)
```

</details>

### Invariants

<details>
<summary>No two tags overlap, and none reaches the turn</summary>

```mermaid
flowchart LR
    t["tag at 26, 7 wide, count 13 wide"] --> e{"ends before the next tag at 99 and the turn at 46?"}
    e -- "yes" --> c["shows its count"]
    e -- "no: it ends at 46" --> b["drops its count"]
```

**Caption:** A tag at column 26 with its count would end at column 46, the turn's column, so it shows its mark and name alone.

**Formal spec**

[`metro-rules.ts:167-169`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L167-L169)

```typescript
export function tagShowsCount(x: number, bare: number, count: number, nextTag: number, turn: number): boolean {
  // No two tags overlap, and none reaches the turn
  //@ ensures \result <==> (x + bare + count < nextTag && x + bare + count < turn)
```

**Tests**

<details>
<summary>Scenario: a stage tag drops its count when the count would reach the turn</summary>

```gherkin
@test @proved @spotTagDropsCount
Scenario: a stage tag drops its count when the count would reach the turn
  Given a stage tag at column 26, 7 columns wide, with a count 13 columns wide
  And   the next tag at column 99 and the turn at column 46
  When  tagShowsCount checks the tag
  Then  it returns false
```

</details>

</details>

## 13. [`trackLabelGap`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L178-L185)

- **Description:** Picks the gap between stations that holds a side track's label: the middle one.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:178-182`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L178-L182)

```typescript
export function trackLabelGap(span: number): number {
  //@ requires span >= 1
  // A side track's label sits in one gap between two stations, so no line down to a station crosses it
  //@ ensures \result <= span - 1 - \result && span - 1 - \result <= \result + 1
  //@ type before nat
```

</details>

### Invariants

<details>
<summary>A side track's label sits in one gap between two stations, so no line down to a station crosses it</summary>

```mermaid
flowchart LR
    g0["gap 0"] --- g1["gap 1"] --- g2["gap 2: the label"] --- g3["gap 3"] --- g4["gap 4"]
```

**Caption:** A side track five gaps long holds its label in gap 2, its middle gap. Lines run down at the stations, never through a gap.

**Formal spec**

[`metro-rules.ts:178-182`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L178-L182)

```typescript
export function trackLabelGap(span: number): number {
  //@ requires span >= 1
  // A side track's label sits in one gap between two stations, so no line down to a station crosses it
  //@ ensures \result <= span - 1 - \result && span - 1 - \result <= \result + 1
  //@ type before nat
```

**Tests**

<details>
<summary>Scenario: a side track one gap long holds its label in that gap</summary>

```gherkin
@test @proved @spotTrackLabelOnlyGap
Scenario: a side track one gap long holds its label in that gap
  Given a side track 1 gap long
  When  trackLabelGap picks the label's gap
  Then  it returns 0
```

</details>

<details>
<summary>Scenario: a side track five gaps long holds its label in its third gap</summary>

```gherkin
@test @proved @spotTrackLabelMiddleGap
Scenario: a side track five gaps long holds its label in its third gap
  Given a side track 5 gaps long
  When  trackLabelGap picks the label's gap
  Then  it returns 2
```

</details>

<details>
<summary>Scenario: stacked side tracks on one row each run down to the stations they join</summary>

```gherkin
@unit @passed
Scenario: stacked side tracks on one row each run down to the stations they join
  Given a run whose reviewers sent the contracts back five times
  When  metroRows draws it at 40 columns
  Then  the drawing equals the one the test holds, with "+2 earlier" and three stacked side tracks
  And   each side track's lines run down to the contracts and the reviewers
```

</details>

</details>

## 14. [`trackLabelWidth`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L188-L192)

- **Description:** Gives how many columns of a side track's label show between its two corners.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:188-190`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L188-L190)

```typescript
export function trackLabelWidth(a: number, b: number, label: number): number {
  // A side track's label stays between its two corners
  //@ ensures \result === (label < b - a - 1 ? label : b - a - 1)
```

</details>

### Invariants

<details>
<summary>A side track's label stays between its two corners</summary>

```mermaid
flowchart LR
    a["corner at 14"] --- s["11 columns between"] --- b["corner at 26"]
    s --> l9["a label of 9 shows 9"]
    s --> l15["a label of 15 shows 11"]
```

**Caption:** Corners at columns 14 and 26 leave 11 columns between them, so a label shows at most 11 columns.

**Formal spec**

[`metro-rules.ts:188-190`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L188-L190)

```typescript
export function trackLabelWidth(a: number, b: number, label: number): number {
  // A side track's label stays between its two corners
  //@ ensures \result === (label < b - a - 1 ? label : b - a - 1)
```

**Tests**

<details>
<summary>Scenario: a side track's 9-column label shows whole in one gap of 11 columns</summary>

```gherkin
@test @proved @spotTrackLabelShown
Scenario: a side track's 9-column label shows whole in one gap of 11 columns
  Given corners at columns 14 and 26
  And   a label 9 columns long
  When  trackLabelWidth gives the columns shown
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: a side track's label longer than its gap shows 11 columns</summary>

```gherkin
@test @proved @spotTrackLabelCut
Scenario: a side track's label longer than its gap shows 11 columns
  Given corners at columns 14 and 26
  And   a label 15 columns long
  When  trackLabelWidth gives the columns shown
  Then  it returns 11
```

</details>

</details>

## 15. [`trackLabelStart`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L198-L205)

- **Description:** Gives the column where a side track's label starts, centred between its corners.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:198-202`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L198-L202)

```typescript
export function trackLabelStart(a: number, spare: number): number {
  //@ requires spare >= 0
  // A side track's label stays between its corners, centred, with at most one column more on its right than on its left
  //@ ensures (\result - a - 1) <= spare - (\result - a - 1) && spare - (\result - a - 1) <= (\result - a - 1) + 1
  //@ type empty nat
```

</details>

### Invariants

<details>
<summary>A side track's label stays between its corners, centred, with at most one column more on its right than on its left</summary>

```mermaid
flowchart LR
    a["corner at 14"] --> l1["column 15 empty"] --> lab["label from 16"] --> r1["one column empty"]
```

**Caption:** A label that leaves 2 columns of its gap empty starts at column 16, one empty column on each side. With 1 column to spare, the spare column goes on the right.

**Formal spec**

[`metro-rules.ts:198-202`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L198-L202)

```typescript
export function trackLabelStart(a: number, spare: number): number {
  //@ requires spare >= 0
  // A side track's label stays between its corners, centred, with at most one column more on its right than on its left
  //@ ensures (\result - a - 1) <= spare - (\result - a - 1) && spare - (\result - a - 1) <= (\result - a - 1) + 1
  //@ type empty nat
```

**Tests**

<details>
<summary>Scenario: a side track's label between columns 14 and 26, leaving 2 columns empty, starts at column 16</summary>

```gherkin
@test @proved @spotTrackLabelCentred
Scenario: a side track's label between columns 14 and 26, leaving 2 columns empty, starts at column 16
  Given a left corner at column 14
  And   a label that leaves 2 columns empty
  When  trackLabelStart places the label
  Then  it returns 16
```

</details>

<details>
<summary>Scenario: a label that fills its gap starts right after the left corner</summary>

```gherkin
@test @proved @spotTrackLabelFillsGap
Scenario: a label that fills its gap starts right after the left corner
  Given a left corner at column 14
  And   a label that leaves no column empty
  When  trackLabelStart places the label
  Then  it returns 15
```

</details>

<details>
<summary>Scenario: a label that leaves one column of its gap empty puts that column on its right</summary>

```gherkin
@test @proved @spotTrackLabelLeansLeft
Scenario: a label that leaves one column of its gap empty puts that column on its right
  Given a left corner at column 14
  And   a label that leaves 1 column empty
  When  trackLabelStart places the label
  Then  it returns 15
```

</details>

<details>
<summary>Scenario: a label with room to spare can't start at the corner's next column</summary>

```gherkin
@test @refuted @refuteTrackLabelCentred
Scenario: a label with room to spare can't start at the corner's next column
  Given a left corner at column 14
  And   a label that leaves 2 columns empty
  When  a test claims trackLabelStart returns 15
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 16. [`cutKeep`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L211-L217)

- **Description:** Gives how many characters of a text a room keeps, leaving a column for the ellipsis when it cuts the text.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:211-214`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L211-L214)

```typescript
export function cutKeep(length: number, room: number): number {
  // A cut text and its ellipsis stay within their room
  //@ ensures length <= room ==> \result === length
  //@ ensures length > room ==> \result === (room > 1 ? room - 1 : 0)
```

</details>

### Invariants

<details>
<summary>A cut text and its ellipsis stay within their room</summary>

```mermaid
flowchart LR
    t{"text at most as long as its room?"}
    t -- yes --> w["keeps every character"]
    t -- no --> c["keeps one less than the room, 0 when the room is 1 or less, then the ellipsis"]
```

**Caption:** A text of 20 characters in 10 columns keeps 9 and adds the ellipsis. A text of 10 in 10 columns stays whole.

**Formal spec**

[`metro-rules.ts:211-214`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L211-L214)

```typescript
export function cutKeep(length: number, room: number): number {
  // A cut text and its ellipsis stay within their room
  //@ ensures length <= room ==> \result === length
  //@ ensures length > room ==> \result === (room > 1 ? room - 1 : 0)
```

**Tests**

<details>
<summary>Scenario: a text 20 characters long, cut to 10 columns, keeps 9 characters and its ellipsis</summary>

```gherkin
@test @proved @spotCutKeepsAllButOne
Scenario: a text 20 characters long, cut to 10 columns, keeps 9 characters and its ellipsis
  Given a text 20 characters long and a room of 10 columns
  When  cutKeep counts what is kept
  Then  it returns 9
```

</details>

<details>
<summary>Scenario: a text exactly as long as its room is kept whole</summary>

```gherkin
@test @proved @spotCutKeepsWhole
Scenario: a text exactly as long as its room is kept whole
  Given a text 10 characters long and a room of 10 columns
  When  cutKeep counts what is kept
  Then  it returns 10
```

</details>

<details>
<summary>Scenario: a cut text can't keep nothing</summary>

```gherkin
@test @refuted @refuteCutKeepsAllButOne
Scenario: a cut text can't keep nothing
  Given a text 20 characters long and a room of 10 columns
  When  a test claims cutKeep returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 17. [`shownWidth`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L220-L226)

- **Description:** Gives how many columns of a drawn row show at a width.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`metro-rules.ts:220-223`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L220-L223)

```typescript
export function shownWidth(natural: number, width: number): number {
  // No row is wider than the width
  //@ ensures natural <= width ==> \result === natural
  //@ ensures natural > width ==> \result === (width > 0 ? width : 0)
```

</details>

### Invariants

<details>
<summary>No row is wider than the width</summary>

```mermaid
flowchart LR
    r{"row at most as wide as the width?"}
    r -- yes --> a["shows the whole row"]
    r -- no --> b["shows the width, 0 when the width is 0 or less"]
```

**Caption:** A row 30 columns wide at a width of 12 shows its first 12 columns.

**Formal spec**

[`metro-rules.ts:220-223`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L220-L223)

```typescript
export function shownWidth(natural: number, width: number): number {
  // No row is wider than the width
  //@ ensures natural <= width ==> \result === natural
  //@ ensures natural > width ==> \result === (width > 0 ? width : 0)
```

**Tests**

<details>
<summary>Scenario: a row 30 columns wide, shown at 12 columns, shows 12</summary>

```gherkin
@test @proved @spotRowCut
Scenario: a row 30 columns wide, shown at 12 columns, shows 12
  Given a drawn row 30 columns wide and a width of 12
  When  shownWidth counts the columns shown
  Then  it returns 12
```

</details>

<details>
<summary>Scenario: a cut row can't show nothing</summary>

```gherkin
@test @refuted @refuteRowCut
Scenario: a cut row can't show nothing
  Given a drawn row 30 columns wide and a width of 12
  When  a test claims shownWidth returns 0
  Then  LemmaScript refuses that claim
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## The map

**Metro map**:
The /pdd-graph drawing that shows a plan's eight **milestones** as **stations** on one line, which **snakes** down the map when the width is short.
_Avoid_: graph, chart

**Milestone**:
One of a plan's eight stages, numbered 0 to 7: intent, contracts, reviewers, plan, approval, code+proof, security and ship.
_Avoid_: phase, step

**Station**:
A **milestone** drawn on the line: its mark, such as `●`, with its **label** under it, such as `reviewers`, and its **notes** below that.
_Avoid_: node, stop

**Row**:
One run of **stations** across the map. Rows count from 0. With 3 stations a row, row 2 holds stations 6 and 7: security and ship.
_Avoid_: line, lane

**Snake order**:
The order a reader follows the line: row 0 left to right, row 1 right to left, row 2 left to right, and so on.
_Avoid_: zigzag, boustrophedon

**perRow**:
How many **stations** each **row** holds, such as 3. The last row may hold fewer.
_Avoid_: columns, width

**perRowChoice**:
Choice `j` of **perRow**, most first. Choice 0 is 8, and choices 1 to 6 are 6, 5, 4, 3, 2 and 1. Any later choice is 1.
_Avoid_: option

**perRowChoices**:
How many choices of **perRow** there are: 7.
_Avoid_: choice count

**fits**:
For each choice `j`, whether the map fits the width with **perRowChoice** `j` stations a row, such as `[false, true]`. metro.ts works it out with **fitsWidth**.
_Avoid_: fit flags

**Slot**:
A **station**'s place in its **row**, counted from 0 in the order the run reaches it. On a right-to-left row, slot 0 is the rightmost station.
_Avoid_: index, position

**leftward**:
Whether a **row** runs right to left, as **runsLeft** says.
_Avoid_: reversed

**gap**:
The 12 columns from one **station** to the next on a row. Contracts that metro-rules.test.ts proves through write it as 12.
_Avoid_: spacing, pitch

**margin**:
The 2 columns left of a row's first **station**, which hold the **turn** at the left edge. Contracts that metro-rules.test.ts proves through write it as 2.
_Avoid_: indent, padding

**Narrow map**:
A map under 5 columns wide. It stands every **station** at column 0 and draws no **turns**.
_Avoid_: tiny mode, fallback

## Texts on the map

**Label**:
A **station**'s short name under its mark, such as `contracts`.
_Avoid_: caption, title

**Note**:
A line under a **station**'s **label**, such as `⟲ 2 of 5`, `redone ×1`, `⇄ 2 repairs` or `may stop`.
_Avoid_: annotation, badge

**Stage tag**:
The line above a stage's first **station**: the stage's mark and name, such as `● Plan`. Its count, such as `2 of 5 done`, follows when there's room.
_Avoid_: header, group label

**bare**:
How many columns a **stage tag** takes without its count, such as 6 for `● Plan`.
_Avoid_: short width

**count**:
How many columns a **stage tag**'s count takes, such as 13 for `  2 of 5 done` with its two leading spaces.
_Avoid_: tally

**nextTag**:
The column of the nearest **stage tag** to its right on the same **row**, or the **turn**'s column when no tag comes before the turn.
_Avoid_: neighbour

**Turn**:
Where the line goes down from one **row** to the next. It is at the right edge after a left-to-right row, and at column 0 after a right-to-left row.
_Avoid_: bend, corner

**ends**:
The columns where each **label**, **note**, **stage tag** and **stub** of the map ends, such as `[46, 45, 10]`.
_Avoid_: widths

**Side track**:
A move back between two **stations** of one **row**, drawn above that row. It runs from the station it left to the station it redid, with its time: `┏━ ↩ 14:02 ━┓`.
_Avoid_: arc, loop

**Corner**:
One end of a **side track**, at a **station**'s column. Corners at columns 14 and 26 leave 11 columns between them.
_Avoid_: end cap

**span**:
How many **gaps** a **side track** covers, such as 1 from the contracts to the reviewers.
_Avoid_: length

**spare**:
The columns between a **side track**'s **corners** that its label leaves empty, such as 2.
_Avoid_: padding

**Stub**:
A move back between **stations** on different **rows**, drawn above the station it left. It names where it went, such as `↩ to contracts · 16:40`.
_Avoid_: pointer, branch

**Fold**:
The one `+N earlier` line that holds a **station**'s older moves back, past the three most recent, such as `+2 earlier`.
_Avoid_: collapse, overflow

**Room**:
How many columns a text may use, such as 11 for a **label** at 80 columns.
_Avoid_: budget, space

**Ellipsis**:
The character that ends a cut text: `…` in Unicode, `.` in ASCII. It takes one column.
_Avoid_: dots

**natural**:
How many columns a drawn line has before it is cut, its trailing blanks left out, such as 30.
_Avoid_: raw width

**Width**:
The columns the map may use: the panel's inside, which is the terminal's columns less 4, or `--width` when printed. It is at least 1.
_Avoid_: size, columns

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
What every caller must make true, such as `span >= 1`.
_Avoid_: precondition

**//@ pure**:
Marks a function that a contract may call. LemmaScript reads its body as its meaning.
_Avoid_: helper

**//@ type**:
Gives a variable a type in the proof only, such as `nat`. `//@ type at nat` makes the loop's `at` a whole number from 0 up.
_Avoid_: cast

**nat**:
A whole number from 0 up.
_Avoid_: unsigned

**forall**:
"for every": `forall(i: nat, i < fits.length ==> !fits[i])` says no choice fits.
_Avoid_: all

**exists**:
"for some": `exists(i: nat, i < fits.length && fits[i])` says some choice fits.
_Avoid_: any

**<==>**:
"exactly when": `a <==> b` holds when both are true or both are false.
_Avoid_: iff

**==>**:
"if": `a ==> b` means that when `a` holds, `b` holds too.
_Avoid_: implies arrow

**%**:
The remainder after division: `row % 2 === 1` holds for rows 1, 3 and 5.
_Avoid_: mod

## Relationships

- A **metro map** has one **station** per **milestone**, eight in all, on **rows** of **perRow** stations each, the last row possibly shorter.
- Each **row** after the first starts at a **turn**, and **rows** alternate between left to right and right to left.
- A move back is a **side track** when its two **stations** share a **row**, and a **stub** when they don't.
- A **station** has at most one **fold**, above its **side tracks** and **stubs**.
- metroRows asks **stationsPerRow** for **perRow** and then asks the other rules for each column, turn and **room**.

## Flagged ambiguities

- Each title states a promise of the whole map from the design. Each contract states the one number its rule decides. For example, "No row is wider than the width" over **fitsWidth** says only that the **turn** plus 1 is at most the **width**. metro.ts puts the rules together, and its tests check the whole map.
- "Narrow" has two meanings. A **narrow map** is under 5 columns. Between 5 and 14 columns the map keeps its **margin**, and a **label** gets the width less 4.
- `perRowChoice`'s contract states its own definition, so it promises nothing that its body doesn't say. It is there so that `stationsPerRow`'s contract can name it.
- `stationsPerRow` trusts **fits** as given. It never checks the width itself.
- The contracts write 12 for the **gap** and 2 for the **margin**, because LemmaScript carries no constant of metro-rules.ts into another file's proofs.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`metro-rules.ts:24-226`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L24-L226)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. metro.ts passes whole numbers of columns, rows and stations, far below 2^53, and rows from 0 up, where JavaScript's `%` and the proof's agree. → [`metro-rules.ts:66-226`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L66-L226)

**Plain data** *(assumed)*:
The arrays the rules read, **fits** and **ends**, are plain arrays of their declared types, with no getters, setters or proxies. The JavaScript standard library is unchanged. The checker checks this only inside metro-rules.ts. → [`metro-rules.ts:36-146`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro-rules.ts#L36-L146)

**The caller in metro.ts** *(assumed)*:
`metroRows` cuts each **label**, **note** and **stage tag** to **labelRoom** and each **stub** and **fold** to **stubRoom**, through **cutKeep**. For each **perRowChoice**, it places the stations with **rowLength**, **runsLeft** and **column**, or at column 0 on a **narrow map**. It collects the **ends**, takes **turnColumn** and **fitsWidth**, and passes the results to **stationsPerRow**. It draws the turns at **turnAt**, the counts by **tagShowsCount**, and each **side track**'s label by **trackLabelGap**, **trackLabelWidth** and **trackLabelStart**. It cuts each line to **shownWidth**. It passes `trackLabelGap` a span of 1 or more and `trackLabelStart` a spare of 0 or more. Tests draw the map at every width from 1 to 120 in both styles. → [`metro.ts:207-326`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro.ts#L207-L326), [`metro.ts:180-198`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro.ts#L180-L198), [`metro.ts:31-36`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro.ts#L31-L36), [`metro.ts:154-173`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/src/progress/metro.ts#L154-L173), [`progress-metro.test.ts:250-258`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/test/progress-metro.test.ts#L250-L258), [`progress-metro.test.ts:260-274`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/test/progress-metro.test.ts#L260-L274), [`progress-metro.test.ts:276-293`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/test/progress-metro.test.ts#L276-L293), [`progress-metro.test.ts:318-327`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/test/progress-metro.test.ts#L318-L327), [`progress-metro.test.ts:329-353`](https://github.com/githubnext/pdd-kit/blob/c57b0749bc7ee07f96fdde83d3f1b362c9faac46/packages/core/test/progress-metro.test.ts#L329-L353)

</details>
