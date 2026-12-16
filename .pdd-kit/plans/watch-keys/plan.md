# Watch keys Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `LemmaScript`, `keys`, `watch`, `graph` |

# Summary

- **What it does:** Tells the progress panel which action one key from the terminal asks for. g switches between the checklist and the graph, Tab moves to the next plan, and every other key keeps its meaning. The plan also shows watch-rules.ts's three older rules, which this feature leaves unchanged. LemmaScript checked each rule for every input.
- **Entrypoints:**
  - `pdd-kit tool progress watch` → `watchAction`: Names the action that one complete key from the terminal asks for, and leaves every other key to the panel as text.
  - `pdd-kit tool progress watch` → `missingTerminal`: Names each stream that isn't a terminal when watch can't open, and returns an empty string when it can.
  - `pdd-kit tool progress watch` → `screenWindow`: Chooses the panel's lines that fit the terminal's rows and keeps the pointer's row in view.
  - `pdd-kit tool progress open` → `currentSelection`: Lets a picker open a numbered row only while the row still holds the target that the picker showed.

# Entrypoints

## 1. `pdd-kit tool progress watch` → [`watchAction`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L7-L28)

- **Description:** Names the action that one complete key from the terminal asks for, and leaves every other key to the panel as text.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`watch-rules.ts:7-17`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L7-L17)

```typescript
export function watchAction(key: string): WatchAction {
  // Watch recognizes only the arrow, Enter and page sequences, g to switch view, Tab for the next plan, q or Esc to close and Ctrl-C to interrupt
  //@ ensures \result === "up" <==> (key === "[A" || key === "OA")
  //@ ensures \result === "down" <==> (key === "[B" || key === "OB")
  //@ ensures \result === "open" <==> (key === "\r" || key === "\n" || key === "OM")
  //@ ensures \result === "page-up" <==> key === "[5~"
  //@ ensures \result === "page-down" <==> key === "[6~"
  //@ ensures \result === "switch-view" <==> key === "g"
  //@ ensures \result === "next-plan" <==> key === "\t"
  //@ ensures \result === "close" <==> (key === "" || key === "q")
  //@ ensures \result === "interrupt" <==> key === ""
```

</details>

### Invariants

<details>
<summary>Watch recognizes only the arrow, Enter and page sequences, g to switch view, Tab for the next plan, q or Esc to close and Ctrl-C to interrupt</summary>

```mermaid
flowchart LR
    key["one key from the terminal"] --> which{"which key?"}
    which -- "g" --> sv["switch-view"]
    which -- "Tab" --> np["next-plan"]
    which -- "q or Esc" --> cl["close"]
    which -- "Ctrl-C" --> it["interrupt"]
    which -- "arrows, Enter, Page Up, Page Down" --> mv["up, down, open, page-up, page-down"]
    which -- "G, Alt-g, Shift-Tab, Alt-q, any other" --> ot["other: text for the panel"]
```

**Caption:** Each key the rule names has exactly one action. A capital G, Alt-g, Shift-Tab and Alt-q are other keys, so the panel gets them as text.

**Formal spec**

[`watch-rules.ts:7-17`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L7-L17)

```typescript
export function watchAction(key: string): WatchAction {
  // Watch recognizes only the arrow, Enter and page sequences, g to switch view, Tab for the next plan, q or Esc to close and Ctrl-C to interrupt
  //@ ensures \result === "up" <==> (key === "[A" || key === "OA")
  //@ ensures \result === "down" <==> (key === "[B" || key === "OB")
  //@ ensures \result === "open" <==> (key === "\r" || key === "\n" || key === "OM")
  //@ ensures \result === "page-up" <==> key === "[5~"
  //@ ensures \result === "page-down" <==> key === "[6~"
  //@ ensures \result === "switch-view" <==> key === "g"
  //@ ensures \result === "next-plan" <==> key === "\t"
  //@ ensures \result === "close" <==> (key === "" || key === "q")
  //@ ensures \result === "interrupt" <==> key === ""
```

**Tests**

<details>
<summary>Scenario: the Up arrow moves up</summary>

```gherkin
@test @proved @spotUp
Scenario: the Up arrow moves up
  Given the key Esc [ A, the Up arrow
  When  watchAction reads it
  Then  it returns "up"
```

</details>

<details>
<summary>Scenario: the Up arrow in application mode moves up too</summary>

```gherkin
@test @proved @spotUpApplication
Scenario: the Up arrow in application mode moves up too
  Given the key Esc O A, the Up arrow in application mode
  When  watchAction reads it
  Then  it returns "up"
```

</details>

<details>
<summary>Scenario: the Down arrow moves down</summary>

```gherkin
@test @proved @spotDown
Scenario: the Down arrow moves down
  Given the key Esc [ B, the Down arrow
  When  watchAction reads it
  Then  it returns "down"
```

</details>

<details>
<summary>Scenario: the Down arrow in application mode moves down too</summary>

```gherkin
@test @proved @spotDownApplication
Scenario: the Down arrow in application mode moves down too
  Given the key Esc O B, the Down arrow in application mode
  When  watchAction reads it
  Then  it returns "down"
```

</details>

<details>
<summary>Scenario: Enter opens the selected row</summary>

```gherkin
@test @proved @spotEnter
Scenario: Enter opens the selected row
  Given the key Enter, a carriage return
  When  watchAction reads it
  Then  it returns "open"
```

</details>

<details>
<summary>Scenario: a newline opens, as Enter does</summary>

```gherkin
@test @proved @spotNewline
Scenario: a newline opens, as Enter does
  Given the key newline
  When  watchAction reads it
  Then  it returns "open"
```

</details>

<details>
<summary>Scenario: the keypad's Enter opens, as Enter does</summary>

```gherkin
@test @proved @spotKeypadEnter
Scenario: the keypad's Enter opens, as Enter does
  Given the key Esc O M, the keypad's Enter
  When  watchAction reads it
  Then  it returns "open"
```

</details>

<details>
<summary>Scenario: Page Up moves up a page</summary>

```gherkin
@test @proved @spotPageUp
Scenario: Page Up moves up a page
  Given the key Esc [ 5 ~, Page Up
  When  watchAction reads it
  Then  it returns "page-up"
```

</details>

<details>
<summary>Scenario: Page Down moves down a page</summary>

```gherkin
@test @proved @spotPageDown
Scenario: Page Down moves down a page
  Given the key Esc [ 6 ~, Page Down
  When  watchAction reads it
  Then  it returns "page-down"
```

</details>

<details>
<summary>Scenario: g switches between the checklist and the graph</summary>

```gherkin
@test @proved @spotSwitchView
Scenario: g switches between the checklist and the graph
  Given the key g
  When  watchAction reads it
  Then  it returns "switch-view"
```

</details>

<details>
<summary>Scenario: Tab moves to the next plan</summary>

```gherkin
@test @proved @spotNextPlan
Scenario: Tab moves to the next plan
  Given the key Tab
  When  watchAction reads it
  Then  it returns "next-plan"
```

</details>

<details>
<summary>Scenario: a capital G is text, not the switch-view key</summary>

```gherkin
@test @proved @spotCapitalG
Scenario: a capital G is text, not the switch-view key
  Given the key G
  When  watchAction reads it
  Then  it returns "other"
```

</details>

<details>
<summary>Scenario: Alt-g is one key, not the switch-view key</summary>

```gherkin
@test @proved @spotAltG
Scenario: Alt-g is one key, not the switch-view key
  Given the key Esc g, which is Alt-g
  When  watchAction reads it
  Then  it returns "other"
```

</details>

<details>
<summary>Scenario: Shift-Tab is not the next-plan key</summary>

```gherkin
@test @proved @spotShiftTab
Scenario: Shift-Tab is not the next-plan key
  Given the key Esc [ Z, which is Shift-Tab
  When  watchAction reads it
  Then  it returns "other"
```

</details>

<details>
<summary>Scenario: Alt-q is one key, not a request to close</summary>

```gherkin
@test @proved @spotAltQ
Scenario: Alt-q is one key, not a request to close
  Given the key Esc q, which is Alt-q
  When  watchAction reads it
  Then  it returns "other"
```

</details>

<details>
<summary>Scenario: q closes</summary>

```gherkin
@test @proved @spotQ
Scenario: q closes
  Given the key q
  When  watchAction reads it
  Then  it returns "close"
```

</details>

<details>
<summary>Scenario: Esc on its own closes</summary>

```gherkin
@test @proved @spotEsc
Scenario: Esc on its own closes
  Given the key Esc alone
  When  watchAction reads it
  Then  it returns "close"
```

</details>

<details>
<summary>Scenario: Ctrl-C interrupts</summary>

```gherkin
@test @proved @spotInterrupt
Scenario: Ctrl-C interrupts
  Given the key Ctrl-C
  When  watchAction reads it
  Then  it returns "interrupt"
```

</details>

<details>
<summary>Scenario: a capital G can't switch view</summary>

```gherkin
@test @refuted @refuteCapitalG
Scenario: a capital G can't switch view
  Given the key G
  When  a test claims watchAction returns "switch-view"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: Alt-g can't switch view</summary>

```gherkin
@test @refuted @refuteAltG
Scenario: Alt-g can't switch view
  Given the key Esc g
  When  a test claims watchAction returns "switch-view"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: Shift-Tab can't move to the next plan</summary>

```gherkin
@test @refuted @refuteShiftTab
Scenario: Shift-Tab can't move to the next plan
  Given the key Esc [ Z
  When  a test claims watchAction returns "next-plan"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: Alt-q can't close</summary>

```gherkin
@test @refuted @refuteAltQ
Scenario: Alt-q can't close
  Given the key Esc q
  When  a test claims watchAction returns "close"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: the keypad's Enter can't be text</summary>

```gherkin
@test @refuted @refuteKeypadEnter
Scenario: the keypad's Enter can't be text
  Given the key Esc O M
  When  a test claims watchAction returns "other"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: Esc on its own can't be text</summary>

```gherkin
@test @refuted @refuteEsc
Scenario: Esc on its own can't be text
  Given the key Esc alone
  When  a test claims watchAction returns "other"
  Then  LemmaScript refuses that claim
```

</details>

<details>
<summary>Scenario: Ctrl-C can't only close</summary>

```gherkin
@test @refuted @refuteInterrupt
Scenario: Ctrl-C can't only close
  Given the key Ctrl-C
  When  a test claims watchAction returns "close"
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 2. `pdd-kit tool progress watch` → [`missingTerminal`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L31-L39)

- **Description:** Names each stream that isn't a terminal when watch can't open, and returns an empty string when it can.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`watch-rules.ts:31-36`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L31-L36)

```typescript
export function missingTerminal(inputTTY: boolean, outputTTY: boolean): string {
  // Watch opens only with two terminals and names each missing side otherwise
  //@ ensures \result === "" <==> (inputTTY && outputTTY)
  //@ ensures \result === "input isn't one" <==> (!inputTTY && outputTTY)
  //@ ensures \result === "output isn't one" <==> (inputTTY && !outputTTY)
  //@ ensures \result === "input and output aren't terminals" <==> (!inputTTY && !outputTTY)
```

</details>

### Invariants

<details>
<summary>Watch opens only with two terminals and names each missing side otherwise</summary>

```mermaid
flowchart LR
    tty["input and output"] --> both{"both terminals?"}
    both -- yes --> open["empty string: watch opens"]
    both -- "output is a pipe" --> out["output isn't one"]
    both -- "input is a pipe" --> inp["input isn't one"]
    both -- "neither" --> none["input and output aren't terminals"]
```

**Caption:** Watch opens only when both streams are terminals. Otherwise the refusal names the stream or streams that aren't.

**Formal spec**

[`watch-rules.ts:31-36`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L31-L36)

```typescript
export function missingTerminal(inputTTY: boolean, outputTTY: boolean): string {
  // Watch opens only with two terminals and names each missing side otherwise
  //@ ensures \result === "" <==> (inputTTY && outputTTY)
  //@ ensures \result === "input isn't one" <==> (!inputTTY && outputTTY)
  //@ ensures \result === "output isn't one" <==> (inputTTY && !outputTTY)
  //@ ensures \result === "input and output aren't terminals" <==> (!inputTTY && !outputTTY)
```

**Tests**

<details>
<summary>Scenario: two terminals let watch open</summary>

```gherkin
@test @proved @spotBothTerminals
Scenario: two terminals let watch open
  Given the input and the output are terminals
  When  missingTerminal checks them
  Then  it returns an empty string
```

</details>

<details>
<summary>Scenario: a pipe for the output refuses watch even when the keys come from a terminal</summary>

```gherkin
@test @proved @spotPipedOutput
Scenario: a pipe for the output refuses watch even when the keys come from a terminal
  Given the input is a terminal and the output is a pipe
  When  missingTerminal checks them
  Then  it returns "output isn't one"
```

</details>

<details>
<summary>Scenario: keys from a pipe refuse watch even when the output is a terminal</summary>

```gherkin
@test @proved @spotPipedInput
Scenario: keys from a pipe refuse watch even when the output is a terminal
  Given the input is a pipe and the output is a terminal
  When  missingTerminal checks them
  Then  it returns "input isn't one"
```

</details>

<details>
<summary>Scenario: with neither side a terminal, watch names both</summary>

```gherkin
@test @proved @spotNoTerminals
Scenario: with neither side a terminal, watch names both
  Given the input and the output are pipes
  When  missingTerminal checks them
  Then  it returns "input and output aren't terminals"
```

</details>

<details>
<summary>Scenario: a pipe for the output can't let watch open</summary>

```gherkin
@test @refuted @refutePipedOutput
Scenario: a pipe for the output can't let watch open
  Given the input is a terminal and the output is a pipe
  When  a test claims missingTerminal returns an empty string
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 3. `pdd-kit tool progress watch` → [`screenWindow`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L45-L62)

- **Description:** Chooses the panel's lines that fit the terminal's rows and keeps the pointer's row in view.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`watch-rules.ts:45-56`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L45-L56)

```typescript
export function screenWindow(count: number, rows: number, at: number): ScreenWindow {
  //@ requires count >= 0
  //@ requires at === -1 || (at >= 0 && at < count - 2)
  // Watch shows all lines that fit or just the prefix below three rows; otherwise it keeps both edges and scrolls only enough to show the pointer
  //@ ensures \result.framed <==> (count > rows && rows >= 3)
  //@ ensures 0 <= \result.start && \result.start <= \result.end && \result.end <= count
  //@ ensures \result.end - \result.start + (\result.framed ? 2 : 0) === (rows < 0 ? 0 : rows < count ? rows : count)
  //@ ensures !\result.framed ==> \result.start === 0
  //@ ensures \result.framed ==> \result.start >= 1 && \result.end < count && \result.end - \result.start === rows - 2
  //@ ensures \result.framed && at < rows - 2 ==> \result.start === 1
  //@ ensures \result.framed && at >= rows - 2 ==> \result.end === at + 2
  //@ ensures at >= 0 ==> ((\result.start <= at + 1 && at + 1 < \result.end) <==> (rows >= 3 || at + 1 < rows))
```

</details>

### Invariants

<details>
<summary>Watch shows all lines that fit or just the prefix below three rows; otherwise it keeps both edges and scrolls only enough to show the pointer</summary>

```mermaid
flowchart TD
    fit{"count at most rows?"}
    fit -- yes --> all["all lines: start 0, end count"]
    fit -- no --> small{"rows below 3?"}
    small -- yes --> prefix["the first rows lines"]
    small -- no --> framed["framed: both edges, then rows - 2 body lines that hold the pointer"]
```

**Caption:** A panel of 7 lines on 3 rows is framed: its first and last lines, and one body line, the pointer's at line 5.

**Formal spec**

[`watch-rules.ts:45-56`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L45-L56)

```typescript
export function screenWindow(count: number, rows: number, at: number): ScreenWindow {
  //@ requires count >= 0
  //@ requires at === -1 || (at >= 0 && at < count - 2)
  // Watch shows all lines that fit or just the prefix below three rows; otherwise it keeps both edges and scrolls only enough to show the pointer
  //@ ensures \result.framed <==> (count > rows && rows >= 3)
  //@ ensures 0 <= \result.start && \result.start <= \result.end && \result.end <= count
  //@ ensures \result.end - \result.start + (\result.framed ? 2 : 0) === (rows < 0 ? 0 : rows < count ? rows : count)
  //@ ensures !\result.framed ==> \result.start === 0
  //@ ensures \result.framed ==> \result.start >= 1 && \result.end < count && \result.end - \result.start === rows - 2
  //@ ensures \result.framed && at < rows - 2 ==> \result.start === 1
  //@ ensures \result.framed && at >= rows - 2 ==> \result.end === at + 2
  //@ ensures at >= 0 ==> ((\result.start <= at + 1 && at + 1 < \result.end) <==> (rows >= 3 || at + 1 < rows))
```

**Tests**

<details>
<summary>Scenario: an empty panel has no rows or edges to draw</summary>

```gherkin
@test @proved @spotEmptyPanel
Scenario: an empty panel has no rows or edges to draw
  Given a panel of 0 lines, 0 rows and no pointer
  When  screenWindow chooses the lines
  Then  it isn't framed, and start and end are 0
```

</details>

<details>
<summary>Scenario: a panel that fits exactly is one unbroken slice</summary>

```gherkin
@test @proved @spotExactFit
Scenario: a panel that fits exactly is one unbroken slice
  Given a panel of 5 lines, 5 rows and the pointer at body line 2
  When  screenWindow chooses the lines
  Then  it isn't framed, start is 0 and end is 5
```

</details>

<details>
<summary>Scenario: a two-row terminal shows only the first lines even when the pointer is below them</summary>

```gherkin
@test @proved @spotTinyScreen
Scenario: a two-row terminal shows only the first lines even when the pointer is below them
  Given a panel of 5 lines, 2 rows and the pointer at body line 2
  When  screenWindow chooses the lines
  Then  it isn't framed, start is 0 and end is 2
```

</details>

<details>
<summary>Scenario: without a pointer a clipped panel starts at its first body line</summary>

```gherkin
@test @proved @spotNoPointer
Scenario: without a pointer a clipped panel starts at its first body line
  Given a panel of 8 lines, 4 rows and no pointer
  When  screenWindow chooses the lines
  Then  it is framed, start is 1 and end is 3
```

</details>

<details>
<summary>Scenario: one body line between the edges shows the last pointer, not the footer twice</summary>

```gherkin
@test @proved @spotLastPointer
Scenario: one body line between the edges shows the last pointer, not the footer twice
  Given a panel of 7 lines, 3 rows and the pointer at body line 4
  When  screenWindow chooses the lines
  Then  it is framed, start is 5 and end is 6
```

</details>

<details>
<summary>Scenario: the last pointer can't be hidden</summary>

```gherkin
@test @refuted @refuteLastPointer
Scenario: the last pointer can't be hidden
  Given a panel of 7 lines, 3 rows and the pointer at body line 4
  When  a test claims the window isn't framed from 5 to 6
  Then  LemmaScript refuses that claim
```

</details>

</details>

## 4. `pdd-kit tool progress open` → [`currentSelection`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L65-L69)

- **Description:** Lets a picker open a numbered row only while the row still holds the target that the picker showed.

### Formal Spec

<details>
<summary>Formal spec</summary>

[`watch-rules.ts:65-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L65-L67)

```typescript
export function currentSelection(hasExpected: boolean, expected: string, actual: string): boolean {
  // Opening a numbered row with an expected target requires the current target to match it
  //@ ensures \result <==> (!hasExpected || expected === actual)
```

</details>

### Invariants

<details>
<summary>Opening a numbered row with an expected target requires the current target to match it</summary>

```mermaid
flowchart LR
    ask["open row 3"] --> has{"the picker gave a target?"}
    has -- no --> yes1["opens row 3"]
    has -- yes --> same{"row 3 still holds a12e?"}
    same -- yes --> yes2["opens row 3"]
    same -- no --> no["refused: the selected row changed"]
```

**Caption:** A picker that showed target a12e opens row 3 only while row 3 still holds a12e. A plain numbered open has no target to match.

**Formal spec**

[`watch-rules.ts:65-67`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L65-L67)

```typescript
export function currentSelection(hasExpected: boolean, expected: string, actual: string): boolean {
  // Opening a numbered row with an expected target requires the current target to match it
  //@ ensures \result <==> (!hasExpected || expected === actual)
```

**Tests**

<details>
<summary>Scenario: without a picker a numbered open takes the current row</summary>

```gherkin
@test @proved @spotNoExpectation
Scenario: without a picker a numbered open takes the current row
  Given no expected target, and the row holds a12e
  When  currentSelection checks the row
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a picker can open the same target it showed</summary>

```gherkin
@test @proved @spotSameSelection
Scenario: a picker can open the same target it showed
  Given the expected target a12e, and the row holds a12e
  When  currentSelection checks the row
  Then  it returns true
```

</details>

<details>
<summary>Scenario: a number that now points to another target can't open it for the picker</summary>

```gherkin
@test @proved @spotChangedSelection
Scenario: a number that now points to another target can't open it for the picker
  Given the expected target a12f, and the row holds a12e
  When  currentSelection checks the row
  Then  it returns false
```

</details>

<details>
<summary>Scenario: a changed target can't open</summary>

```gherkin
@test @refuted @refuteChangedSelection
Scenario: a changed target can't open
  Given the expected target a12f, and the row holds a12e
  When  a test claims currentSelection returns true
  Then  LemmaScript refuses that claim
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Keys and actions

**Key**:
One complete key as the terminal sends it, after watch.ts's `splitKeys` cuts the input into keys. The Up arrow is the three characters Esc, `[` and `A`.
_Avoid_: keystroke, input

**Esc**:
The character with code 27. Alone, it is the Esc key. Before another key, it makes that key one Alt key: Esc then `q` is Alt-q.
_Avoid_: escape prefix

**Application mode**:
A cursor mode a terminal can switch to, in which the Up arrow sends Esc `O` `A` in place of Esc `[` `A`.
_Avoid_: keypad mode

**Ctrl-C**:
The character with code 3.
_Avoid_: break

**WatchAction**:
The action a **key** asks for: `"up"`, `"down"`, `"open"`, `"page-up"`, `"page-down"`, `"switch-view"`, `"next-plan"`, `"close"`, `"interrupt"` or `"other"`.
_Avoid_: command, key code

**switch-view**:
The action that switches the panel between the checklist and the graph. Only `g` asks for it.
_Avoid_: toggle

**next-plan**:
The action that moves the panel to the next plan of the request. Only Tab asks for it.
_Avoid_: next tab

**other**:
Every **key** that names no other action. The panel reads it as text.
_Avoid_: unknown, ignored

## Screen and selection

**inputTTY**:
Whether watch reads its keys from a terminal. A pipe makes it `false`.
_Avoid_: interactive

**outputTTY**:
Whether watch draws to a terminal. A pipe or a file makes it `false`.
_Avoid_: screen flag

**ScreenWindow**:
The part of the panel's lines to show: `{ framed: true, start: 5, end: 6 }` shows lines 5 up to 6, between the first and last lines.
_Avoid_: viewport, slice

**framed**:
Whether a **ScreenWindow** adds the panel's first and last lines around its body lines.
_Avoid_: boxed

**count**:
How many lines the panel has, its first and last lines included, such as 7.
_Avoid_: height

**rows**:
How many rows the terminal has, such as 3.
_Avoid_: lines, height

**at**:
The pointer's line among the body lines between the first and last lines, or -1 when no pointer was found.
_Avoid_: cursor

**Expected target**:
The target a picker showed for a numbered row, such as `a12e`. `hasExpected` says whether a picker gave one.
_Avoid_: selection id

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
What the function promises about `\result`, the value it returns, for every key.
_Avoid_: postcondition

**<==>**:
"exactly when": `\result === "switch-view" <==> key === "g"` says the result is `"switch-view"` for `g` and for no other key.
_Avoid_: iff

## Relationships

- Each **key** has exactly one **WatchAction**, and nine of the ten actions each have a fixed set of keys.
- A **key** that is in none of the nine sets is **other**.
- The tests in watch-rules.test.ts call `watchAction` itself, so each one holds through its contract alone.

## Flagged ambiguities

- "g" means the lower-case letter only. A capital G and Alt-g are **other**.
- "Tab" means the character with code 9 only. Shift-Tab, which the terminal sends as Esc `[` `Z`, is **other**.
- The contract writes Esc and Ctrl-C as the characters themselves, which most editors show as nothing. They sit inside the quotes of the up, down, open, page-up, page-down, close and interrupt clauses.
- This feature changes `watchAction` alone. The other rules in watch-rules.ts, `missingTerminal`, `screenWindow` and `currentSelection`, came with their proofs in #662, and this feature leaves them unchanged. The plan shows them because their tests share watch-rules.test.ts with the key tests.

## Trusted Computing Base

**lsc-translation** *(assumed)*:
LemmaScript's translator writes Lean that means what the TypeScript means, control characters in strings included. Nothing checks this translation. The Node tests run the same tests on the TypeScript. → [`watch-rules.ts:7-28`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L7-L28)

**Numbers are whole numbers** *(assumed)*:
The proofs read each `number` as a whole number of any size. `watchAction` does no arithmetic. `screenWindow` adds and subtracts line counts, which stay exact for any terminal's size. → [`watch-rules.ts:45-62`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L45-L62)

**Plain data** *(assumed)*:
The values the rules read from their callers are plain strings, booleans and numbers, and the JavaScript standard library is unchanged. The checker checks this only inside watch-rules.ts. → [`watch-rules.ts:7-28`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch-rules.ts#L7-L28)

**The callers in watch.ts** *(assumed)*:
`splitKeys` cuts the terminal's input into whole keys. `panelKeyOf` hands every action but close, interrupt and other to the panel, and the panel switches view on switch-view and moves on from the plan shown, or from the last plan Tab chose while that plan is still in the record, on next-plan while a plan is shown. A p that watchAction calls other reaches the panel, which reads it as the PanelKey paste. Ctrl-C ends the watch, and close goes back or closes. `screenLines` finds the pointer's line and passes a whole number of rows to `screenWindow`. `watchRefusal` refuses watch with `missingTerminal`'s words. The tests in progress-watch.test.ts and the panel's own tests cover these calls. → [`watch.ts:77-84`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch.ts#L77-L84), [`watch.ts:101-105`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch.ts#L101-L105), [`watch.ts:60-66`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch.ts#L60-L66), [`watch.ts:183-187`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/watch.ts#L183-L187), [`view.ts:495-507`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/view.ts#L495-L507)

**The key readers in Atomic and Pi** *(assumed)*:
Atomic and Pi don't call `watchAction`. Their `panelKeyOf` reads the arrows, Enter, Page Up, Page Down, g, Tab, j, k and p through `matchesKey`, and `isClose` reads Esc and q the same way. So the Kitty keyboard protocol's forms of these keys work too, such as Esc `[` `1` `0` `3` `u` for g. Atomic's tests cover g, j, k and q in that form, and Pi's cover g, j and k. → [`atomic-extension/index.ts:20-21`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/atomic-extension/index.ts#L20-L21), [`atomic-extension/index.ts:85`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/atomic-extension/index.ts#L85), [`pi-extension/index.ts:20-21`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/pi-extension/index.ts#L20-L21), [`pi-extension/index.ts:87`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/pi-extension/index.ts#L87), [`atomic-extension/test/extension.test.ts:166-229`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/atomic-extension/test/extension.test.ts#L166-L229), [`pi-extension/test/extension.test.ts:166-203`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/apps/pi-extension/test/extension.test.ts#L166-L203)

**The caller in progress-cli.ts** *(assumed)*:
`open` passes whether the picker gave a target, that target, and the digest of the row's current target to `currentSelection`. It refuses the open when the result is false. → [`progress-cli.ts:386-389`](https://github.com/githubnext/pdd-kit/blob/8c58974a1f6ee5e755383d09bcb7b2e5f66190c9/packages/core/src/progress/progress-cli.ts#L386-L389)

</details>
