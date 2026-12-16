# Status Panel Specification

| Author(s) | Tags |
| --- | --- |
| Disa Mhembere | `progress`, `selection`, `preview`, `chat` |

# Summary

- **What it does:** Shows the selected step, move back or answer in the checklist or the graph while the list changes and chat reads finish. TLC checks a bounded model, not the TypeScript.
- **Entrypoints:**
  - `progressPanel(cwd, host)` → `progressPanel`: The panel lets you choose a row, open its preview or its earlier moves back, switch between the checklist and the graph, go back or paste its link.
  - `Atomic /pdd-status`, `Pi /pdd-status` → `pddKit`, `pddKit`: Both commands open the panel over the chat when the session has a terminal interface.
  - `Atomic /pdd-graph`, `Pi /pdd-graph` → `pddKit`, `pddKit`: Both commands open the same panel on the graph over the chat when the session has a terminal interface.
  - `OpenCode 1 /pdd-status` → `registerStatusDialog`: The command lists recorded steps and answers, shows the selected card and returns to the list on confirmation.

# Entrypoints

## 1. `progressPanel(cwd, host)` → [`progressPanel`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/view.ts#L373-L500)

- **Description:** The panel lets you choose a row, open its preview or its earlier moves back, switch between the checklist and the graph, go back or paste its link.

### Formal Model

<details>
<summary>Formal model</summary>

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:12-26`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L12-L26)

```tla
\* Arrows stop at list ends and reloads keep a surviving key or select the last step that isn't a move back, then the first answer if no step remains.
Selection(p, e, q) ==
    /\ q.rows = (IF e[1] = "load" THEN e[2] ELSE p.rows)
    /\ IF q.rows = <<>> THEN q.selected = ""
       ELSE LET i == Point(q.rows, q.selected)
                old == At(q.rows, p.selected)
            IN /\ At(q.rows, q.selected) # {}
               /\ IF old = {} THEN
                      IF q.rows = <<"answer">> THEN i = 1
                      ELSE q.rows[i] \notin {"answer"} \cup Moves /\ (\A j \in DOMAIN q.rows : j > i => q.rows[j] \in {"answer"} \cup Moves)
                  ELSE IF p.target = "" /\ e[1] \in {"up", "down"} THEN
                      LET j == Point(p.rows, p.selected)
                          next == IF e[1] = "up" THEN j - 1 ELSE j + 1
                      IN i = (IF next \in DOMAIN p.rows THEN next ELSE j)
                  ELSE q.selected = p.selected
```

[`StatusPanelSpec.tla:28-42`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L28-L42)

```tla
\* Enter opens the selected recording even on a reused key, and only that preview's read can change its chat before Escape returns to the list.
Preview(p, e, q) ==
    /\ q.visible.card = q.target
    /\ IF p.target = "" /\ p.selected # "" /\ p.selected \notin Folds /\ e[1] = "enter" THEN
           LET t == p.rows[Point(p.rows, p.selected)]
           IN /\ q.target = t
              /\ IF t \notin Places THEN q.visible.chat = "unreachable"
                 ELSE IF p.cache[t].chat \in {"none", "loading"} THEN
                     q.visible.chat = "loading" /\ q.visible.ticket = Len(p.jobs) + 1
                 ELSE q.visible = p.cache[t]
       ELSE IF e[1] = "esc" THEN q.target = ""
       ELSE /\ q.target = p.target
            /\ IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ e[2] = p.visible.ticket THEN
                   q.visible.chat = e[1] /\ q.visible.ticket = 0
               ELSE q.visible = p.visible
```

[`StatusPanelSpec.tla:44-49`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L44-L49)

```tla
\* Only p in a linked preview pastes its link on close, and callbacks after disposal leave the display and cache unchanged.
Exit(p, e, q) ==
    LET paste == e[1] = "p" /\ p.target \in Places
    IN /\ q.pasted = (IF paste THEN p.target ELSE p.pasted)
       /\ (q.closed <=> p.closed \/ paste \/ e[1] = "dispose" \/ (e[1] = "esc" /\ p.target = ""))
       /\ (p.closed => <<q.rows, q.selected, q.visible, q.cache, q.view, q.expanded>> = <<p.rows, p.selected, p.visible, p.cache, p.view, p.expanded>>)
```

[`StatusPanelSpec.tla:51-62`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L51-L62)

```tla
Latest(p, t, i) ==
    /\ p.jobs[i].target = t
    /\ \A j \in DOMAIN p.jobs : j > i => p.jobs[j].target # t

\* Only the latest opening that starts a search for a recording can save its result, even while another recording is open.
Cache(p, e, q) ==
    /\ (e[1] = "import" => (q.jobs[e[2]].stage = "root" <=> ~p.closed /\ p.visible.ticket = e[2]))
    /\ \A t \in Places :
        IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ Latest(p, t, e[2]) THEN
            q.cache[t] = [card |-> t, chat |-> e[1], ticket |-> 0]
        ELSE IF Len(q.jobs) > Len(p.jobs) /\ q.target = t THEN q.cache[t] = q.visible
        ELSE q.cache[t] = p.cache[t]
```

[`StatusPanelSpec.tla:64-67`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L64-L67)

```tla
\* Switching view with g, either way, keeps the same item selected and changes nothing else.
View(p, e, q) ==
    IF e[1] = "g" THEN q = (IF p.target = "" THEN [p EXCEPT !.view = Other(p.view)] ELSE p)
    ELSE q.view = p.view
```

[`StatusPanelSpec.tla:69-74`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L69-L74)

```tla
\* Enter on a +N earlier row opens or folds its earlier moves back, opens no preview and keeps the selection on that row.
Fold(p, e, q) ==
    IF p.target = "" /\ p.selected \in Folds /\ e[1] = "enter" THEN
        /\ q.expanded = (IF p.selected \in p.expanded THEN p.expanded \ {p.selected} ELSE p.expanded \cup {p.selected})
        /\ q.selected = p.selected /\ q.target = "" /\ q.visible = p.visible /\ q.jobs = p.jobs
    ELSE q.expanded = p.expanded
```

[`MCStatusPanel.tla:5-18`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/MCStatusPanel.tla#L5-L18)

```tla
TypeOK ==
    /\ s.rows \in Lists /\ s.closed \in BOOLEAN /\ s.pasted \in Linked \cup {""}
    /\ s.visible.chat \in {"none", "loading", "found", "unreachable"}
    /\ s.visible.ticket \in 0..Len(s.jobs) /\ Len(s.jobs) <= MaxReads
    /\ \A t \in Linked : s.cache[t] = Empty \/ s.cache[t].card = t
    /\ \A i \in DOMAIN s.jobs : s.jobs[i].stage \in {"import", "root", "read", "done"}
    /\ s.view \in Views /\ s.expanded \subseteq Folds

PanelSelection == \A e \in Events(s) : Intent!Selection(s, e, Step(s, e))
PanelPreview == \A e \in Events(s) : Intent!Preview(s, e, Step(s, e))
PanelExit == \A e \in Events(s) : Intent!Exit(s, e, Step(s, e))
PanelCache == \A e \in Events(s) : Intent!Cache(s, e, Step(s, e))
PanelView == \A e \in Events(s) : Intent!View(s, e, Step(s, e))
PanelFold == \A e \in Events(s) : Intent!Fold(s, e, Step(s, e))
```

</details>

### Invariants

<details>
<summary>Arrows stop at list ends and reloads keep a surviving key or select the last step that isn't a move back, then the first answer if no step remains.</summary>

```mermaid
flowchart LR
  A["plan, answer: plan selected"] -->|Down| B["answer selected"]
  B -->|insert old before plan| C["answer still selected"]
  C -->|Down| C
  C -->|remove answer| D["plan selected"]
  D -->|empty list| E["no selection"]
```

**Caption:** Inserting a step changes the answer's position but keeps its key. Removing the answer selects the last step.

**Formal model**

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:12-26`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L12-L26)

```tla
\* Arrows stop at list ends and reloads keep a surviving key or select the last step that isn't a move back, then the first answer if no step remains.
Selection(p, e, q) ==
    /\ q.rows = (IF e[1] = "load" THEN e[2] ELSE p.rows)
    /\ IF q.rows = <<>> THEN q.selected = ""
       ELSE LET i == Point(q.rows, q.selected)
                old == At(q.rows, p.selected)
            IN /\ At(q.rows, q.selected) # {}
               /\ IF old = {} THEN
                      IF q.rows = <<"answer">> THEN i = 1
                      ELSE q.rows[i] \notin {"answer"} \cup Moves /\ (\A j \in DOMAIN q.rows : j > i => q.rows[j] \in {"answer"} \cup Moves)
                  ELSE IF p.target = "" /\ e[1] \in {"up", "down"} THEN
                      LET j == Point(p.rows, p.selected)
                          next == IF e[1] = "up" THEN j - 1 ELSE j + 1
                      IN i = (IF next \in DOMAIN p.rows THEN next ELSE j)
                  ELSE q.selected = p.selected
```

**Tests**

<details>
<summary>Scenario: A step appears above the selected answer</summary>

```gherkin
@test @checked @SpotPanelPointer
Scenario: A step appears above the selected answer
  Given the list contains plan and answer with plan selected
  When  Down selects answer and a reload inserts old before plan
  Then  answer stays selected even after another Down
  And   removing answer selects plan
  And   two Up keys stop at old and an empty reload removes the selection
```

</details>

<details>
<summary>Scenario: The answer does not keep its old position</summary>

```gherkin
@test @refuted @RefutedPanelIndex
Scenario: The answer does not keep its old position
  Given answer is second in the list and selected
  When  a claim keeps the pointer on the second row after old appears first
  Then  TLC rejects the claim because the second row now names plan
```

</details>

<details>
<summary>Scenario: An answer is the only row</summary>

```gherkin
@test @checked @PanelSelection
Scenario: An answer is the only row
  Given one panel with at most three fresh chat reads and twelve possible lists
  When  a reload replaces first with answer alone
  Then  the pointer selects answer
```

</details>

<details>
<summary>Scenario: A new move back folds the selected one</summary>

```gherkin
@test @checked @SpotPanelDroppedJump
Scenario: A new move back folds the selected one
  Given the list shows plan, review, the fold and the moves back jump2, jump3 and jump4
  When  Down twice selects jump2 and a fifth move back folds jump2 into the fold
  Then  the reload selects review, the last step that isn't a move back
```

</details>

<details>
<summary>Scenario: The last row is not the default after a reload</summary>

```gherkin
@test @refuted @RefutedPanelLastMove
Scenario: The last row is not the default after a reload
  Given jump2 is selected when a fifth move back folds it
  When  a claim says the reload selects jump5, the last row
  Then  TLC rejects the claim
```

</details>

<details>
<summary>Scenario: An earlier answer changes the key of Mode</summary>

```gherkin
@integration @passed
Scenario: An earlier answer changes the key of Mode
  Given the running panel selects Mode at answer index 0 in demo
  When  Size precedes Mode in decisions.md and the progress record changes
  Then  the pointer selects Contracts written and checked although Mode remains in the list
```

</details>

</details>

<details>
<summary>Enter opens the selected recording even on a reused key, and only that preview's read can change its chat before Escape returns to the list.</summary>

```mermaid
sequenceDiagram
    participant You
    participant Panel
    participant Reader
    You->>Panel: Enter on first
    Panel->>Reader: Read 1
    You->>Panel: Escape and Enter on first again
    Panel->>Reader: Read 2
    Reader-->>Panel: Read 2 found the chat
    Reader-->>Panel: Read 1 missed it
    Panel-->>You: Still found
    You->>Panel: Escape and Enter again
    Panel-->>You: Cached success
```

**Caption:** Read 1 cannot replace the open card. Reopening still shows the result of read 2.

**Formal model**

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:28-42`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L28-L42)

```tla
\* Enter opens the selected recording even on a reused key, and only that preview's read can change its chat before Escape returns to the list.
Preview(p, e, q) ==
    /\ q.visible.card = q.target
    /\ IF p.target = "" /\ p.selected # "" /\ p.selected \notin Folds /\ e[1] = "enter" THEN
           LET t == p.rows[Point(p.rows, p.selected)]
           IN /\ q.target = t
              /\ IF t \notin Places THEN q.visible.chat = "unreachable"
                 ELSE IF p.cache[t].chat \in {"none", "loading"} THEN
                     q.visible.chat = "loading" /\ q.visible.ticket = Len(p.jobs) + 1
                 ELSE q.visible = p.cache[t]
       ELSE IF e[1] = "esc" THEN q.target = ""
       ELSE /\ q.target = p.target
            /\ IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ e[2] = p.visible.ticket THEN
                   q.visible.chat = e[1] /\ q.visible.ticket = 0
               ELSE q.visible = p.visible
```

**Tests**

<details>
<summary>Scenario: Escape beats the import</summary>

```gherkin
@test @checked @SpotPanelEarlyBack
Scenario: Escape beats the import
  Given first is loading
  When  Escape precedes the import completion
  Then  the list keeps quick selected without a paste or cached result
  And   the job ends and the next Escape closes the panel
```

</details>

<details>
<summary>Scenario: A late reply belongs to a different recording</summary>

```gherkin
@test @checked @SpotPanelLate
Scenario: A late reply belongs to a different recording
  Given first is reading and Escape returns to the list
  When  second opens before first returns a result
  Then  second stays loading and reopening first uses its cached result without a third read
```

</details>

<details>
<summary>Scenario: Two reads of first finish in creation order</summary>

```gherkin
@test @checked @SpotPanelSame
Scenario: Two reads of first finish in creation order
  Given two openings of first started separate reads
  When  read 1 misses the chat before read 2 finds it
  Then  the preview stays loading until read 2 shows the chat
```

</details>

<details>
<summary>Scenario: A matching row does not identify the active read</summary>

```gherkin
@test @refuted @RefutedPanelOldReply
Scenario: A matching row does not identify the active read
  Given the second opening of first is loading
  When  a claim lets read 1 show its miss in that opening
  Then  TLC rejects the claim
```

</details>

<details>
<summary>Scenario: An exceptional rejection leaves the loading card alone</summary>

```gherkin
@test @checked @PanelPreview
Scenario: An exceptional rejection leaves the loading card alone
  Given first has an open loading card and a pending search
  When  that search rejects instead of returning a result
  Then  the same card stays loading
```

</details>

<details>
<summary>Scenario: The specification rejects fourteen incorrect transitions</summary>

```gherkin
@test @checked @RejectWrongSteps
Scenario: The specification rejects fourteen incorrect transitions
  Given the pointer, replacement, change, repeated opening, view, fold and new move back examples
  When  a step skips a reload, picks a wrong row, changes the card, shows or saves a stale result or pastes the wrong link
  And   a step moves the selection on g, ignores g, switches view in a preview, opens a fold's preview, ignores a fold or picks a move back
  Then  its selection, preview, cache, exit, view or fold rule rejects that step
```

</details>

<details>
<summary>Scenario: Immediate Escape leaves no preview or unhandled rejection</summary>

```gherkin
@integration @passed
Scenario: Immediate Escape leaves no preview or unhandled rejection
  Given the running panel shows a linked plan step
  When  Enter and Escape arrive in the same turn
  Then  the list remains open with no late preview or observed unhandled rejection
```

</details>

</details>

<details>
<summary>Only the latest opening that starts a search for a recording can save its result, even while another recording is open.</summary>

```mermaid
flowchart LR
  A["Reply 1 for first"] --> B{"A later search for first?"}
  B -->|Yes| C["Discard reply 1"]
  B -->|No, only second opened| D["Save reply 1 for first"]
```

**Caption:** A newer search for first takes its place. A search for second leaves first's place alone.

**Formal model**

[`StatusPanelSpec.tla:51-62`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L51-L62)

```tla
Latest(p, t, i) ==
    /\ p.jobs[i].target = t
    /\ \A j \in DOMAIN p.jobs : j > i => p.jobs[j].target # t

\* Only the latest opening that starts a search for a recording can save its result, even while another recording is open.
Cache(p, e, q) ==
    /\ (e[1] = "import" => (q.jobs[e[2]].stage = "root" <=> ~p.closed /\ p.visible.ticket = e[2]))
    /\ \A t \in Places :
        IF ~p.closed /\ e[1] \in {"found", "unreachable"} /\ Latest(p, t, e[2]) THEN
            q.cache[t] = [card |-> t, chat |-> e[1], ticket |-> 0]
        ELSE IF Len(q.jobs) > Len(p.jobs) /\ q.target = t THEN q.cache[t] = q.visible
        ELSE q.cache[t] = p.cache[t]
```

**Tests**

<details>
<summary>Scenario: The first read finishes last</summary>

```gherkin
@test @checked @SpotPanelCache
Scenario: The first read finishes last
  Given read 2 of first showed the chat
  When  read 1 misses the chat after read 2 finishes
  Then  the card still shows the chat and reopening first shows the chat again
```

</details>

<details>
<summary>Scenario: An old miss cannot replace a newer success</summary>

```gherkin
@test @refuted @RefutedPanelNewestRead
Scenario: An old miss cannot replace a newer success
  Given the first read misses after the second read succeeds for first
  When  a claim says reopening shows the late miss
  Then  TLC rejects the claim at event 12
```

</details>

<details>
<summary>Scenario: Reopen during the import</summary>

```gherkin
@test @checked @SpotPanelReopen
Scenario: Reopen during the import
  Given two openings of first precede the first import completion
  When  each import finishes
  Then  the first job stops and the second reads and shows the chat
```

</details>

<details>
<summary>Scenario: Another target does not cancel the first read</summary>

```gherkin
@test @checked @PanelCache
Scenario: Another target does not cancel the first read
  Given first started reading and second now has its own read
  When  the first read succeeds
  Then  the cache saves the result for first without replacing the entry for second
```

</details>

<details>
<summary>Scenario: The running panel reuses the second result</summary>

```gherkin
@integration @passed
Scenario: The running panel reuses the second result
  Given the contracts step in refunds has two pending reads
  When  read 2 succeeds before read 1 reports a missing marker
  Then  the open and reopened previews both show newer result
```

</details>

<details>
<summary>Scenario: Immediate reopening calls the host reader once</summary>

```gherkin
@integration @passed
Scenario: Immediate reopening calls the host reader once
  Given the contracts step in refunds has a chat link
  When  Enter, Escape and Enter arrive before the reader loads
  Then  one host read supplies the reopened preview
```

</details>

<details>
<summary>Scenario: The other row keeps its own result</summary>

```gherkin
@integration @passed
Scenario: The other row keeps its own result
  Given the contracts step is reading when the first plan step opens
  When  the contracts chat arrives and the first step stays loading
  Then  reopening the contracts step shows contracts chat before and after the first step's miss
```

</details>

</details>

<details>
<summary>Only p in a linked preview pastes its link on close, and callbacks after disposal leave the display and cache unchanged.</summary>

```mermaid
flowchart LR
  A["Open first"] --> B["List changes to second"]
  B -->|p| C["Paste first and close"]
  B -->|Escape| D["List with second selected"]
  D -->|Enter then p| E["Paste second and close"]
```

**Caption:** The link belongs to the open card. A reload changes the list, not the card.

**Formal model**

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:44-49`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L44-L49)

```tla
\* Only p in a linked preview pastes its link on close, and callbacks after disposal leave the display and cache unchanged.
Exit(p, e, q) ==
    LET paste == e[1] = "p" /\ p.target \in Places
    IN /\ q.pasted = (IF paste THEN p.target ELSE p.pasted)
       /\ (q.closed <=> p.closed \/ paste \/ e[1] = "dispose" \/ (e[1] = "esc" /\ p.target = ""))
       /\ (p.closed => <<q.rows, q.selected, q.visible, q.cache, q.view, q.expanded>> = <<p.rows, p.selected, p.visible, p.cache, p.view, p.expanded>>)
```

**Tests**

<details>
<summary>Scenario: Reopening quick after replacement pastes the second link</summary>

```gherkin
@test @checked @SpotPanelReplacement
Scenario: Reopening quick after replacement pastes the second link
  Given first finished loading and Escape returned to the list
  When  a reload replaces first with second and Enter opens quick
  Then  the second card starts loading and p pastes second and closes
```

</details>

<details>
<summary>Scenario: Reusing quick does not reuse the old link</summary>

```gherkin
@test @refuted @RefutedPanelQuickKey
Scenario: Reusing quick does not reuse the old link
  Given second replaces first and the user opens second
  When  a claim says p pastes first because the key is still quick
  Then  TLC rejects the claim
```

</details>

<details>
<summary>Scenario: Reloading while first stays open does not switch its link</summary>

```gherkin
@test @checked @SpotPanelPinnedLink
Scenario: Reloading while first stays open does not switch its link
  Given first is reading
  When  second replaces first in the list and p precedes the reply
  Then  the panel pastes first and closes without caching that reply
```

</details>

<details>
<summary>Scenario: An older step has no link</summary>

```gherkin
@test @checked @SpotPanelLegacy
Scenario: An older step has no link
  Given plan has no place in the chat
  When  Enter opens plan and the user presses p
  Then  the panel stays open without a paste or read
  And   two Escapes close it
```

</details>

<details>
<summary>Scenario: A late reply arrives after disposal</summary>

```gherkin
@test @checked @PanelExit
Scenario: A late reply arrives after disposal
  Given the host disposed of the panel during read 1
  When  read 1 finds the chat
  Then  the card, selection, list and cache stay unchanged
```

</details>

<details>
<summary>Scenario: The real quick row changes before reopening</summary>

```gherkin
@integration @passed
Scenario: The real quick row changes before reopening
  Given the running panel opened first and returned to the list
  When  the list shows second and Enter reopens quick
  Then  the preview shows Checking: second and p pastes the new marker
```

</details>

</details>

<details>
<summary>Switching view with g, either way, keeps the same item selected and changes nothing else.</summary>

```mermaid
flowchart LR
  A["graph, answer selected"] -->|g| B["checklist, answer selected"]
  B -->|g| C["graph, answer selected"]
  C -->|Enter| D["answer's preview"]
  D -->|g| D
  D -->|Escape| C
```

**Caption:** The panel opens on the graph, as /pdd-graph opens it. g flips the view at the list and changes nothing in a preview.

**Formal model**

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:64-67`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L64-L67)

```tla
\* Switching view with g, either way, keeps the same item selected and changes nothing else.
View(p, e, q) ==
    IF e[1] = "g" THEN q = (IF p.target = "" THEN [p EXCEPT !.view = Other(p.view)] ELSE p)
    ELSE q.view = p.view
```

**Tests**

<details>
<summary>Scenario: g keeps the answer selected both ways</summary>

```gherkin
@test @checked @SpotPanelView
Scenario: g keeps the answer selected both ways
  Given the panel opens on the graph with plan and answer, and Down selects answer
  When  g switches to the checklist and g switches back
  Then  answer stays selected in both views
  And   in the answer's preview g leaves the graph view and the preview as they are
```

</details>

<details>
<summary>Scenario: g does not reset the selection</summary>

```gherkin
@test @refuted @RefutedPanelViewSelection
Scenario: g does not reset the selection
  Given answer is selected in the graph
  When  a claim says g selects plan, the default row
  Then  TLC rejects the claim
```

</details>

<details>
<summary>Scenario: g changes only the view in every reachable state</summary>

```gherkin
@test @checked @PanelView
Scenario: g changes only the view in every reachable state
  Given one panel with at most three fresh chat reads and twelve possible lists, opened on either view
  When  g arrives at the list or in a preview
  Then  at the list only the view changes, to the other one
  And   in a preview nothing changes
```

</details>

</details>

<details>
<summary>Enter on a +N earlier row opens or folds its earlier moves back, opens no preview and keeps the selection on that row.</summary>

```mermaid
flowchart LR
  A["fold selected, jump1 folded"] -->|Enter| B["fold selected, jump1 shown"]
  B -->|Down| C["jump1 selected"]
  C -->|Up| B
  B -->|Enter| A
```

**Caption:** Enter on the fold row shows or hides jump1 and opens no preview. The reload keeps the fold row selected.

**Formal model**

[`StatusPanelSpec.tla:4-10`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L4-L10)

```tla
Row(t) == IF t = "first" \/ t = "second" THEN "quick" ELSE t
At(ls, k) == {i \in DOMAIN ls : Row(ls[i]) = k}
Point(ls, k) == CHOOSE i \in At(ls, k) : TRUE
Places == {"first", "second", "answer"}
Moves == {"fold", "jump1", "jump2", "jump3", "jump4", "jump5"}
Folds == {"fold"}
Other(v) == IF v = "checklist" THEN "graph" ELSE "checklist"
```

[`StatusPanelSpec.tla:69-74`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanelSpec.tla#L69-L74)

```tla
\* Enter on a +N earlier row opens or folds its earlier moves back, opens no preview and keeps the selection on that row.
Fold(p, e, q) ==
    IF p.target = "" /\ p.selected \in Folds /\ e[1] = "enter" THEN
        /\ q.expanded = (IF p.selected \in p.expanded THEN p.expanded \ {p.selected} ELSE p.expanded \cup {p.selected})
        /\ q.selected = p.selected /\ q.target = "" /\ q.visible = p.visible /\ q.jobs = p.jobs
    ELSE q.expanded = p.expanded
```

**Tests**

<details>
<summary>Scenario: The fold row stays selected while it opens and folds</summary>

```gherkin
@test @checked @SpotPanelFold
Scenario: The fold row stays selected while it opens and folds
  Given the list shows plan, review, the fold and jump2, jump3 and jump4, and Down selects the fold
  When  Enter opens the fold and the reload adds jump1 after it
  Then  the fold stays selected with no preview or read, and Down selects jump1
  And   Up and Enter fold jump1 again and the reload keeps the fold selected
```

</details>

<details>
<summary>Scenario: Enter on the fold opens no preview</summary>

```gherkin
@test @refuted @RefutedPanelFoldPreview
Scenario: Enter on the fold opens no preview
  Given the fold is selected
  When  a claim says Enter opens the fold's preview
  Then  TLC rejects the claim
```

</details>

<details>
<summary>Scenario: Enter on the fold changes only the open folds in every reachable state</summary>

```gherkin
@test @checked @PanelFold
Scenario: Enter on the fold changes only the open folds in every reachable state
  Given one panel with at most three fresh chat reads and twelve possible lists
  When  Enter arrives on the fold at the list
  Then  the fold is added to the open folds or removed from them
  And   the selection, preview and reads stay the same, and no other event changes the open folds
```

</details>

<details>
<summary>Scenario: An open fold of one move names it in the singular</summary>

```gherkin
@unit @passed
Scenario: An open fold of one move names it in the singular
  Given a plan whose reviewers sent the contracts back four times, then five times
  When  the checklist shows the fold closed and open
  Then  it reads 1 earlier move back and fold the earlier move back
  And   with five moves it reads 2 earlier moves back and fold the 2 earlier moves back
```

</details>

</details>

## 2. `Atomic /pdd-status`, `Pi /pdd-status` → [`pddKit`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/apps/atomic-extension/index.ts#L79-L99), [`pddKit`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/apps/pi-extension/index.ts#L81-L100)

- **Description:** Both commands open the panel over the chat when the session has a terminal interface.

### Invariants

<details>
<summary>Both commands show a selectable overlay with a terminal interface and return without opening one in print mode.</summary>

```mermaid
flowchart LR
  A["Atomic or Pi command"] --> B{"Terminal interface?"}
  B -->|No| C["Return"]
  B -->|Yes| D["Show list"]
  D -->|Enter| E["Show preview"]
  E -->|p on a linked card| F["Paste and close"]
```

**Caption:** The tests call both registered commands with synthetic hosts. They do not start either agent.

**Tests**

<details>
<summary>Scenario: No terminal interface</summary>

```gherkin
@integration @passed
Scenario: No terminal interface
  Given Atomic and Pi each register their command with a synthetic host
  When  each handler receives hasUI false
  Then  each returns without accessing the interface
```

</details>

<details>
<summary>Scenario: Each overlay shows the current step and closes from the list</summary>

```gherkin
@integration @passed
Scenario: Each overlay shows the current step and closes from the list
  Given a synthetic refunds plan at plan.spec
  When  each command opens with a terminal interface
  Then  the overlay marks Contracts written and checked and names its status in words
  And   Escape closes the list
```

</details>

<details>
<summary>Scenario: Real handlers replay synthetic keys, replies and record changes</summary>

```gherkin
@differential @passed
Scenario: Real handlers replay synthetic keys, replies and record changes
  Given seed 648 with 100 generated key sequences and seventeen fixed examples across both handlers and both commands
  When  TLC compares each observed selection, view, card, chat state, close and paste with the model
  Then  all 117 traces agree at the recorded observations
```

</details>

</details>

## 3. `Atomic /pdd-graph`, `Pi /pdd-graph` → [`pddKit`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/apps/atomic-extension/index.ts#L101-L104), [`pddKit`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/apps/pi-extension/index.ts#L102-L105)

- **Description:** Both commands open the same panel on the graph over the chat when the session has a terminal interface.

### Invariants

<details>
<summary>Both commands open the panel on the graph, and g switches it to the checklist with the same step selected.</summary>

```mermaid
flowchart LR
  A["Atomic or Pi /pdd-graph"] --> B{"Terminal interface?"}
  B -->|No| C["Return"]
  B -->|Yes| D["Graph, step under way selected"]
  D -->|g| E["Checklist, same step selected"]
  E -->|Escape| F["Closed"]
```

**Caption:** The tests call both registered commands with synthetic hosts. They do not start either agent.

**Tests**

<details>
<summary>Scenario: Each /pdd-graph opens on the graph and g keeps the step</summary>

```gherkin
@integration @passed
Scenario: Each /pdd-graph opens on the graph and g keeps the step
  Given a synthetic refunds plan at plan.spec
  When  each /pdd-graph command opens with a terminal interface
  Then  the graph names intent, contracts and reviewers, and its bottom edge offers g checklist
  And   g shows the checklist with Contracts written and checked still selected, and Escape closes the panel
```

</details>

<details>
<summary>Scenario: Real handlers opened on the graph replay synthetic keys and record changes</summary>

```gherkin
@differential @passed
Scenario: Real handlers opened on the graph replay synthetic keys and record changes
  Given seed 648 with 100 generated key sequences and seventeen fixed examples across both handlers and both commands
  When  TLC compares each observed selection, view, card, chat state, close and paste with the model
  Then  all 117 traces agree at the recorded observations
```

</details>

</details>

<details>
<summary>The graph names the selected item wherever it is: a setup or quick check row at the top, and a plan item or an answered question under the drawing.</summary>

```mermaid
flowchart TB
  A["Top: Now, Next, Set up, Quick check"] --> B["Drawing of Plan, Prove and Ship"]
  B --> C["Bottom: the selected plan item or answer"]
```

**Caption:** Exactly one row carries the pointer. It names the item as the checklist names it.

**Tests**

<details>
<summary>Scenario: The graph names a setup row, a plan item, an answer and a quick check</summary>

```gherkin
@unit @passed
Scenario: The graph names a setup row, a plan item, an answer and a quick check
  Given a refunds plan in review with Verus set up and the answered question Mode
  When  the graph shows Verus, the reviewers or Mode selected
  Then  one row reads ▸ ✓ Verus done, ▸ ● Reviewers agree with the contracts now, try 2 of 5 or ▸ Mode, as the checklist's pointer row reads
  And   a quick check of first shows ▸ ● first now
```

</details>

</details>

## 4. `OpenCode 1 /pdd-status` → [`registerStatusDialog`](https://github.com/githubnext/pdd-kit/blob/228bfb7f25b4eb5d916f45c5f01527d947b6c390/apps/opencode-plugin/tui-plugin.ts#L61-L119)

- **Description:** The command lists recorded steps and answers, shows the selected card and returns to the list on confirmation.

### Invariants

<details>
<summary>Only the current card can show a chat reply, and neither a dismissed dialog nor a disposed plugin can reopen it.</summary>

```mermaid
sequenceDiagram
    participant You
    participant Dialog
    participant Reader
    You->>Dialog: Open contracts
    Dialog->>Reader: Read 1
    You->>Dialog: Confirm, then select the same or another step
    Dialog->>Reader: Read 2
    Reader-->>Dialog: Read 2 finds the chat
    Reader-->>Dialog: Read 1 misses it
    Dialog-->>You: Still showing read 2
```

**Caption:** Each opening owns its reply, even when the row is the same. OpenCode uses separate dialogs, not the panel's cache. The [integration tests](https://github.com/githubnext/pdd-kit/blob/228bfb7f25b4eb5d916f45c5f01527d947b6c390/apps/opencode-plugin/test/status-dialog.test.ts#L60-L148) exercise the registered command with a synthetic host and a reader that can finish after cancellation. TLC does not check this adapter.

**Tests**

<details>
<summary>Scenario: Confirm a card to return to the list</summary>

```gherkin
@integration @passed
Scenario: Confirm a card to return to the list
  Given a refunds plan with two steps and the Rounding answer
  When  the person opens the contracts card and confirms it
  Then  the list opens again even though OpenCode clears the old card after confirmation
```

</details>

<details>
<summary>Scenario: An older miss arrives after a newer success</summary>

```gherkin
@integration @passed
Scenario: An older miss arrives after a newer success
  Given a pending read for contracts
  When  the person confirms and opens contracts again or opens the first step
  And   the second read finds the chat before the first reports a missing marker
  Then  the second card still shows the newer result in both cases
```

</details>

<details>
<summary>Scenario: A read completes after dismissal or disposal</summary>

```gherkin
@integration @passed
Scenario: A read completes after dismissal or disposal
  Given the contracts card is reading its chat
  When  the host dismisses the card or disposes of the command before the reply arrives
  Then  the reply opens no dialog
```

</details>

<details>
<summary>Scenario: A selection arrives after list dismissal</summary>

```gherkin
@integration @passed
Scenario: A selection arrives after list dismissal
  Given a list of recorded steps
  When  the host closes the list before delivering a selection
  Then  no card opens
```

</details>

</details>

# Glossary

<details>
<summary>Glossary</summary>

Shared vocabulary for humans and agents.

## Panel

**Recording**:
One entire row that opens, including its text, history and optional chat place. The model names two quick recordings `first` and `second`.
_Avoid_: row number

**Key**:
A name the pointer uses. `Row` gives both quick recordings the key `quick`. An answer's real key includes its index and title.
_Avoid_: recording

**Selection**:
The **key** under the pointer. `At` gives the positions of a key and `Point` picks its unique position. `Selection` compares positions before and after an event.
_Avoid_: highlighted line

**Preview**:
The card for the **recording** opened with Enter. `Preview` checks card identity and chat state. A ticket identifies one new loading card, not a key.
_Avoid_: current list

**Place**:
A link destination that the model represents by a **recording**. `Places` and `Linked` name first, second and answer. The steps old, plan and review and the **moves back** have none.
_Avoid_: chat contents

**Cache**:
One pending ticket or finished result per serialized **recording**. `Latest` identifies the highest numbered job for that recording, not the last reply to arrive.
_Avoid_: latest reply

**Exit**:
The rule for pasting and closing. The model treats Escape and q alike. External disposal closes without a paste.
_Avoid_: going back

**View**:
How the panel shows the same rows: `checklist` or `graph`. /pdd-status opens on the checklist and /pdd-graph on the graph. `Other` gives the view g switches to.
_Avoid_: mode

**Move back**:
A row for one return to an earlier milestone, right after the milestone it left. The model names review's moves back `jump1` to `jump5`, oldest first. `Moves` holds them and the **fold**.
_Avoid_: jump, loop

**Fold**:
The row that stands for a milestone's older **moves back**, shown when it has more than three. The model names it `fold`, and `Folds` holds it. Enter adds it to the open folds, `expanded`, or removes it.
_Avoid_: +N earlier button

## Checking

**Invariant**:
A rule that must hold in every case within the stated bounds.
_Avoid_: guarantee without bounds

**Test**:
One concrete example checked against a **formal model** or the running code.
_Avoid_: SPOT

**Formal spec**:
A contract on the code itself. This plan has no in-place proof.
_Avoid_: model

**Formal model**:
A hand translation into TLA+ that TLC checks instead of the TypeScript. `Lists` contains twelve possible lists and `MaxReads` bounds fresh linked openings.
_Avoid_: verified TypeScript

**Model checking**:
TLC examines the states reachable from the empty list in either **view**. `Events` gives the enabled events and `Step` gives the next state for each one.
_Avoid_: testing every real session

**PanelSelection, PanelPreview, PanelExit, PanelCache, PanelView and PanelFold**:
Checks of `Selection`, `Preview`, `Exit`, `Cache`, `View` and `Fold` on every enabled event. `p` is the prior state, `e` the event and `q` the resulting state.
_Avoid_: compiler proofs

**TypeOK**:
A check on list membership, chat states, read stages, ticket bounds, pastes, the target of each nonempty cache entry, the **view** and the open folds.
_Avoid_: a check of all TypeScript types

**Differential test**:
A replay of observed outputs through the model. The replay infers hidden import and root steps from reader activity, not from instrumentation.
_Avoid_: proof of agreement on unseen executions

## Relationships

- One panel holds one list of zero to eight rows, one selection or none, one **view** and at most one open preview.
- One milestone shows its three most recent **moves back**. One **fold** stands for the older ones.
- One recording can have several reads. The standard check admits two fresh linked openings in total. The larger check admits three.
- One event advances one callback or handles one input. No event must eventually occur.

## Flagged ambiguities

- “Same decision” means the same key, not matching words after another decision moves it.
- In the panel cache, a newer search for the same recording supersedes an older search. Opening a different recording does not supersede it. OpenCode 1 has no such cache: each card gets a fresh read if linked.
- “Current” means the last load to finish. The model does not establish that the disk still holds that version.
- “Step” in the default selection after a reload means a row that is neither an answer nor a **move back**. A **fold** is a move back too.

## Trusted Computing Base

**Model fidelity** *(assumed)*:
One mounted panel receives decoded keys and arbitrary completed loads. Lists have unique keys. Names distinguish all five recordings. No keys arrive after disposal. A load may finish with either expansion of a list, whatever the open folds hold. Tab has no event of its own, because it only starts a load of another plan. → [`StatusPanel.tla:1-126`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/StatusPanel.tla#L1-L126)

**List input** *(assumed)*:
File reads, parsing and ordering supply the modeled rows. The model merges the awaits before each completed load. It does not check file freshness. → [`view.ts:385-396`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/view.ts#L385-L396)

**Row construction** *(assumed)*:
The renderer assigns the right key and place to each row. Only one answer can occur in a modeled list. Each **move back** keeps its key when a newer one folds it. → [`render.ts:425-461`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/render.ts#L425-L461), [`render.ts:322-336`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/render.ts#L322-L336)

**Card and place** *(assumed)*:
Each uncached preview is a fresh object. A reader result changes only its chat. The model omits message text and marker discovery. → [`chat-preview.ts:49-80`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/chat-preview.ts#L49-L80)

**Asynchronous calls** *(assumed)*:
Import succeeds. Each job can settle once with a result or rejection. Reads may finish out of order or never finish. → [`view.ts:398-415`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/view.ts#L398-L415)

**Host and link formatting** *(assumed)*:
Atomic and Pi offer paste. Callbacks return without reentry. The model omits scroll position, text width, redraw timing and return flags. It treats the link as a recording. → [`view.ts:433-499`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/packages/core/src/progress/view.ts#L433-L499)

**OpenCode 1 dialog callbacks** *(assumed)*:
The [synthetic host](https://github.com/githubnext/pdd-kit/blob/228bfb7f25b4eb5d916f45c5f01527d947b6c390/apps/opencode-plugin/test/status-dialog.test.ts#L31-L58) follows OpenCode 1.19.6. [Dismissal, clear and replacement](https://github.com/anomalyco/opencode/blob/f4e363c8295fa90a03dddc451882fffe8fbce357/packages/tui/src/ui/dialog.tsx#L109-L165) call the outgoing dialog's close handler, and [confirmation](https://github.com/anomalyco/opencode/blob/f4e363c8295fa90a03dddc451882fffe8fbce357/packages/tui/src/ui/dialog-alert.tsx#L18-L50) runs before clear. The plugin host calls the registered cleanup on disposal. → [`tui-plugin.ts:251-262`](https://github.com/githubnext/pdd-kit/blob/228bfb7f25b4eb5d916f45c5f01527d947b6c390/apps/opencode-plugin/tui-plugin.ts#L251-L262)

**Replay observations** *(assumed)*:
Synthetic stores, terminal methods and parsing of rendered rows stand in for real hosts. These tests check the handlers, not installed agents. → [`replay.mjs:62-243`](https://github.com/githubnext/pdd-kit/blob/287cf5d651ef77327b260a26316d2a7371b05623/models/tla/StatusPanel/crosscheck/replay.mjs#L62-L243)

</details>
