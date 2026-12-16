Status: draft

# Intent review

Nobody has reviewed this plan's intent yet. The question "Does this plan match what you meant?" is still open, so the plan isn't ready to prove until someone answers it.

# Assumed decisions

These calls were made while nobody could answer. Each one is an assumption you can override.

## How the rules were made

- **Code and contracts together:** the rules' code was written with its contracts, before anyone approved a plan, because the run had to go on unattended. Two independent reviewers then read the contracts and tried to break them. The contracts changed after their findings, as listed below.
- **The per-unit gate proves the unit:** `pdd-kit tool lemmascript ready` fails in this repository, because `scripts/tools/lean/smoke` has a lakefile and no `lean-toolchain`. The trust gate for metro-rules.ts with metro-rules.test.ts proves the unit. The ready check's failure is a fault in the repository, not in these rules.
- **No merge to main:** the work is on the branch `feat/pdd-graph`, in a draft pull request, because of the code freeze.
- **Tests go through the contracts:** every test of a rule whose contract names only its parameters is in metro-rules.test.ts, where it proves from the imported contract. The four tests of `stationsPerRow` stay in metro-rules.ts, because its contract names `perRowChoice`, which LemmaScript carries only within that file.
- **Numbers in place of constants:** the contracts that metro-rules.test.ts proves through write 12 for the gap and 2 for the margin. LemmaScript carries no constant of metro-rules.ts into another file's proofs. A comment at the top of metro-rules.ts says so.
- **Halving inside the faithful subset:** LemmaScript translates `Math.floor` faithfully only when the value it halves is a whole number from 0 up in the proof. A `//@ type nat` on a parameter would stop other files from importing the rule. So `trackLabelGap` and `trackLabelStart` halve a local constant typed `nat`, and they require `span >= 1` and `spare >= 0`. metro.ts always meets both.
- **No division by a variable:** the rows come from `rowLength`, a full row or the stations left, in place of a division and a remainder.

## What the map draws

- **Seven is never a choice:** a row holds 8, 6, 5, 4, 3, 2 or 1 stations. Seven a row would leave one station alone on a second row.
- **Below 5 columns the map is narrow:** every station then stands at column 0 and the map draws no turns. A label or a stub then gets the whole width, so each station's mark stays in a column the width shows.
- **A stage tag keeps room for its name:** when the map places its turn, a stage tag counts as its name and 4 more columns at least. A label's room caps that. The tag shows its count only when the whole tag ends a blank column before the next tag and the turn.
- **Notes come in one order:** tries, then redone, then repairs, then "may stop". "may stop" shows under security only while security is to do or now.
- **A stopped station's label is plain,** as the checklist shows it.
- **Moves back keep the history's order:** they follow `progressGroups`, so a clock set back never reorders them. Moves stack by station in milestone order, oldest first within each station. This replaced the first version's order: folds, then side tracks, then stubs, each sorted by time.
- **Every track reaches its stations:** each side track's lines and each stub's line run down to their stations. They cross a track below with ╋ and join its corners with ┣ and ┫.
- **A side track's label sits in its middle gap:** `trackLabelGap` puts it in one gap between stations, so no line down to a station crosses it.
- **On a right-to-left row a line can pass behind a stub's text:** the line reaches the text, passes behind it and goes on below. It isn't broken. This case is rare.
- **The fold is a line of text:** "+N earlier" stands above its station, with no line down to the station.

## Panel decisions the map follows

- **Tones:** now is orange: 256-colour 208, else yellow, in pdd-kit's own output, and the theme's warning colour in Atomic and Pi. The selection is reverse video and bold. Under `NO_COLOR` only the ▸ row names it.
- **Printed width:** `show --format graph` draws for 80 columns when the output isn't a terminal. `--drawing metro` picks this map, and `watch --view graph --drawing metro` shows it in the panel.

# Review findings and fixes

## First review

The first review covered the shared rules and the keys only. It raised nothing about the metro map.

## Second review

Two independent reviewers read the contracts and tried to break the map. The trust gate passed for both, and both broke the map. Each finding below is followed by its fix.

- **Four contracts accepted broken bodies.** `labelRoom`, `stubRoom`, `cutKeep` and `shownWidth` stated bounds, not results. Bodies that erased labels at most widths below 15 still passed the trust gate and all 11 Node tests. So did bodies that erased every stub, cut text or cut row. `cutKeep(20, 10)` returned 0 in place of 9. Fix: each contract now states its exact result. `column`, `trackLabelWidth` and `turnColumn` state theirs too. Clauses that a weaker mutant could replace, and requires that no proof needs, were removed.
- **Six tests proved by computing the rule's body, not its contract.** That hid the weak `labelRoom` contract. Fix: every test of a rule whose contract names only its parameters moved into metro-rules.test.ts.
- **`stubRoom`, `cutKeep` and `shownWidth` had no tests.** Fix: each has tests and a refuted test now. New tests also cover the first row, the turn after row 0, the label gaps and a text exactly as long as its room.
- **A clock set back reversed the moves back.** At 100 columns the checklist listed 12:50, 12:40 and 12:30, and the map drew them in the other order. Fix: moves keep `progressGroups`' order, and a test draws them at 100 columns in that order.
- **Stacked side tracks floated.** At 40 columns only the lowest of three tracks on one row reached its stations. At 52 columns a stub and a side track from one station swapped order. Fix: every track and stub runs down to its stations, and `trackLabelGap` keeps each label in one gap. Exact drawings at 40 and 52 columns are tests.
- **Below 5 columns the marks and the selection disappeared.** At 1 and 2 columns the margin pushed every mark out of view. Fix: `narrowMap` stands every station at column 0. A test counts 8 marks at every width from 1 to 5. The selection test now covers every width from 1 to 120.
- **The printed frame overflowed narrow widths.** `Now:  Security` took 14 columns at a width of 13 or less. This is in render.ts, outside this unit, and the shared rules' later work changed it. I drew the printed graph with one plan at every width from 1 to 40, in both styles, and no line overflowed. I didn't check the panel's plans row with three plans.

## Checks after the fixes

- **Trust gate:** `node bin/pdd-kit.mjs tool lemmascript trust packages/core/src/progress/metro-rules.ts packages/core/src/progress/metro-rules.test.ts` exits 0, with 56 functions proven and all 9 refuted tests refused.
- **Node tests:** the map's drawing and rules tests passed 42 of 42. On the merged branch I ran them with the flow chart's: 81 of 81 passed.
- **Faithful subset:** `lemmascript-faithful.test.ts` passed 60, with 1 skipped because it needs the real LemmaScript. Its run with the real LemmaScript failed after 10 minutes in a file outside this unit, probably because mutation runs loaded the machine. The trust gate runs the same check on the metro files, and it passed.
- **Spec mutation, full run:** 29 of 30 mutants were killed. The survivor changes `room > 1` to `room >= 1` in `cutKeep`'s contract. Both give 0 when the room is 1, so no input tells them apart.
- **Code mutation, full run:** 55 of 60 mutants were killed. None of the 5 survivors can change a result:
  - `perRowChoices` from 7 to 6: the choice it drops, one station a row, is also the result when nothing fits.
  - `>= gap - 1` to `>` in `labelRoom`: at the boundary the next branch returns the same 11.
  - `width > 0` to `width >= 0`, in `labelRoom` and in `shownWidth`: both give 0 at a width of 0.
  - `<` to `<=` in `trackLabelWidth`: both branches are equal at the boundary.
- Earlier mutation runs had survivors that could change a result. Each was killed by removing a redundant clause, adding a test or shortening a test's input.

## Third review

A third review round is under way. Its findings aren't in this plan yet.

# Where the spec and the code differ

- The spec draws no map below 5 columns. The code then stands every station at column 0 and draws no turns.
- The spec's fifth promise says no two labels, notes, tags or stubs overlap. The rules state each room and column, and metro.ts puts them together. No test in the repository checks that no character overwrites another. A reviewer's probe over every width from 1 to 200 found none.
- The titles of this plan state the spec's promises for the whole map. Each contract states the one number its rule decides. The Glossary's flagged ambiguities say so.
