Status: draft

# Intent review

**Matches my intent.** The maintainer confirmed the following scope for [#648](https://github.com/githubnext/pdd-kit/pull/648).

Only the latest read for a recording can update its cached preview. A read for another recording keeps its own cache entry.

## Limits

Keep the selection when its exact row key remains. Moving an answer to another index can change its key. Model checks use bounded interactions and synthetic transcripts.

# Assumed decisions for /pdd-graph

These calls cover the graph view, moves back and folds. Nobody has reviewed them yet. Each one is an assumption you can override.

- **One linked move back:** jump5 has a place in the chat and the other moves back have none. Enter on jump5 reads its chat, and p pastes its link. The contracts step holds jump5's entry, so it links to the same place. Only lists with five moves have a linked row, which keeps the check to about two million states.
- **Tab has no event:** Tab only starts a load of another plan. The model already lets a load of any record finish at any time, so Tab adds no state of its own.
- **Loads show the folds they read:** a load shows the open folds it read before its last await. A load that read before the latest Enter on the fold shows them as they were. Any number of loads can be in flight, so such a stale load can follow any Enter on the fold.
- **Five moves back:** the panel shows a milestone's three most recent moves back. A fold needs a fourth, and a selected move back that a newer one folds needs a fifth.
- **Default selection skips moves back:** when the selected key is gone after a reload, the panel selects the last step that is neither an answer nor a move back. A fold counts as a move back. Without a step, it selects the first row.
- **The graph names every selection:** a selected setup or quick check row shows the checklist's pointer at the top of the graph. A selected plan item or answered question gets a pointer row under the drawing, named as the checklist names it.

# Round 3 of review

A reviewer showed that the model let a load finish with the folded list after Enter on the fold, with every rule passing. The model now ties each load to the folds it read, and the new rule checks that the load that Enter starts shows the older moves. The reviewer also found that every move back was unlinked, while the real panel opens and pastes a linked one. The model and the replay now include jump5 with a place.

- **Stress check unchecked:** the larger check, `stress/MaxReads3.cfg`, with three fresh linked openings, did not finish this round. A 25-minute timeout stopped it on a loaded machine. Its result is unknown.
- **Liveness not checked:** the model states no fairness. No check shows that the load Enter on the fold starts eventually finishes, or that any read does.
