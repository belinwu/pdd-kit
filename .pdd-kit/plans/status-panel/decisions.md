# Intent review

**Matches my intent.** The maintainer confirmed the following scope for [#648](https://github.com/githubnext/pdd-kit/pull/648).

Only the latest read for a recording can update its cached preview. A read for another recording keeps its own cache entry.

## Limits

Keep the selection when its exact row key remains. Moving an answer to another index can change its key. Model checks use bounded interactions and synthetic transcripts.

# Assumed decisions for /pdd-graph

These calls cover the graph view, moves back and folds. Nobody has reviewed them yet. Each one is an assumption you can override.

- **Unlinked moves back:** the model's moves back have no place in the chat. Enter on one opens a card that says the step has no link. A linked move back would open the way first and answer do, and it would add cache entries the model already checks for those rows.
- **Tab has no event:** Tab only starts a load of another plan. The model already lets any load finish at any time with any of its lists, so Tab adds no state of its own.
- **Rows not tied to the open folds:** a load may finish with the folded or the opened list, whatever `expanded` holds. A load reads `expanded` before its last await, and an older load can finish after the one that Enter on the fold starts.
- **Five moves back:** the panel shows a milestone's three most recent moves back. A fold needs a fourth, and a selected move back that a newer one folds needs a fifth.
- **Default selection skips moves back:** when the selected key is gone after a reload, the panel selects the last step that is neither an answer nor a move back. A fold counts as a move back. Without a step, it selects the first row.
- **The graph names every selection:** a selected setup or quick check row shows the checklist's pointer at the top of the graph. A selected plan item or answered question gets a pointer row under the drawing, named as the checklist names it.
