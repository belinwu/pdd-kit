/**
 * The marks and names every drawing of a plan shares, on plain values, proven with LemmaScript: each status's mark in
 * Unicode and in ASCII, and each milestone's short name. render.ts, metro.ts, flow.ts and mermaid.ts read them here, so
 * the checklist and every drawing mark and name a milestone alike.
 */

/**
 * A status's mark (render.ts's StepStatus): ✓ ● ○ ✗ in Unicode, and [x] [>] [ ] [!] in ASCII, for a terminal that
 * can't show those. The status is spelled out, not named StepStatus: lsc 0.6.19 writes an imported union after the
 * records that use it, so a unit whose records named it wouldn't build, and lsc reads a union spelled out as a string.
 */
//@ pure
export function statusMarkOf(status: "done" | "now" | "to-do" | "stopped", ascii: boolean): string {
  // Each status has a mark of its own, in Unicode and in ASCII
  //@ ensures status === "done" ==> \result === (ascii ? "[x]" : "✓")
  //@ ensures status === "now" ==> \result === (ascii ? "[>]" : "●")
  //@ ensures status === "to-do" ==> \result === (ascii ? "[ ]" : "○")
  //@ ensures status === "stopped" ==> \result === (ascii ? "[!]" : "✗")
  if (status === "done") return ascii ? "[x]" : "✓";
  if (status === "now") return ascii ? "[>]" : "●";
  if (status === "to-do") return ascii ? "[ ]" : "○";
  return ascii ? "[!]" : "✗";
}

/** Milestone `index`'s short name, as the drawings' stations and the checklist's move-back rows say it; "" past the eighth. */
//@ pure
export function milestoneShortName(index: number): string {
  // Each of the eight milestones has its short name, in the order a plan goes through them
  //@ ensures \result === (index === 0 ? "intent" : index === 1 ? "contracts" : index === 2 ? "reviewers" : index === 3 ? "plan" : index === 4 ? "approval" : index === 5 ? "code+proof" : index === 6 ? "security" : index === 7 ? "ship" : "")
  if (index === 0) return "intent";
  if (index === 1) return "contracts";
  if (index === 2) return "reviewers";
  if (index === 3) return "plan";
  if (index === 4) return "approval";
  if (index === 5) return "code+proof";
  if (index === 6) return "security";
  if (index === 7) return "ship";
  return "";
}
