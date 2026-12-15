import type { ProgressGroup, RenderStyle, Span } from "./render.ts";

/** Which drawing /pdd-graph shows while both candidates exist: the metro map or the flow chart. */
export type Drawing = "metro" | "flow";

export const drawings: readonly Drawing[] = ["metro", "flow"];

/**
 * What a drawing draws: a plan's Plan, Prove and Ship groups as progressGroups builds them, and the key of the selected
 * item. The panel draws the Set up and Quick check groups, the Now and Next lines, the row that names the selection and
 * the record note around it, so both drawings and the checklist share them.
 */
export interface GraphContent {
  groups: readonly ProgressGroup[];
  selected?: string;
}

/**
 * A drawing's rows, each a list of spans whose text is at most `width` columns long. Each item that has a key is drawn
 * once, in the order progressGroups lists them; the selected item's label has the tone `selected`.
 */
export type GraphRows = (content: GraphContent, width: number, style: RenderStyle) => Span[][];
