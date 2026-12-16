import type { Drawing } from "./graph-view.ts";
import { fitColumns } from "./columns.ts";
import { flowRows } from "./flow.ts";
import { metroRows } from "./metro.ts";
import { milestones } from "./progress-rules.ts";
import { checklistHeading, checklistRows, clockOf, focusPlan, layoutRows, milestoneShortNames, progressGroups, progressNowNext, recordFootnote, statusMark, type BackendTitles, type ProgressItem, type RenderStyle, type Span } from "./render.ts";
import type { ProgressRecord } from "./progress-record.ts";

/** The width a graph is drawn for when nothing says how wide the screen is, as when an agent relays the output. */
export const printedGraphWidth = 80;

const paintSpans = (spans: readonly Span[], style: RenderStyle) => spans.map(span => span.tone === undefined || style.paint === undefined || span.text === "" ? span.text : style.paint(span.tone, span.text)).join("");

/**
 * The progress as a graph, printed: the checklist's heading, Now and Next and Set up, then the plan drawn as `drawing`,
 * then the note that the record is what pdd-kit noted on this machine. Nothing is selected, and no line is wider than
 * `width`.
 */
export function progressGraph(record: ProgressRecord, titles: BackendTitles = {}, options: { width?: number; style?: RenderStyle; drawing?: Drawing } = {}): string[] {
  const style = options.style ?? {};
  const width = options.width ?? printedGraphWidth;
  const groups = progressGroups(record, titles);
  const planGroups = groups.filter(group => group.label === "Plan" || group.label === "Prove" || group.label === "Ship");
  const { now, next, tone } = progressNowNext(record, titles);
  const top = checklistRows({ ...checklistHeading(record) === undefined ? {} : { heading: checklistHeading(record)! }, now, ...tone === undefined ? {} : { nowTone: tone }, ...next === undefined ? {} : { next }, groups: groups.filter(group => !planGroups.includes(group)) }, style);
  const drawn = planGroups.length === 0 ? [] : (options.drawing === "flow" ? flowRows : metroRows)({ groups: planGroups }, width, style).map(row => paintSpans(row, style));
  const note = groups.length === 0 ? [] : layoutRows([{ kind: "note", left: [{ text: recordFootnote, tone: "muted" }] }], style, width);
  const topLines = layoutRows(top, style, width);
  const lines = [...topLines, ...topLines.length > 0 && drawn.length > 0 ? [""] : [], ...drawn, ...note.length > 0 && (drawn.length > 0 || topLines.length > 0) ? [""] : [], ...note];
  return lines.map(line => fitColumns(line, width, style.ascii ? "." : "…"));
}

/** Text Mermaid shows as itself inside a quoted label: no quote, no line break, and no character that could close the node. */
const mermaidLabel = (text: string) => text.replace(/["\r\n\\[\]{}()<>|#;]/g, " ").replace(/\s+/g, " ").trim();

const mermaidClass = (item: ProgressItem) => item.status === "to-do" ? "todo" : item.status;

/**
 * The focused plan as a Mermaid flow chart, for a pull request or a plan: each milestone a box, the three that decide
 * something a diamond, done steps and the moves back drawn solid, steps still ahead dotted, and each move back an arrow
 * labelled with its time. Undefined when there is no plan.
 */
export function mermaidGraph(record: ProgressRecord, titles: BackendTitles = {}): string | undefined {
  const plan = focusPlan(record);
  if (plan === undefined || record.active?.kind === "quick") return undefined;
  const items = progressGroups(record, titles, { expanded: new Set(milestones.map((_, index) => `fold:plan:${plan.slug}:${index}`)) }).flatMap(group => group.items);
  const stations = items.filter(item => item.milestone !== undefined);
  const decisions = new Set([2, 4, 6]);
  const node = (item: ProgressItem) => {
    const index = item.milestone!;
    const extra = [item.tries, item.redone === undefined ? undefined : `redone ×${item.redone}`].filter(fact => fact !== undefined).join(" · ");
    const label = mermaidLabel(`${statusMark(item.status)} ${milestoneShortNames[index]}${decisions.has(index) ? "?" : ""}${extra === "" ? "" : ` · ${extra}`}`);
    return decisions.has(index) ? `m${index}{"${label}"}:::${mermaidClass(item)}` : `m${index}(["${label}"]):::${mermaidClass(item)}`;
  };
  const lines = ["flowchart TD"];
  stations.forEach((item, at) => {
    const following = stations[at + 1];
    if (following === undefined) return;
    const solid = following.status !== "to-do";
    const answer = decisions.has(item.milestone!) ? (item.milestone === 6 ? "proven" : "yes") : "";
    lines.push(`  ${node(item)} ${solid ? "-->" : "-.->"}${answer === "" ? "" : `|${answer}|`} ${node(following)}`);
  });
  if (stations.length === 1) lines.push(`  ${node(stations[0]!)}`);
  lines.push(`  m6 -.->|blocked or failed| stop(["stops"]):::todo`);
  for (const item of items) {
    if (item.jump === undefined) continue;
    lines.push(`  m${item.jump.from} ==>|"↩ ${clockOf(item.jump.at)}"| m${item.jump.to}`);
  }
  lines.push(
    "  classDef done fill:#dafbe1,stroke:#1a7f37,color:#1a7f37",
    "  classDef now fill:#fff1e5,stroke:#bc4c00,color:#bc4c00,stroke-width:3px",
    "  classDef stopped fill:#ffebe9,stroke:#cf222e,color:#cf222e",
    "  classDef todo fill:#ffffff,stroke:#8c959f,color:#57606a,stroke-dasharray:4 3",
  );
  return lines.join("\n");
}
