import type { GraphRows } from "./graph-view.ts";
import { milestoneShortNames, statusMark } from "./render.ts";

/** A placeholder until the drawing lands: one line for each item, in order. */
export const metroRows: GraphRows = (content, width, style) =>
  content.groups.flatMap(group => group.items).map(item => [{ text: `${statusMark(item.status, style)} ${item.milestone === undefined ? item.label : milestoneShortNames[item.milestone]}`.slice(0, Math.max(1, width)), ...item.key !== undefined && item.key === content.selected ? { tone: "selected" as const } : { tone: item.status } }]);
