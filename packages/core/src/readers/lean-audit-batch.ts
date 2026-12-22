/**
 * The reader of what one run of Lean's audit over several requests prints (PddKitAudit.lean `--request <modules>...`):
 * each line as audit-batch-rules.ts names it, a frame's opening, its closing, the run's end or a line of the audit in a
 * frame, which the audit reader (audit-records.ts) reads. It reads the output whole: a line outside every frame that
 * isn't an opening or the end, and an opening, closing or end whose number isn't a safe integer, is returned as unread,
 * on which the caller credits nothing.
 */

import { fieldsOf } from "../backends/lean-kit/audit-records.ts";
import { batchLineKind } from "../backends/lean-kit/audit-batch-rules.ts";
import { printedText } from "../workflows/lib/printed-path.ts";

/**
 * One line of the run: its kind (batchLineKind), the request an opening or closing names and the modules an opening
 * names, the requests an end counts, and its text.
 */
export type AuditBatchLine = { kind: string; index: number; modules: string[]; count: number; text: string };

/** The run's output read whole: each line it read, and each line it holds that can't be read as one. */
export type AuditBatchOutput = { records: AuditBatchLine[]; unread: string[] };

/** Reads the output `stdout` of a run of Lean's audit over several requests. */
export function readAuditBatch(stdout: string): AuditBatchOutput {
  const records: AuditBatchLine[] = [];
  const unread: string[] = [];
  const lines = stdout.split("\n");
  if (lines.at(-1) === "") lines.pop();
  let inFrame = false;
  for (const text of lines) {
    let value: unknown;
    try {
      value = JSON.parse(text);
    } catch {
      value = undefined;
    }
    const { keys, shapes } = fieldsOf(value);
    const kind = batchLineKind(keys, shapes);
    const record = value as Record<string, unknown>;
    const number = kind === "open" ? record.request : kind === "close" ? record.replayed : kind === "end" ? record.requests : 0;
    if (!Number.isSafeInteger(number) || (kind === "body" && !inFrame)) {
      unread.push(printedText(text));
      continue;
    }
    if (kind === "open") inFrame = true;
    if (kind === "close" || kind === "end") inFrame = false;
    records.push({ kind, index: kind === "open" || kind === "close" ? number as number : -1, modules: kind === "open" ? record.modules as string[] : [], count: kind === "end" ? number as number : -1, text });
  }
  return { records, unread };
}
