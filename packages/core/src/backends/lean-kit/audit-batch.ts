/**
 * Lean's audit of several files' modules in one process, where each file's audit reads exactly what an audit of its
 * modules alone would read, and is credited as one only when the whole run went through. Lean's audit imports Lean's
 * toolchain twice for each file it audits: once with the project, and once alone, as the clean base its kernel checks
 * the project's constants again on. One run of PddKitAudit.lean with `--request <modules>...` per file imports the
 * imports its files' first modules start with once for all of them, and the toolchain base once for each distinct list
 * of toolchain modules; each file still gets an environment of its own, made only when it is the environment its own
 * import would make (PddKitAudit.lean's `importedAlone`), and its own kernel check.
 *
 * It imports only Node's own modules and pdd-kit modules that do, since the committed trust gate carries it.
 */
import { parseLeanAudit } from "./audit-records.ts";
import { batchCredited, endStep, frameStep, knownRequest, sharesProcess } from "./audit-batch-rules.ts";
import { readAuditBatch } from "../../readers/lean-audit-batch.ts";

/** How one run of the audit ended and what it printed; a program that couldn't start ends with code null. */
export type AuditRun = { code: number | null; stdout: string; stderr: string };

/**
 * The lines each request's frame of a batch run holds, as the run of the audit on that request's modules alone would
 * print them, when audit-batch-rules.ts credits the run's frames; undefined for each request otherwise, and when the
 * reader (readers/lean-audit-batch.ts) finds a line it can't read.
 */
export function creditedFrames(run: AuditRun, requests: readonly (readonly string[])[]): (string | undefined)[] {
  const none = requests.map(() => undefined);
  const exit = run.code ?? -1;
  const { records, unread } = readAuditBatch(run.stdout);
  if (unread.length || !Number.isSafeInteger(exit)) return none;
  const states = requests.map(() => "waiting");
  const bodies = requests.map((): string[] => []);
  let ended = -1;
  let foreign = 0;
  for (const line of records) {
    const count = line.kind === "end" ? line.count : 0;
    if (!Number.isSafeInteger(ended) || !Number.isSafeInteger(line.index) || !Number.isSafeInteger(count)) return none;
    ended = endStep(ended, line.kind, count);
    if ((line.kind === "open" || line.kind === "close") && !knownRequest(line.index, requests.length)) foreign++;
    for (const [request, modules] of requests.entries()) {
      const sameModules = line.modules.length === modules.length && line.modules.every((module, at) => module === modules[at]);
      const before = states[request]!;
      states[request] = frameStep(before, line.kind, line.index, request, sameModules);
      if (before === "open" && states[request] === "open") bodies[request]!.push(line.text);
    }
  }
  const texts = bodies.map(lines => lines.map(line => `${line}\n`).join(""));
  const closed = states.filter(state => state === "closed").length;
  const clean = requests.filter((modules, request) => states[request] === "closed" && !parseLeanAudit(texts[request]!, modules).problems.length).length;
  if (!Number.isSafeInteger(ended)) return none;
  return batchCredited(exit, run.stderr === "", requests.length, closed, clean, ended, foreign) ? texts : none;
}

/**
 * Each request's audit, as a run of the audit on its modules alone gives it, in the requests' order. `audit(args)` runs
 * PddKitAudit.lean on `args` in the Lake package every request reads, and `credited(stdout)` is a run of it that printed
 * `stdout` alone and exited 0. With two requests or more, one run audits them all; when its frames aren't credited, as
 * when it failed, each request is audited alone after it, so its account is the one it always had, refusal and error
 * included.
 */
export async function auditRequests<R extends AuditRun>(requests: readonly (readonly string[])[], audit: (args: readonly string[]) => Promise<R>, credited: (stdout: string) => R): Promise<R[]> {
  const frames = requests.length >= 2 ? creditedFrames(await audit(requests.flatMap(modules => ["--request", ...modules])), requests) : requests.map(() => undefined);
  const runs: R[] = [];
  for (const [request, modules] of requests.entries()) {
    const stdout = frames[request];
    runs.push(stdout === undefined ? await audit(modules) : credited(stdout));
  }
  return runs;
}

/**
 * The files whose audits run in one process, in groups, each in its files' order: the files `sharesProcess` lets
 * share one with the group's first, in the order `files` gives them. `pkg` is a file's Lake package and `modules` the
 * modules its audit reads.
 */
export function auditGroups<T>(files: readonly T[], pkg: (file: T) => string, modules: (file: T) => readonly string[]): T[][] {
  const groups: T[][] = [];
  for (const file of files) {
    const group = groups.find(members => sharesProcess(pkg(members[0]!), pkg(file), modules(members[0]!).length, modules(file).length));
    if (group === undefined) groups.push([file]);
    else group.push(file);
  }
  return groups;
}
