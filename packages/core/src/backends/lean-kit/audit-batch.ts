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
import { fieldsOf, parseLeanAudit } from "./audit-records.ts";
import { batchCredited, batchLineKind, endStep, frameStep, sharesProcess } from "./audit-batch-rules.ts";

/** How one run of the audit ended and what it printed; a program that couldn't start ends with code null. */
export type AuditRun = { code: number | null; stdout: string; stderr: string };

/**
 * The lines each request's frame of a batch run holds, as the run of the audit on that request's modules alone would
 * print them, when audit-batch-rules.ts credits the run's frames; undefined for each request otherwise.
 */
export function creditedFrames(run: AuditRun, requests: readonly (readonly string[])[]): (string | undefined)[] {
  const lines = run.stdout.split("\n");
  if (lines.at(-1) === "") lines.pop();
  const states = requests.map(() => "waiting");
  const bodies = requests.map((): string[] => []);
  let ended = -1;
  for (const line of lines) {
    let value: unknown;
    try {
      value = JSON.parse(line);
    } catch {
      value = undefined;
    }
    const { keys, shapes } = fieldsOf(value);
    const kind = batchLineKind(keys, shapes);
    const record = value as Record<string, unknown>;
    const index = kind === "open" ? record.request as number : kind === "close" ? record.replayed as number : -1;
    ended = endStep(ended, kind, kind === "end" ? record.requests as number : 0);
    for (const [request, modules] of requests.entries()) {
      const named = kind === "open" ? record.modules as string[] : [];
      const sameModules = named.length === modules.length && named.every((module, at) => module === modules[at]);
      const before = states[request]!;
      states[request] = frameStep(before, kind, index, request, sameModules);
      if (before === "open" && states[request] === "open") bodies[request]!.push(line);
    }
  }
  const texts = bodies.map(lines => lines.map(line => `${line}\n`).join(""));
  const closed = states.filter(state => state === "closed").length;
  const clean = requests.filter((modules, request) => states[request] === "closed" && !parseLeanAudit(texts[request]!, modules).problems.length).length;
  return batchCredited(run.code ?? -1, run.stderr === "", requests.length, closed, clean, ended) ? texts : requests.map(() => undefined);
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
