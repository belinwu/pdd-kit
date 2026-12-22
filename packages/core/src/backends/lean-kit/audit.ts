/**
 * Lean's own account of a built project, for the commands that print it. `runLeanAudit` runs pdd-kit's audit program, which
 * loads the built project's modules as data and prints every constant with its pp.all type and value and its axioms; what
 * that means is for the reader to say.
 */
import { fileURLToPath } from "node:url";

import { auditRequests, type AuditRun } from "./audit-batch.ts";
import { parseLeanAudit, type AuditedConstant } from "./audit-records.ts";
import { pinnedLeanEnvironment } from "./elan.ts";
import { leanHelpers } from "./helpers.ts";
import { processFailure, runProcess, truncationNote, type ProcessResult } from "../../workflows/lib/processes.ts";
import { printedTail } from "../../workflows/lib/printed-path.ts";

/** A command a gate ran on a Lean project, shaped like the workflows' verification records. */
export type LeanRun = {
  command: string;
  exit_code: number | null;
  output: string;
  timed_out: boolean;
  /** Set when some of the command's output was dropped; `output` then starts with a line saying what was cut. */
  output_truncated?: true;
};

/** How a Lean run is bounded: `timeoutMs` when a caller gives one; a check or a proof has no wall-clock limit otherwise. */
export type LeanRunOptions = { signal: AbortSignal; timeoutMs?: number; env?: NodeJS.ProcessEnv };

const outputKept = 20_000;

/**
 * The command's stdout and stderr as one text, cut to its last `outputKept` characters, with a first line saying what
 * was cut whenever the process runner or this cut dropped any of it, so lost diagnostics are never silent.
 */
function runOutput(result: ProcessResult, stdout: string, lead?: string): Pick<LeanRun, "output" | "output_truncated"> {
  const joined = `${stdout}${stdout && result.stderr ? "\n" : ""}${result.stderr}`;
  const notes = [
    ...(truncationNote(result) ? [truncationNote(result)!] : []),
    ...(joined.length > outputKept ? [`only the last ${outputKept} characters of its output are shown`] : []),
  ];
  const body = [...(lead ? [lead] : []), ...(notes.length ? [`[output cut: ${notes.join("; ")}]`] : []), printedTail(joined.slice(-outputKept))].join("\n");
  return { output: body, ...(notes.length ? { output_truncated: true as const } : {}) };
}

/** The audit program pdd-kit ships: `lake env lean --run <it> <modules...>` in a built Lake project, or its native build (helpers.ts). */
export const leanAuditProgram = fileURLToPath(new URL("./PddKitAudit.lean", import.meta.url));

export { isAuditedConstant, parseLeanAudit, type AuditedConstant } from "./audit-records.ts";

/** What the audit program found in a built project: its modules and every constant they hold. */
export type LeanAudit = LeanRun & {
  modules: string[];
  constants: AuditedConstant[];
  /** Why the output can't be trusted whole; any problem makes `ok` false. */
  problems: string[];
  ok: boolean;
};

/**
 * Runs the audit program on `modules` of the Lake project at `dir`. Build the project first. With `buildRoots`, the
 * project's constants are those of every module whose .olean lies under one of those build directories, such as a
 * proof project's own and the formal project's it requires; with `allPackages`, those of every module the modules load
 * from outside Lean's own toolchain, every Lake dependency at any depth included; otherwise those under `dir`'s own
 * `.lake/build`.
 */
export async function runLeanAudit(dir: string, options: LeanRunOptions & { modules: readonly string[]; buildRoots?: readonly string[]; allPackages?: boolean }): Promise<LeanAudit> {
  return (await runLeanAudits(dir, { ...options, requests: [options.modules] }))[0]!;
}

/** A run of the audit as audit-batch.ts reads it: `code` is 0 only when it exited 0 with all its output kept. */
type AuditProcess = ProcessResult & AuditRun;

/**
 * Runs the audit program on each of `requests`, the modules of one file each, of the Lake project at `dir`, as
 * runLeanAudit runs it on each alone, and gives back what each found: one run audits them all, each in an environment
 * of its own, and when its frames aren't credited, each is audited alone (audit-batch.ts). Each audit names the
 * command that audits its modules alone.
 */
export async function runLeanAudits(dir: string, options: LeanRunOptions & { requests: readonly (readonly string[])[]; buildRoots?: readonly string[]; allPackages?: boolean }): Promise<LeanAudit[]> {
  const scope = options.allPackages ? ["--all-packages"] : (options.buildRoots ?? []).flatMap(root => ["--build-root", root]);
  const lean = await pinnedLeanEnvironment(dir, options.env ?? process.env);
  if ("problem" in lean) {
    return options.requests.map(modules => {
      const command = ["lake", "env", "lean", "--run", leanAuditProgram, ...scope, ...modules];
      return { command: command.join(" "), exit_code: null, output: lean.problem, timed_out: false, modules: [...modules], constants: [], problems: [lean.problem], ok: false };
    });
  }
  // The pinned toolchain's own lake, and its lean or the native build of the audit (helpers.ts), by absolute path, never
  // ones PATH names: `lake env` puts the workspace's own bin folders first on the PATH it runs its command with (see
  // pinnedLeanInstalled).
  const helpers = leanHelpers(options.env ?? process.env);
  const audit = async (args: readonly string[]): Promise<AuditProcess> => {
    const { argv } = await helpers.command("PddKitAudit", lean, leanAuditProgram, [...scope, ...args]);
    const result = await runProcess(argv, { cwd: dir, timeoutMs: options.timeoutMs, signal: options.signal, env: lean.env });
    return { ...result, code: processFailure(result, options.timeoutMs) === undefined ? 0 : result.exit_code === 0 ? -1 : result.exit_code };
  };
  const runs = await auditRequests(options.requests, audit, creditedRun);
  return Promise.all(options.requests.map(async (modules, at) => {
    const { argv: command } = await helpers.command("PddKitAudit", lean, leanAuditProgram, [...scope, ...modules]);
    return auditOf(command.join(" "), runs[at]!, modules, options.timeoutMs);
  }));
}

/** A run of the audit that printed `stdout` and exited 0 with all its output kept. */
const creditedRun = (stdout: string): AuditProcess => ({ exit_code: 0, stdout, stderr: "", timed_out: false, code: 0 });

/** What the audit of `modules` found, as `command`, the command that audits them alone, ran and ended with `result`. */
function auditOf(command: string, result: ProcessResult, modules: readonly string[], timeoutMs?: number): LeanAudit {
  const problem = processFailure(result, timeoutMs);
  const parsed = parseLeanAudit(result.stdout, modules);
  const problems = problem ? [`the audit ${problem}`, ...parsed.problems] : parsed.problems;
  return {
    command,
    exit_code: result.exit_code,
    ...runOutput(result, problem ? "" : `${parsed.constants.length} constants in ${parsed.modules.join(", ")}`),
    timed_out: result.timed_out,
    ...parsed,
    problems,
    ok: !problems.length,
  };
}

/**
 * The audits of the Lake project at `dir` that runs of the audit program in this process already made, each of
 * `modules` printing `stdout` and exiting 0 with all its output kept, as runLeanAudits gives them, each command the one
 * runLeanAudits would run for it: undefined when the pinned Lean there can't be found, as runLeanAudits would then run
 * nothing.
 */
export async function leanAuditsFrom(dir: string, runs: readonly { modules: readonly string[]; stdout: string }[], env: NodeJS.ProcessEnv = process.env): Promise<LeanAudit[] | undefined> {
  const lean = await pinnedLeanEnvironment(dir, env);
  if ("problem" in lean) return undefined;
  const helpers = leanHelpers(env);
  return Promise.all(runs.map(async ({ modules, stdout }) => {
    const { argv: command } = await helpers.command("PddKitAudit", lean, leanAuditProgram, modules);
    return auditOf(command.join(" "), creditedRun(stdout), modules);
  }));
}
