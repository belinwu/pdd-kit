import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { spawnProgramSync, thisNode } from "../../packages/core/src/program-launch.ts";

const usage = `Checks that Lean's native audit and command reader give the trust gate the same account as lean --run: on the
project pdd-status-trial.ts builds, and on copies of it changed to reach the gate's refusals, it runs
\`pdd-kit tool lemmascript trust\` with a tools folder whose Lean programs run through the interpreter and with one
whose native builds are installed, and the committed trust gate this checkout writes with the native one. It compares
the exit code and stdout of each, and stderr but for the lines saying how Lean's programs ran. With a reference
checkout, an earlier pdd-kit that audits each file in a run of its own, its \`trust\` with the native tools must give
the same too.

Usage:
  node tests/support/lean-helper-parity.ts <trial> <interpreted tools> <native tools> <work> [<reference checkout>]

Arguments:
  <trial>              A project pdd-status-trial.ts built, fully proven. It is copied, never changed.
  <interpreted tools>  A tools folder with the pinned lsc and no native Lean programs.
  <native tools>       A tools folder with the pinned lsc and the native Lean programs pdd-kit tool lemmascript install builds.
  <work>               A folder to copy the trial into, once for each change; the copies are removed at the end.
  <reference checkout> A checkout of an earlier pdd-kit, with its packages installed.`;

const args = process.argv.slice(2);
if (args.length < 4 || args.length > 5 || args.some(arg => arg.startsWith("-"))) {
  console.error(usage);
  process.exit(args.includes("-h") || args.includes("--help") ? 0 : 2);
}
const [trial, interpreted, native, workFolder, reference] = args.map(arg => resolve(arg)) as [string, string, string, string, string | undefined];
const checkout = resolve(dirname(fileURLToPath(import.meta.url)), "..", "..");
const unit = ["src/refunds.ts", "src/refunds.test.ts"];

/**
 * Each change to the trial and what the gate must then say: a refusal each, but the unchanged trial's justified account.
 * A build that fails stops the account before Lean's programs run (`refusedFirst`).
 */
const variants: { name: string; change: (dir: string) => void; expect: RegExp; refusedFirst?: true; files?: string[] }[] = [
  { name: "unchanged", change: () => {}, expect: /trust account: justified/ },
  // The files the other way round: the test file's modules are the run's first request.
  { name: "the files swapped", change: () => {}, expect: /trust account: justified/, files: [...unit].reverse() },
  { name: "a refuted SPOT that Lean proves", change: dir => edit(dir, "src/refunds.test.ts", text => text.replace("//@ ensures \\result === 150", "//@ ensures \\result === 100")), expect: /NOT REFUTED refuteOverRefund/ },
  { name: "native_decide", change: dir => edit(dir, "src/refunds.proof.lean", text => `${text}\ntheorem extraNative : (10 : Nat) < 20 := by native_decide\n`), expect: /native_decide trusts the compiler/ },
  { name: "a hand-written axiom", change: dir => edit(dir, "src/refunds.proof.lean", text => `${text}\naxiom extraAxiom : (1 : Nat) = 2\n`), expect: /an axiom lsc didn't write for an extern/ },
  { name: "a declaration the kernel never checked", change: dir => edit(dir, "src/refunds.proof.lean", text => `${text}\nopen Lean in\nset_option debug.skipKernelTC true in\nrun_meta addDecl (.thmDecl { name := \`extraUnchecked, levelParams := [], type := mkConst \`\`False, value := mkConst \`\`True.intro })\n`), expect: /Lean.s audit of src\/refunds\.ts exited 3: .*expected to have type\s+False/ },
  // The test file's audit, the run's second request, rejected by the kernel after the source file's frame closed.
  { name: "a declaration the kernel never checked, in the second file", change: dir => edit(dir, "src/refunds.test.proof.lean", text => `${text}\nopen Lean in\nset_option debug.skipKernelTC true in\nrun_meta addDecl (.thmDecl { name := \`extraUnchecked, levelParams := [], type := mkConst \`\`False, value := mkConst \`\`True.intro })\n`), expect: /Lean.s audit of src\/refunds\.test\.ts exited 3: .*expected to have type\s+False/ },
  { name: "sorry", change: dir => edit(dir, "src/refunds.proof.lean", text => text.replace("velvet_vcgen [refundAmount] with finish [Pure.refundAmount]", "sorry")), expect: /declaration that uses sorry/, refusedFirst: true },
];

function edit(dir: string, file: string, change: (text: string) => string): void {
  const path = join(dir, file);
  const before = readFileSync(path, "utf8");
  const after = change(before);
  if (after === before) throw new Error(`the change to ${file} found nothing to change`);
  writeFileSync(path, after);
}

function run(argv: string[], cwd: string, tools: string): { code: number | null; stdout: string; stderr: string; seconds: number } {
  const start = performance.now();
  const ran = spawnProgramSync(thisNode, argv, { cwd, encoding: "utf8", env: { ...process.env, PDD_KIT_TOOLS_HOME: tools }, maxBuffer: 1 << 28 });
  return { code: ran.status, stdout: ran.stdout, stderr: ran.stderr, seconds: (performance.now() - start) / 1000 };
}

mkdirSync(workFolder, { recursive: true });
const work = mkdtempSync(join(workFolder, "pdd-kit-lean-parity-"));
let failed = false;
try {
  for (const variant of variants) {
    const dir = join(work, variant.name.replace(/\W+/g, "-"));
    cpSync(trial, dir, { recursive: true, verbatimSymlinks: true });
    variant.change(dir);
    const files = variant.files ?? unit;
    const trust = [join(checkout, "bin", "pdd-kit.mjs"), "tool", "lemmascript", "trust", ...files];
    const gate = [join(checkout, ".github", "pdd-kit", "trust-gate.mjs"), "lemmascript", "--root", dir, ...files];
    const slow = run(trust, dir, interpreted);
    const fast = run(trust, dir, native);
    const committed = run(gate, dir, native);
    const earlier = reference === undefined ? undefined : run([join(reference, "bin", "pdd-kit.mjs"), "tool", "lemmascript", "trust", ...files], dir, native);
    /** Standard error but for the lines saying how each of Lean's programs ran. */
    const errors = (stderr: string) => stderr.split("\n").filter(line => !/^(?:PddKitAudit|PddKitCommands) ran /.test(line)).join("\n");
    const ranAsChosen = variant.refusedFirst ? !/ran (natively|through)/.test(`${slow.stderr}${fast.stderr}${committed.stderr}`) : /PddKitAudit ran natively/.test(fast.stderr) && /PddKitAudit ran natively/.test(committed.stderr) && /PddKitAudit ran through Lean's interpreter/.test(slow.stderr);
    const same = slow.code === fast.code && slow.stdout === fast.stdout && fast.code === committed.code && fast.stdout === committed.stdout
      && errors(slow.stderr) === errors(fast.stderr) && errors(fast.stderr) === errors(committed.stderr) && (earlier === undefined || (earlier.code === fast.code && earlier.stdout === fast.stdout && errors(earlier.stderr) === errors(fast.stderr)));
    const expected = variant.expect.test(slow.stdout);
    console.log(`${same && expected && ranAsChosen ? "same" : "DIFFERENT"}  ${variant.name}: exit ${slow.code}/${fast.code}/${committed.code}${earlier === undefined ? "" : `/${earlier.code}`}, interpreted ${slow.seconds.toFixed(1)} s, native ${fast.seconds.toFixed(1)} s, committed gate native ${committed.seconds.toFixed(1)} s${earlier === undefined ? "" : `, reference ${earlier.seconds.toFixed(1)} s`}`);
    if (!same || !expected || !ranAsChosen) {
      failed = true;
      if (!ranAsChosen) console.log(`  Lean's programs didn't run as the tools folders choose:\n${fast.stderr}${committed.stderr}`);
      if (!expected) console.log(`  the account doesn't match ${variant.expect}:\n${slow.stdout}`);
      if (!same) console.log(`--- interpreted\n${slow.stdout}${slow.stderr}\n--- native\n${fast.stdout}${fast.stderr}\n--- committed gate\n${committed.stdout}${committed.stderr}${earlier === undefined ? "" : `\n--- reference\n${earlier.stdout}${earlier.stderr}`}`);
    }
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}
process.exitCode = failed ? 1 : 0;
