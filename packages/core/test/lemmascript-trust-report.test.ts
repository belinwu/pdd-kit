import "./support/hermetic.ts";
import "./support/setup.ts";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { realpathSync } from "node:fs";
import { readFile, rm, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { test } from "node:test";

import { readReceipt } from "../src/progress/receipts.ts";
import { spawnRun } from "../src/backends/lemmascript/trust.ts";
import { runTool } from "../src/backends/tool-cli.ts";
import { auditRecord, clampReport, fakeTools, inProject, lemmascriptProject, type FakeUnit } from "./support/lemmascript-project.ts";
import { needsNativeAddon } from "./support/native-addon.ts";

const skip = process.platform === "win32" ? "the fake lsc and lake are shell scripts" : needsNativeAddon;
const signal = () => AbortSignal.timeout(900_000);

/** A LemmaScript project of `units`, committed to a git repository of its own, whose fake tools' logs git ignores. */
async function committed(options: { files?: Record<string, string>; units?: Record<string, FakeUnit> } = {}, git = true): Promise<string> {
  const cwd = await lemmascriptProject({ ...options, files: { ".gitignore": "*.log\n", ...options.files } });
  if (git) {
    const run = (...args: string[]) => execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.com", ...args], { cwd, stdio: "pipe" });
    run("init", "-q");
    run("add", ".");
    run("commit", "-q", "-m", "unit");
  }
  return cwd;
}

/** `pdd-kit tool lemmascript <words>` in the project, with what it printed on stdout and stderr. */
async function tool(...words: string[]): Promise<{ code: number; out: string; err: string }> {
  const out: string[] = [];
  const err: string[] = [];
  const [name, ...args] = words;
  const code = await runTool("lemmascript", name, args, { out: text => void out.push(text), err: text => void err.push(text) }, signal());
  return { code, out: out.join(""), err: err.join("") };
}

/** How many times Lean's audit ran since the last call, by the fake lake's log. */
async function auditsRun(cwd: string): Promise<number> {
  const log = join(cwd, "fake-audit-calls.log");
  const count = (await readFile(log, "utf8").catch(() => "")).split("\n").filter(Boolean).length;
  await rm(log, { force: true });
  return count;
}

const header = (files: string) => `The report of these files, as pdd-kit tool lemmascript report --axioms ${files.split(" ").map(file => `'${file}'`).join(" ")} prints it, read from the files the gate read and the audits it credited; it decides nothing:\n`;

/**
 * Runs the gate, then the standalone report with --axioms, then the gate with --report, in the project at `cwd`, and
 * checks the combined run prints the gate's account and exit code, then the header and the standalone report byte for
 * byte. Gives the number of audits each way ran.
 */
async function compare(cwd: string, files: string[]): Promise<{ separate: number; combined: number; trust: { code: number; out: string } }> {
  return inProject(cwd, async () => {
    await auditsRun(cwd);
    const trust = await tool("trust", ...files);
    const report = await tool("report", ...files, "--axioms");
    assert.equal(report.code, 0, report.err);
    const separate = await auditsRun(cwd);
    const combined = await tool("trust", "--report", ...files);
    assert.equal(combined.code, trust.code, "the gate's exit code is the same with --report");
    assert.equal(combined.out, `${trust.out}${header(files.join(" "))}${report.out}`, "the gate's account, then the standalone report byte for byte");
    assert.equal(combined.err, trust.err);
    return { separate, combined: await auditsRun(cwd), trust };
  });
}

test("trust --report prints the gate's account and exit code unchanged, then the standalone report --axioms byte for byte, reading the audit the gate credited instead of running it again", { skip }, async () => {
  const restore = await fakeTools();
  const cwd = await committed({ files: { ".pdd-kit/state/.keep": "" } });
  try {
    const { separate, combined, trust } = await compare(cwd, ["src/clamp.ts"]);
    assert.equal(trust.code, 0, trust.out);
    assert.match(trust.out, /trust account: justified\n$/);
    assert.equal(separate, 2, "trust and report --axioms each audit the unit");
    assert.equal(combined, 1, "trust --report audits it once");
    await inProject(cwd, async () => {
      assert.equal((await tool("trust", "src/clamp.ts")).code, 0);
      const without = (await readReceipt(cwd, "lemmascript", "trust"))?.runs[0];
      assert.equal((await tool("trust", "--report", "src/clamp.ts")).code, 0);
      const withReport = (await readReceipt(cwd, "lemmascript", "trust"))?.runs[0];
      assert.deepEqual(withReport?.targets, [{ path: "src/clamp.ts", folder: false }], "--report is no file the receipt binds");
      assert.deepEqual({ ...withReport, at: "" }, { ...without, at: "" }, "the same receipt as without --report");
    });
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});

test("trust --report matches the standalone report on a failing proof, a stale generated file, warnings and externs", { skip }, async () => {
  const restore = await fakeTools();
  const unit: FakeUnit = {
    report: { functions: clampReport.functions, externs: [{ qualified: "Date.now", flat: "Date_now", requires: [], ensures: [], line: 4 }] },
    gen: { "src/clamp.def.lean": "-- regenerated, unlike the committed file\n" },
    warn: { extract: "a construct lsc reads loosely", gen: "=== on arrays compares structurally" },
  };
  // The audit proves no clamp.spec: the gate fails with NO PROOF, and credits the audit itself.
  const cwd = await committed({ files: { "fake-audit.jsonl": `${auditRecord("clamp.spec_triple", "«clamp.def»", "def", { value: "triple" })}\n` }, units: { "src/clamp.ts": unit } });
  try {
    const { separate, combined, trust } = await compare(cwd, ["src/clamp.ts"]);
    assert.equal(trust.code, 1);
    assert.match(trust.out, /NO PROOF {3}clamp/);
    assert.equal(separate, 2);
    assert.equal(combined, 1, "the failing gate's audit is still credited, so the report reads it");
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});

test("trust --report runs the audit itself, as the standalone report does, for a file whose build failed and so has no audit from the gate", { skip }, async () => {
  const restore = await fakeTools();
  const cwd = await committed({ files: { "fake-lake-fail.txt": "error: unknown module `clamp.proof`\n" } });
  try {
    const { separate, combined, trust } = await compare(cwd, ["src/clamp.ts"]);
    assert.equal(trust.code, 1);
    assert.match(trust.out, /lake build of its Lake package's modules exited 1/);
    assert.equal(separate, 1, "only the report audits");
    assert.equal(combined, 1, "the report audits, since the gate didn't");
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});

test("trust --report prints no report when a file changes while the gate runs, even one written back as it was, and the gate's account and exit code stay its own", { skip }, async () => {
  const restore = await fakeTools();
  const cwd = await committed({ files: { "src/other.ts": "export const other = 1;\n" } });
  try {
    await inProject(cwd, async () => {
      const trust = await tool("trust", "src/clamp.ts");
      for (const edit of ["append src/other.ts", "rewrite src/clamp.proof.lean"]) {
        await writeFile(join(cwd, "fake-audit-edits.txt"), `${edit}\n`);
        const combined = await tool("trust", "--report", "src/clamp.ts");
        assert.equal(combined.code, trust.code);
        assert.equal(combined.out, `${trust.out}No report: the project's files changed, or a file of the unit was written, while the gate and the report read them, so its lines could describe files the gate didn't audit. pdd-kit tool lemmascript report --axioms 'src/clamp.ts' reports on the files as they are now.\n`, edit);
      }
    });
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});

test("trust --report prints no report where the files' fingerprint can't be read, or doesn't read a file of the unit, as a TypeScript file or a proof git ignores", { skip }, async () => {
  const restore = await fakeTools();
  const outside = await committed({}, false);
  const ignored = await committed({ files: { ".gitignore": "*.log\nsrc/clamp.ts\n" } });
  const ignoredProof = await committed({ files: { ".gitignore": "*.log\n*.proof.lean\n" } });
  try {
    for (const [cwd, why] of [
      [outside, "the project's files' fingerprint, which reads git's index and the files it lists as changed, can't be read, so whether they changed while the gate and the report read them can't be told"],
      [ignored, `the project's files' fingerprint doesn't read every file of the unit, its TypeScript files and their Lean files (one is outside the project at ${realpathSync(ignored)}, git doesn't list it, or it is reached through a link), so whether one changed while the gate and the report read them can't be told`],
      [ignoredProof, `the project's files' fingerprint doesn't read every file of the unit, its TypeScript files and their Lean files (one is outside the project at ${realpathSync(ignoredProof)}, git doesn't list it, or it is reached through a link), so whether one changed while the gate and the report read them can't be told`],
    ] as const) {
      await inProject(cwd, async () => {
        const trust = await tool("trust", "src/clamp.ts");
        const combined = await tool("trust", "--report", "src/clamp.ts");
        assert.equal(combined.code, trust.code);
        assert.equal(combined.out, `${trust.out}No report: ${why}. pdd-kit tool lemmascript report --axioms 'src/clamp.ts' reports on the files as they are now.\n`);
      });
    }
  } finally {
    restore();
    await rm(outside, { recursive: true, force: true });
    await rm(ignored, { recursive: true, force: true });
    await rm(ignoredProof, { recursive: true, force: true });
  }
});

test("trust --report with two files reads each file's credited audit, and names each file's report as the standalone report does", { skip }, async () => {
  const restore = await fakeTools();
  const cwd = await committed({
    files: { "src/limit.ts": "//@ requires lo <= hi\nexport function limit(x: number, lo: number, hi: number): number {\n  return x;\n}\n", "src/limit.def.lean": "-- limit\n" },
    units: { "src/clamp.ts": { report: clampReport, gen: {} }, "src/limit.ts": { report: { functions: [{ ...clampReport.functions[0]!, name: "limit", line: 2 }], externs: [] }, gen: {} } },
  });
  try {
    const { separate, combined } = await compare(cwd, ["src/clamp.ts", "src/limit.ts"]);
    // The fake audit prints no request frames, so the gate's batch run isn't credited and each file is audited alone after
    // it, three runs; the standalone report runs the same three, and the combined report none.
    assert.equal(separate, 6);
    assert.equal(combined, 3);
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});

test("the gate's runner reads a character whose bytes two reads split as itself, as the standalone report's runner does, so the audit it hands the report is the one the report would read", async () => {
  // A pipe hands Node.js at most 64 KiB a read: the « starting at byte 65535 has its bytes split between two reads.
  const ran = await spawnRun([process.execPath, "-e", "process.stdout.write('a'.repeat(65535) + '«'.repeat(4))"], process.cwd());
  assert.equal(ran.code, 0);
  assert.equal(ran.stdout, `${"a".repeat(65535)}${"«".repeat(4)}`);
});

test("trust --report names the standalone report's files as a shell reads them, each one word", { skip }, async () => {
  const restore = await fakeTools();
  const cwd = await committed({ files: { "src/my clamp.ts": "export const x = 1;\n" }, units: { "src/my clamp.ts": { report: { functions: [], externs: [] }, gen: {} } } }, false);
  try {
    await inProject(cwd, async () => {
      const combined = await tool("trust", "--report", "src/my clamp.ts");
      assert.match(combined.out, /\. pdd-kit tool lemmascript report --axioms 'src\/my clamp\.ts' reports on the files as they are now\.\n$/);
    });
  } finally {
    restore();
    await rm(cwd, { recursive: true, force: true });
  }
});
