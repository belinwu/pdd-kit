import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { pinnedLeanInstalled } from "../src/backends/lean-kit/elan.ts";
import { installLeanHelpers, leanHelperSources, leanHelperTool } from "../src/backends/lean-kit/helper-build.ts";
import { leanHelperFolder, leanHelperPlatform, leanHelperProgram } from "../src/backends/lean-kit/helpers.ts";
import { printedPath, printedTail } from "../src/workflows/lib/printed-path.ts";
import { processFailure, runProcess } from "../src/workflows/lib/processes.ts";

const usage = `Builds Lean's audit and the command reader natively, as pdd-kit tool lemmascript install builds them.

Usage:
  node packages/core/scripts/lean-helpers.ts pins      builds them in a new folder and prints what leanHelperPin in
                                                       src/backends/lean-kit/helpers.ts pins for this platform: the
                                                       SHA-256 of the Lake configuration, of each program's source,
                                                       and of each program built. Run it after a change to either
                                                       program or to the pinned Lean, on each platform you pin.
  node packages/core/scripts/lean-helpers.ts install   builds them into the tools folder, where the trust gate runs
                                                       them, when this platform has pins; exits 1 when they weren't built.`;

const sha256 = (bytes: string | Uint8Array) => createHash("sha256").update(bytes).digest("hex");
const mode = process.argv[2];
if (process.argv.length !== 3 || (mode !== "pins" && mode !== "install")) {
  console.error(usage);
  process.exit(2);
}
const signal = AbortSignal.timeout(30 * 60_000);

if (mode === "install") {
  const start = performance.now();
  const problem = await installLeanHelpers(signal);
  if (problem !== undefined) {
    console.error(printedTail(problem));
    process.exit(1);
  }
  console.log(`The native Lean audit and command reader for ${leanHelperPlatform()} are in ${printedPath(leanHelperFolder())} (${((performance.now() - start) / 1000).toFixed(1)} s).`);
} else {
  const lean = await pinnedLeanInstalled();
  if ("problem" in lean) {
    console.error(lean.problem);
    process.exit(1);
  }
  const sources = await leanHelperSources();
  const dir = await mkdtemp(join(tmpdir(), "pdd-kit-lean-helpers-"));
  try {
    const tool = leanHelperTool(lean, sources);
    for (const command of tool.install(dir)) {
      const result = await runProcess(command.argv, { cwd: dir, signal, env: { ...process.env, ...tool.env?.(dir) } });
      const failure = processFailure(result);
      if (failure !== undefined) {
        console.error(`${command.argv.slice(0, 3).join(" ")} ${failure}\n${printedTail(`${result.stdout}${result.stderr}`)}`);
        process.exit(1);
      }
    }
    const pins = {
      sources: { lakefile: sha256(sources["lakefile.toml"]!), PddKitAudit: sha256(sources["PddKitAudit.lean"]!), PddKitCommands: sha256(sources["PddKitCommands.lean"]!) },
      binaries: { [leanHelperPlatform()]: {
        PddKitAudit: sha256(await readFile(leanHelperProgram(dir, "PddKitAudit"))),
        PddKitCommands: sha256(await readFile(leanHelperProgram(dir, "PddKitCommands"))),
      } },
    };
    console.log(JSON.stringify(pins, null, 2));
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}
