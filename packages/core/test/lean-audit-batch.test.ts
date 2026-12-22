import "./support/setup.ts";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { auditGroups, auditRequests, creditedFrames, type AuditRun } from "../src/backends/lean-kit/audit-batch.ts";
import { readAuditBatch } from "../src/readers/lean-audit-batch.ts";

// What an audit of each request's modules alone prints: Lean's audit of a probe project, and of a module with no constants.
const probe = await readFile(new URL("./fixtures/lean-audit/audit-output.jsonl", import.meta.url), "utf8");
const empty = '{"module":"Empty"}\n{"constants":0}\n';
const requests = [["Probe"], ["Empty"]];
const open = (request: number, modules = requests[request]!) => JSON.stringify({ modules, request });
const replayed = (request: number) => JSON.stringify({ replayed: request });
/** PddKitAudit.lean's output for both requests, each framed, then its end. */
const batch = [open(0), probe.trimEnd(), replayed(0), open(1), empty.trimEnd(), replayed(1), JSON.stringify({ requests: 2 })].join("\n") + "\n";
const ran = (stdout: string, code: number | null = 0, stderr = ""): AuditRun => ({ code, stdout, stderr });

test("each credited frame is exactly what the audit of its request's modules alone prints", () => {
  assert.deepEqual(creditedFrames(ran(batch), requests), [probe, empty]);
  // The frames in another order are still each request's own, by the request and modules each names.
  const reordered = [open(1), empty.trimEnd(), replayed(1), open(0), probe.trimEnd(), replayed(0), JSON.stringify({ requests: 2 })].join("\n");
  assert.deepEqual(creditedFrames(ran(reordered), requests), [probe, empty]);
});

test("a batch run's frames are credited, all or none, only after it exited 0 quietly, every frame closed by the kernel's check and the run ended", () => {
  // The kernel rejects the second request after the first's frame closed: the run exits 3, and neither frame counts.
  const late = [open(0), probe.trimEnd(), replayed(0), open(1), empty.trimEnd()].join("\n");
  assert.deepEqual(creditedFrames(ran(late, 3, "Lean's kernel rejects a project declaration"), requests), [undefined, undefined]);
  // Cut anywhere before its end, even with exit 0.
  const lines = batch.trimEnd().split("\n");
  for (let keep = 0; keep < lines.length; keep++) assert.deepEqual(creditedFrames(ran(lines.slice(0, keep).join("\n")), requests), [undefined, undefined], `cut after ${keep} lines`);
  // A count alone, its frame never closed by the kernel's check: no frame counts, the closed one included.
  const unreplayed = batch.replace(`${replayed(1)}\n`, "");
  assert.deepEqual(creditedFrames(ran(unreplayed), requests), [undefined, undefined]);
  // Killed, or with something on standard error.
  assert.deepEqual(creditedFrames(ran(batch, null), requests), [undefined, undefined]);
  assert.deepEqual(creditedFrames(ran(batch, 0, "warning"), requests), [undefined, undefined]);
  // A line after the end, or an end naming another count.
  assert.deepEqual(creditedFrames(ran(`${batch}${JSON.stringify({ requests: 2 })}\n`), requests), [undefined, undefined]);
  assert.deepEqual(creditedFrames(ran(batch.replace('{"requests":2}', '{"requests":3}')), requests), [undefined, undefined]);
});

test("a frame naming other modules, opened twice, or holding another frame's lines or an audit it can't read whole isn't credited", () => {
  // The files swapped: each request's frame names the other's modules.
  const swapped = [open(0, requests[1]), empty.trimEnd(), replayed(0), open(1, requests[0]), probe.trimEnd(), replayed(1), JSON.stringify({ requests: 2 })].join("\n");
  assert.deepEqual(creditedFrames(ran(swapped), requests), [undefined, undefined]);
  // The second frame opens inside the first.
  const nested = [open(0), probe.trimEnd(), open(1), empty.trimEnd(), replayed(1), replayed(0), JSON.stringify({ requests: 2 })].join("\n");
  assert.deepEqual(creditedFrames(ran(nested), requests), [undefined, undefined]);
  // A frame opened again after it closed.
  const again = batch.replace(JSON.stringify({ requests: 2 }), [open(0), probe.trimEnd(), replayed(0), JSON.stringify({ requests: 2 })].join("\n"));
  assert.deepEqual(creditedFrames(ran(again), requests), [undefined, undefined]);
  // A frame whose count disagrees with its constants, or with a line that isn't the audit's: no frame counts.
  assert.deepEqual(creditedFrames(ran(batch.replace('{"constants":0}', '{"constants":1}')), requests), [undefined, undefined]);
  assert.deepEqual(creditedFrames(ran(batch.replace('{"module":"Empty"}', '{"module":"Empty"}\nnot json')), requests), [undefined, undefined]);
  // A line between the frames, or a request named by a number that isn't a safe integer, is a line the reader can't read.
  assert.deepEqual(creditedFrames(ran(batch.replace(`${open(1)}\n`, `a line between them\n${open(1)}\n`)), requests), [undefined, undefined]);
  assert.deepEqual(readAuditBatch(batch.replace(`${open(1)}\n`, `a line between them\n${open(1)}\n`)).unread, ["a line between them"]);
  assert.equal(readAuditBatch(batch.replace('"request":1', '"request":9007199254740993')).unread[0], open(1).replace('"request":1', '"request":9007199254740993'));
  assert.deepEqual(readAuditBatch(batch).unread, [], "the whole run reads");
  // A frame line naming a request the run wasn't given, alone or around lines nothing reads.
  const end = JSON.stringify({ requests: 2 });
  assert.deepEqual(creditedFrames(ran(batch.replace(end, `${replayed(2)}\n${end}`)), requests), [undefined, undefined]);
  assert.deepEqual(creditedFrames(ran(batch.replace(end, `${open(2, ["Other"])}\nnot json\n${replayed(2)}\n${end}`)), requests), [undefined, undefined]);
  assert.deepEqual(creditedFrames(ran(batch.replace(end, `${open(-1, ["Other"])}\n${replayed(-1)}\n${end}`)), requests), [undefined, undefined]);
});

test("auditRequests audits two requests or more in one run, and each request it can't credit from it alone, as before", async () => {
  const calls: string[][] = [];
  const alone = (args: readonly string[]) => ran(args[0] === "Probe" ? probe : empty);
  const audit = (answer: (args: readonly string[]) => AuditRun) => async (args: readonly string[]) => {
    calls.push([...args]);
    return answer(args);
  };
  assert.deepEqual(await auditRequests(requests, audit(args => args[0] === "--request" ? ran(batch) : alone(args)), ran), [ran(probe), ran(empty)]);
  assert.deepEqual(calls, [["--request", "Probe", "--request", "Empty"]], "one run for both");
  calls.length = 0;
  // The kernel rejects the second: each is audited alone, which gives its own answer, the refusal included.
  const late = [open(0), probe.trimEnd(), replayed(0), open(1), empty.trimEnd()].join("\n");
  const rejected = ran(empty, 3, "Lean's kernel rejects a project declaration");
  assert.deepEqual(await auditRequests(requests, audit(args => args[0] === "--request" ? ran(late, 3, rejected.stderr) : args[0] === "Empty" ? rejected : alone(args)), ran), [ran(probe), rejected]);
  assert.deepEqual(calls, [["--request", "Probe", "--request", "Empty"], ["Probe"], ["Empty"]]);
  calls.length = 0;
  // One request is audited alone, as before.
  assert.deepEqual(await auditRequests([["Probe"]], audit(alone), ran), [ran(probe)]);
  assert.deepEqual(calls, [["Probe"]]);
});

test("files share an audit's process only with files of their own Lake package that audit some module", () => {
  const files = [
    { name: "app.ts", pkg: "/work/app", modules: ["app.types", "app.def"] },
    { name: "lib.ts", pkg: "/work/lib", modules: ["lib.types"] },
    { name: "app.test.ts", pkg: "/work/app", modules: ["app.test.types"] },
    { name: "none.ts", pkg: "/work/app", modules: [] },
    { name: "lib.test.ts", pkg: "/work/lib", modules: ["lib.test.types"] },
  ];
  assert.deepEqual(auditGroups(files, file => file.pkg, file => file.modules).map(group => group.map(file => file.name)), [["app.ts", "app.test.ts"], ["lib.ts", "lib.test.ts"], ["none.ts"]]);
});
