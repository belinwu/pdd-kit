/**
 * The rules pdd-kit runs Lean's audit of several files in one process by (audit-batch.ts), and credits each file's
 * audit from that one run by, as functions of plain values. One run of PddKitAudit.lean with `--request <modules>...`
 * prints, for each request in turn, a line opening its frame (`{"modules":[...],"request":i}`), the lines an
 * audit of those modules alone prints, then `{"replayed":i}` once Lean's kernel has checked that request's constants
 * again; and `{"requests":n}` once every request is done. The frames are credited only when the whole run went through;
 * otherwise each request is audited alone, in a run of its own, as it would be without the batch.
 */

/** Whether the audits of two files may run in one process: their Lake package's folders, and how many modules each audits. */
export function sharesProcess(pkg: string, otherPkg: string, modules: number, otherModules: number): boolean {
  // Two files' audits share a process only when they read the same Lake package, whose search path and build folder the process runs with, and each audits some module
  //@ ensures \result <==> (pkg !== "" && pkg === otherPkg && modules > 0 && otherModules > 0)
  return pkg !== "" && pkg === otherPkg && modules > 0 && otherModules > 0;
}

/**
 * What one line of a batch run's output is, from its object's own keys and the JSON shape of each value (`integer`,
 * `strings` for an array of strings only, `boolean`, ...), in the order the line holds them: `open` a frame, `close` it
 * after the kernel's check, `end` the run, or a `body` line of the frame, which the audit reader reads.
 */
export function batchLineKind(keys: string[], shapes: string[]): string {
  //@ requires keys.length === shapes.length
  //@ ensures \result === "open" <==> (keys.length === 2 && keys[0] === "modules" && shapes[0] === "strings" && keys[1] === "request" && shapes[1] === "integer")
  //@ ensures \result === "close" <==> (keys.length === 1 && keys[0] === "replayed" && shapes[0] === "integer")
  //@ ensures \result === "end" <==> (keys.length === 1 && keys[0] === "requests" && shapes[0] === "integer")
  // A batch line is a frame's opening, its closing, the run's end, each only in exactly its shape, or a line of the audit in the frame
  //@ ensures \result === "open" || \result === "close" || \result === "end" || \result === "body"
  if (keys.length === 2 && keys[0] === "modules" && shapes[0] === "strings" && keys[1] === "request" && shapes[1] === "integer") return "open";
  if (keys.length === 1 && keys[0] === "replayed" && shapes[0] === "integer") return "close";
  if (keys.length === 1 && keys[0] === "requests" && shapes[0] === "integer") return "end";
  return "body";
}

/**
 * Where the frame of request `request` stands after one more line of the run's output, read in order: `waiting` for its
 * opening, `open` (reading its audit's lines), `closed` once the kernel checked it, or `broken` for good. `kind` is the
 * line's kind (batchLineKind), `index` the request an `open` or `close` line names, and `sameModules` whether an `open`
 * line names exactly the request's modules, in its order.
 */
export function frameStep(state: string, kind: string, index: number, request: number, sameModules: boolean): string {
  //@ ensures \result === "waiting" || \result === "open" || \result === "closed" || \result === "broken"
  // A broken frame never mends
  //@ ensures state === "broken" ==> \result === "broken"
  // A frame opens only on a line naming its request with exactly its modules
  //@ ensures \result === "open" <==> ((state === "waiting" && kind === "open" && index === request && sameModules) || (state === "open" && kind === "body"))
  // A frame closes only on its own replay line, straight after its audit's lines, and stays closed
  //@ ensures \result === "closed" <==> ((state === "open" && kind === "close" && index === request) || (state === "closed" && !((kind === "open" || kind === "close") && index === request)))
  // A frame waits for its opening while no line names its request
  //@ ensures \result === "waiting" <==> (state === "waiting" && !((kind === "open" || kind === "close") && index === request))
  if (state === "waiting") {
    if (kind === "open" && index === request) return sameModules ? "open" : "broken";
    if (kind === "close" && index === request) return "broken";
    return "waiting";
  }
  if (state === "open") {
    if (kind === "body") return "open";
    if (kind === "close" && index === request) return "closed";
    return "broken";
  }
  if (state === "closed") {
    if ((kind === "open" || kind === "close") && index === request) return "broken";
    return "closed";
  }
  return "broken";
}

/**
 * The requests the run says it finished after one more line: -1 until its `end` line, which names the count; -2 for good
 * once a line follows that `end`, or a count below 0 is named.
 */
export function endStep(ended: number, kind: string, count: number): number {
  // The run's end counts only as its last line, once
  //@ ensures \result >= 0 <==> (ended === -1 && kind === "end" && count >= 0)
  //@ ensures \result >= 0 ==> \result === count
  //@ ensures \result === -1 <==> (ended === -1 && kind !== "end")
  //@ ensures \result === -2 <==> (ended <= -2 || ended >= 0 || (ended === -1 && kind === "end" && count < 0))
  if (ended === -1 && kind === "end") return count >= 0 ? count : -2;
  if (ended === -1) return -1;
  return -2;
}

/** Whether an opening or closing line naming request `index` names one of the `requests` the run was given. */
export function knownRequest(index: number, requests: number): boolean {
  // A frame's line names a request the run was given, numbered from 0
  //@ ensures \result <==> (index >= 0 && index < requests)
  return index >= 0 && index < requests;
}

/**
 * Whether a batch run's frames are credited as its requests' audits, all of them or none: the run's exit code (-1 when
 * it had none), whether its standard error is empty, how many requests it was given, how many of their frames are
 * closed after the last line (frameStep), how many of them the audit reader read whole, with no problem, closing count
 * included, the requests the run says it finished (endStep), and how many opening or closing lines name a request it
 * wasn't given (knownRequest).
 */
export function batchCredited(exit: number, quiet: boolean, requests: number, closed: number, clean: number, ended: number, foreign: number): boolean {
  // A batch's frames stand for its files' audits only when the run exited 0 with nothing on standard error after ending every request it was given, every frame was opened, read whole with its closing count, and closed by the kernel's check, and no line framed a request it wasn't given
  //@ ensures \result <==> (exit === 0 && quiet && requests >= 2 && closed === requests && clean === requests && ended === requests && foreign === 0)
  return exit === 0 && quiet && requests >= 2 && closed === requests && clean === requests && ended === requests && foreign === 0;
}
