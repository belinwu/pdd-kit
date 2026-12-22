/**
 * What `pdd-kit tool lemmascript trust --report` may print after the gate's account: the report `report --axioms` prints
 * of the same files, whose axiom audits it may read from the gate's own run instead of running Lean's audit again.
 *
 * A file's audit is the gate's only when this process's gate run audited the file and credited that audit (the audit
 * exited 0 and its records read whole), its output no longer than the standalone report keeps of an audit's, in the
 * Lake package the report finds for the file, of exactly the modules the report would audit; any other file's audit runs
 * again, as the standalone report runs it. The report is printed only when the project's snapshot read the same before
 * the gate began and after the report was written, and that snapshot covers each file the report reads of the unit:
 * otherwise its lines could describe files the gate never audited.
 */

/**
 * Where the report reads one file's axiom audit from: "gate", the record of the audit this process's gate run credited,
 * or "own", an audit the report runs, as `report --axioms` alone does. `credited` is whether this process's gate run
 * audited the file and credited the audit; `kept` whether its output is no longer than the standalone report keeps of an
 * audit's, which would cut a longer one and say so; `samePackage` whether it ran in the Lake package the report finds
 * for the file; `sameModules` whether it read exactly the modules, in the order, the report would audit.
 */
export function gateReportAudit(credited: boolean, kept: boolean, samePackage: boolean, sameModules: boolean): string {
  // The gate's record stands in for the report's own audit only when the gate credited it, whole as the report would keep it, of the same package and modules
  //@ ensures \result === "gate" <==> (credited && kept && samePackage && sameModules)
  //@ ensures \result === "own" <==> !(credited && kept && samePackage && sameModules)
  if (credited && kept && samePackage && sameModules) return "gate";
  return "own";
}

/**
 * Whether the report is printed after the gate's account. `before` is the project's snapshot read before the gate began,
 * and `after` the one read after the report was written, "" when it couldn't be read; `covered` is whether that
 * snapshot reads every file of the unit the report reads.
 */
export function gateReportShown(before: string, after: string, covered: boolean): boolean {
  // Printed only when the snapshot covering the unit's files read the same before the gate and after the report
  //@ ensures \result <==> (covered && before !== "" && before === after)
  return covered && before !== "" && before === after;
}
