/**
 * What `pdd-kit tool lemmascript trust --report` may print after the gate's account: the report `report --axioms` prints
 * of the same files, whose axiom audits it may read from the gate's own run instead of running Lean's audit again.
 *
 * A file's audit is the gate's only when this process's gate run audited the file and credited that audit (the audit
 * exited 0 and its records read whole), in the Lake package the report finds for the file, of exactly the modules the
 * report would audit; any other file's audit runs again, as the standalone report runs it. The report is printed only
 * when the project's files were read the same before the gate began and after the report was written, and each file the
 * report names is one that reading covers: otherwise its lines could describe files the gate never audited.
 */

/**
 * Where the report reads one file's axiom audit from: "gate", the record of the audit this process's gate run credited,
 * or "own", an audit the report runs, as `report --axioms` alone does. `credited` is whether this process's gate run
 * audited the file and credited the audit; `samePackage` whether it ran in the Lake package the report finds for the
 * file; `sameModules` whether it read exactly the modules, in the order, the report would audit.
 */
export function gateReportAudit(credited: boolean, samePackage: boolean, sameModules: boolean): string {
  // The gate's record stands in for the report's own audit only when the gate credited it, of the same package and modules
  //@ ensures \result === "gate" <==> (credited && samePackage && sameModules)
  //@ ensures \result === "own" <==> !(credited && samePackage && sameModules)
  if (credited && samePackage && sameModules) return "gate";
  return "own";
}

/**
 * Whether the report is printed after the gate's account. `before` is the project's files' fingerprint read before the
 * gate began, and `after` the one read after the report was written, "" when it couldn't be read; `covered` is whether
 * that fingerprint reads every file the report names.
 */
export function gateReportShown(before: string, after: string, covered: boolean): boolean {
  // Printed only when the files the report names were read the same before the gate and after the report
  //@ ensures \result <==> (covered && before !== "" && before === after)
  return covered && before !== "" && before === after;
}
