import assert from "node:assert/strict";
import { test } from "node:test";
import { gateReportAudit, gateReportShown } from "./gate-report-rules.ts";

// pdd_spot: A file whose audit the gate credited, in the package and of the modules the report would audit, is read from the gate's run.
//@ ensures \result === "gate"
export function spotCreditedAuditReused(): string {
  return gateReportAudit(true, true, true);
}
test("spotCreditedAuditReused", () => assert.equal(spotCreditedAuditReused(), "gate"));

// pdd_spot: A file whose audit the gate didn't credit, as when its build failed or the audit exited 1, is audited again, as the standalone report does.
//@ ensures \result === "own"
export function spotUncreditedAuditRuns(): string {
  return gateReportAudit(false, true, true);
}
test("spotUncreditedAuditRuns", () => assert.equal(spotUncreditedAuditRuns(), "own"));

// pdd_spot: A file the gate audited in another Lake package than the report finds, as under another --root, is audited again.
//@ ensures \result === "own"
export function spotOtherPackageRuns(): string {
  return gateReportAudit(true, false, true);
}
test("spotOtherPackageRuns", () => assert.equal(spotOtherPackageRuns(), "own"));

// pdd_spot: A file the gate audited with other modules than the report would, as when a .spec.lean appeared since, is audited again.
//@ ensures \result === "own"
export function spotOtherModulesRun(): string {
  return gateReportAudit(true, true, false);
}
test("spotOtherModulesRun", () => assert.equal(spotOtherModulesRun(), "own"));

// pdd_spot: The files read the same before the gate and after the report, all of them in that reading, print the report.
//@ ensures \result === true
export function spotUnchangedShown(): boolean {
  return gateReportShown("9f2c4e1a7b3d", "9f2c4e1a7b3d", true);
}
test("spotUnchangedShown", () => assert.equal(spotUnchangedShown(), true));

// pdd_spot: A file edited while the gate or the report ran refuses the report.
//@ ensures \result === false
export function spotChangedRefused(): boolean {
  return gateReportShown("9f2c4e1a7b3d", "04be81c2d96a", true);
}
test("spotChangedRefused", () => assert.equal(spotChangedRefused(), false));

// pdd_spot: A project whose files' fingerprint can't be read, as outside a git repository, refuses the report.
//@ ensures \result === false
export function spotUnreadRefused(): boolean {
  return gateReportShown("", "", true);
}
test("spotUnreadRefused", () => assert.equal(spotUnreadRefused(), false));

// pdd_spot: A file the fingerprint doesn't read, as one outside the project, refuses the report even when the fingerprint stayed the same.
//@ ensures \result === false
export function spotUncoveredRefused(): boolean {
  return gateReportShown("9f2c4e1a7b3d", "9f2c4e1a7b3d", false);
}
test("spotUncoveredRefused", () => assert.equal(spotUncoveredRefused(), false));

// pdd_refute: uncredited_audit_reused
//@ skip
//@ ensures \result === "gate"
export function refuteUncreditedAuditReused(): string {
  return gateReportAudit(false, true, true);
}

// pdd_refute: other_package_reused
//@ skip
//@ ensures \result === "gate"
export function refuteOtherPackageReused(): string {
  return gateReportAudit(true, false, true);
}

// pdd_refute: other_modules_reused
//@ skip
//@ ensures \result === "gate"
export function refuteOtherModulesReused(): string {
  return gateReportAudit(true, true, false);
}

// pdd_refute: changed_files_shown
//@ skip
//@ ensures \result === true
export function refuteChangedFilesShown(): boolean {
  return gateReportShown("9f2c4e1a7b3d", "04be81c2d96a", true);
}

// pdd_refute: unread_fingerprint_shown
//@ skip
//@ ensures \result === true
export function refuteUnreadFingerprintShown(): boolean {
  return gateReportShown("", "", true);
}

// pdd_refute: uncovered_file_shown
//@ skip
//@ ensures \result === true
export function refuteUncoveredFileShown(): boolean {
  return gateReportShown("9f2c4e1a7b3d", "9f2c4e1a7b3d", false);
}
