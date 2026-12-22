### Added

- `pdd-kit tool lemmascript trust --report <files>` runs the trust gate, then prints what `pdd-kit tool lemmascript report --axioms` prints of the same files, reading Lean's audits from the gate's own run instead of running them again. The gate's account, exit code and receipt are the same as without `--report`. A file whose audit the gate didn't credit, such as one whose build failed, is audited again, as the standalone report does. When a project file changes or a file of the unit is written while the command runs, or git can't fingerprint the unit's files, it prints a `No report:` line instead. On the trial project, the gate and the report take 40 s together instead of 48 s, and on `graph-rules.ts` with `marks.ts`, 745 s instead of 811 s.
  ([#745](https://github.com/githubnext/pdd-kit/issues/745))

### Fixed

- LemmaScript's trust gate, and the committed `trust-gate.mjs`, no longer garble a character whose bytes arrive in two reads of a program's output, such as a `«` in a module's name in a large Lean audit. A garbled character could make the gate refuse a proof it should accept.
  ([#745](https://github.com/githubnext/pdd-kit/issues/745))
