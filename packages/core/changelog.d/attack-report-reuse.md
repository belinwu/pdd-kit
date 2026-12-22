### Added

- `pdd-kit tool lemmascript trust --report <files>` runs the trust gate, then prints what `pdd-kit tool lemmascript report --axioms` prints of the same files, reading Lean's audits from the gate's own run instead of running them again. The gate's account, exit code and receipt are the same as without `--report`. A file whose audit the gate didn't credit, such as one whose build failed, is audited again, as the standalone report does. When a project file changes while the command runs, or git can't fingerprint the files, it prints a `No report:` line instead. On the trial project, the gate and the report take 40 s together instead of 48 s, and on `graph-rules.ts` with `marks.ts`, 745 s instead of 811 s.
  ([#745](https://github.com/githubnext/pdd-kit/issues/745))
