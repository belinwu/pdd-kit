### Changed

- LemmaScript's proof check and `report --axioms` audit the files of one Lake package in one run of Lean's audit. That run imports the files' common imports and Lean's own modules once, instead of once per file, and still checks each file in an environment of its own, through Lean's kernel. On the trial project, `pdd-kit tool lemmascript trust` takes about 29 s instead of 35 s, with the same peak memory, and prints the same account. When the run fails or prints anything unexpected, each file is audited alone, as before, so refusals and errors read the same.
  ([#744](https://github.com/githubnext/pdd-kit/issues/744))
