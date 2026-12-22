### Changed

- The LemmaScript skill's attack runs `check`, then `pdd-kit tool lemmascript trust --report <the unit's files>`, which prints the trust account and then the `report --axioms` report from the same run, instead of running `prove` and `report --axioms` separately.
  ([#745](https://github.com/githubnext/pdd-kit/issues/745))
