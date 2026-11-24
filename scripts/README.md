Generators for the coded-proof rule files (run from this directory):

- `python genpf.py` writes `rules.lean` (rule formulas `pfRules`, semantics `RPf`, intro lemmas
  `RPf.*`); `PeanoPlaying/PfRules.lean` is `pfrules_head.lean` + `rules.lean` + `pfrules_tail.lean`.
- `python genintro.py` writes `PeanoPlaying/PfIntro.lean` (the rules as HA theorems `I_*`).

The rule list `R` in `genpf.py` is the single source for all three.
