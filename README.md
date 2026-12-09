# MO 407222 — mean monochromatic cluster size in plane tilings

Lean 4 formalization of a solution to
[MathOverflow question 407222](https://mathoverflow.net/questions/407222).

The repository is laid out as a Palomar submission: `Challenge.lean` states the
result, `Solution.lean` proves it, and `comparator.json` fixes the declaration
compared. The proof development lives in `MO407222/Part1.lean`–`Part3.lean`
(22,174 lines split into three modules in dependency order).

The main theorem `OMA.S_mo_407222.main` depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

For the square, triangular, hexagonal and Penrose kite-and-dart families:

* the exact finite inclusion–exclusion identity for the mean cluster size in
  every finite patch;
* the infinite fixed-tile mean;
* convergence of the spatial limiting mean, the limit being represented by the
  liminf of the finite-window edge sums. No separate evaluation of that limit
  for the named families is claimed.

For plane tilings in general, the limiting mean is *not* determined by the
limiting corner valence, under either sampling convention — a negative answer to
the corner-universality question in the MathOverflow post. The counterexamples
are explicit tilings, not a classification.

## Build status

* **Lean v4.37.0-rc2** (this repository's toolchain, Palomar's minimum): all
  modules compile. `MO407222.Part1` 38 s, `Part2` 74 s, `Part3` 50 s,
  `Solution` 1.5 s on a GitHub-hosted 4-core runner; `Challenge.lean` also
  compiles on its own. No `sorry` outside the statement module, and
  `#print axioms OMA.S_mo_407222.main` reports exactly
  `[propext, Classical.choice, Quot.sound]`.

* **Lean 4.33.1 + Mathlib** — historical, not a check of this commit: during
  development, before the repository was split into three modules, the
  then-current 61-module layout compiled under Lean 4.33.1 with the same axiom
  set. The committed three-module layout is checked on v4.37.0-rc2 above.

`VERIFICATION.md` records the commands, dates and the measurements behind these
statements.
