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
* convergence of the spatial limiting mean to the explicit edge-sum value;
* the limiting mean is *not* determined by the limiting corner valence, for
  either sampling convention — so the corner-universality question in the
  MathOverflow post has a negative answer.

## Build status

* **Lean 4.33.1 + Mathlib** (the toolchain the development was written
  against): the whole development, `Challenge` and `Solution` compile; no
  `sorry`; `#print axioms OMA.S_mo_407222.main` reports exactly
  `[propext, Classical.choice, Quot.sound]`.
* **Lean v4.37.0-rc2** (this repository's `lean-toolchain`, which is Palomar's
  minimum): everything compiles except
  `MO407222.PenroseCoord.certificates_valid`. That theorem checks a table of
  140 subdivision certificates with `decide`, i.e. it makes the kernel evaluate
  a few thousand six-step tile subdivisions. On v4.37.0-rc2 that reduction is
  one to two orders of magnitude slower than on v4.33.1 and does not finish
  within a six-hour CI job. Everything before it in `Part3.lean` builds in
  about a minute.

`VERIFICATION.md` records the commands, dates and the measurements behind these
statements.
