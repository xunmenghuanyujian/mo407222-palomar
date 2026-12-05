# MO 407222 — mean monochromatic cluster size in plane tilings

Lean 4 formalization of a solution to
[MathOverflow question 407222](https://mathoverflow.net/questions/407222).

The repository is laid out as a Palomar submission: `Challenge.lean` states the
result, `Solution.lean` proves it, and `comparator.json` fixes the declaration
compared. The proof development lives in `MO407222/Part1.lean`–`Part3.lean`.

The main theorem `OMA.S_mo_407222.main` depends only on `propext`,
`Classical.choice` and `Quot.sound`.
