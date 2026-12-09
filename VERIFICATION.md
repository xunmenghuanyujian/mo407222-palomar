# Verification record

## Environment

| item | value |
|---|---|
| Lean (local, full check) | `leanprover/lean4:v4.33.1` |
| Mathlib (local, full check) | the `v4.33.1`-compatible checkout used during development |
| Lean (CI, this repository) | `leanprover/lean4:v4.37.0-rc2` |
| Mathlib (CI, this repository) | `c2eaf807294d861704d89fbb9b72dba704741f0a` |
| runner | GitHub Actions `ubuntu-latest`, 4 cores |

## Historical check on v4.33.1

This check predates the split of the development into three modules: it covers
the earlier 61-module layout under Lean 4.33.1, not the three-module layout in
this repository. It is recorded for provenance; the check of the committed
layout is the v4.37.0-rc2 build below.

The 61 development modules were compiled in dependency order, followed by the
statement module and the solution module. Result: exit code 0, no `sorry`, and

```
#print axioms OMA.S_mo_407222.main
-- 'OMA.S_mo_407222.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Each module also stayed below the 512 KiB source limit used during development.

## Status on v4.37.0-rc2

`lake build Solution` on the CI runner, commit `d8433023`:

| module | time |
|---|---|
| `MO407222.Part1` | 38 s |
| `MO407222.Part2` | 74 s |
| `MO407222.Part3` | 50 s |
| `Solution` | 1.5 s |

`lake env lean Challenge.lean` also succeeds. The only `sorry` in the repository
is the placeholder in the statement module.

## The one real obstacle, and how it was removed

`MO407222.PenroseCoord.certificates_valid` checks a table of 140 subdivision
certificates. Written the obvious way — `decide` on a conjunction inside
`List.all` / `List.any` — the kernel took minutes per case on v4.37 and the
whole theorem did not finish within a six-hour job. Measurements of that single
theorem on the same runner:

| variant | outcome |
|---|---|
| `decide`, `maxHeartbeats 5_000_000` | heartbeat limit after 43 s |
| `decide`, `maxHeartbeats 200_000_000` | still running after 73 min |
| `decide`, `maxHeartbeats 0` (unlimited) | cancelled by the six-hour job limit |
| one subdivision word per certificate instead of one per corner | still running after 5 h 29 min |
| `native_decide` | passes in 47 s but adds 140 per-declaration axioms, so unused |

Bisection showed the cost was *not* arithmetic: a single six-step subdivision,
`shrink 6`, `turn 3`, `rotatedStar` and the certificate table lookups all
reduce in well under a second. The cost came from `decide` building a
`Decidable` instance under a list combinator.

The fix (`oneCheckB`, `coordBeq`, `oneCheckB_spec`) evaluates the obligation as
a boolean — comparisons on the four integer coordinates go through `BEq`
instead of `Decidable` — and converts the resulting `… = true` back to the
proposition once, at the point where the witness is unpacked. With that change
the theorem is checked in the 50 s `Part3` build above.

## What was adapted for current Mathlib

* `PMF.uniformOfFintype` → `Measure.uniformOfFinset` (return type is a
  `Measure`, not a `PMF`), plus an `IsProbabilityMeasure` instance proved with
  `ENNReal.div_self`.
* `Sym2.ind` constructor renamed `h` → `mk`.
* Two `rw [abs_of_nonneg (hs hp)]` steps that relied on `(LinearMap.snd ℝ ℝ ℝ) p`
  being syntactically `p.2`; replaced by an explicit `have`.
* `TileCode.unitChild` tabulated as eight literal affine maps (values printed by
  `#eval`, cross-checked by the existing `unitChild_corners` and
  `unitChild_scale` `decide` proofs).
