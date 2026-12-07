# Verification record

## Environment

| item | value |
|---|---|
| Lean (local, full check) | `leanprover/lean4:v4.33.1` |
| Mathlib (local, full check) | the `v4.33.1`-compatible checkout used during development |
| Lean (CI, this repository) | `leanprover/lean4:v4.37.0-rc2` |
| Mathlib (CI, this repository) | `c2eaf807294d861704d89fbb9b72dba704741f0a` |
| runner | GitHub Actions `ubuntu-latest`, 4 cores |

## Full check on v4.33.1

The 61 development modules were compiled in dependency order, followed by the
statement module and the solution module. Result: exit code 0, no `sorry`, and

```
#print axioms OMA.S_mo_407222.main
-- 'OMA.S_mo_407222.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Each module also stayed below the 512 KiB source limit used during development.

## Status on v4.37.0-rc2

`lake build Solution` on the CI runner:

* `MO407222.Part1` — 49 s
* `MO407222.Part2` — 86 s
* `MO407222.Part3` — compiles up to `PenroseCoord.certificates_valid` in about
  a minute, then stalls in that one declaration.

`certificates_valid` states that a table of 140 certificates is valid, each
certificate being a list of six-step subdivision words checked by `decide`.
Measurements of that single declaration on the same runner:

| variant | outcome |
|---|---|
| `decide`, `maxHeartbeats 5_000_000` | heartbeat limit hit after 43 s |
| `decide`, `maxHeartbeats 200_000_000` | still running after 73 min |
| `decide`, `maxHeartbeats 0` (unlimited) | cancelled by the six-hour job limit |
| `decide` with each subdivision word computed once per certificate | still running after 5 h 29 min |
| `native_decide` | passes in 47 s, but introduces 140 per-declaration axioms, so it is not used |

The same code runs in seconds on v4.33.1. The slowdown is in kernel reduction
of this `Int`-heavy computation, not in the statement or in any other
declaration; `maxHeartbeats` bounds the elaborator and does not cover it.

## What was adapted for v4.37 / current Mathlib

* `PMF.uniformOfFintype` → `Measure.uniformOfFinset` (return type is a
  `Measure`, not a `PMF`), plus an `IsProbabilityMeasure` instance proved with
  `ENNReal.div_self`.
* `Sym2.ind` constructor renamed `h` → `mk`.
* Two `rw [abs_of_nonneg (hs hp)]` steps that relied on `(LinearMap.snd ℝ ℝ ℝ) p`
  being syntactically `p.2`; replaced by an explicit `have`.
* `TileCode.unitChild` tabulated as eight literal affine maps (values printed by
  `#eval`, cross-checked by the existing `unitChild_corners` and
  `unitChild_scale` `decide` proofs).
