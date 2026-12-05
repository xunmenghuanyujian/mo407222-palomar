module
public import MO407222.Part3

/-!
# Solution

`main` is proved from the deflation and repetitivity development in `MO407222`.
-/

namespace OMA.S_mo_407222

open Filter Set MeasureTheory
open scoped BigOperators Classical ENNReal Topology

public theorem main :
    (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
      ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
        edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
    (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
      rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
    (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k)) ∧
    ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell := by
  apply MO407222.main_from_penrose_mean
  intro T hT k hk s
  obtain ⟨U⟩ := MO407222.penrose_uniformTileBounds hT
  exact ⟨_, MO407222.spatialAnswer_of_linearlyRepetitive T U
    (MO407222.penrose_linearlyRepetitive T hT) k hk s⟩

end OMA.S_mo_407222
