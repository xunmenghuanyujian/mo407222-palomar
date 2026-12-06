module
public import MO407222.Part1

/-! Part 2 of the MO407222 development. -/

/-! ## MO407222_TwoStep -/

section MO407222_TwoStep

/-! Short monochromatic connections from the first two steps of a graph walk. -/

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

public theorem short_event_cases {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (v w : V) :
    c ∈ (⋃ a : Fin 3, endpointEvent G k a.val v w) ↔ w = v ∨
      (G.Adj v w ∧ c w = c v) ∨
        (v ≠ w ∧ c w = c v ∧ ∃ u, G.Adj v u ∧ G.Adj u w ∧ c u = c v) := by
  simp only [Set.mem_iUnion, endpointEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,p,hlen,_,hcolor⟩
    have hw := hcolor _ p.end_mem_support
    have hlt := a.isLt
    cases p with
    | nil => exact Or.inl rfl
    | cons e q =>
      cases q with
      | nil => exact Or.inr (Or.inl ⟨e,hw⟩)
      | cons e' q' =>
        cases q' with
        | nil =>
          by_cases hvw : v = w
          · exact Or.inl hvw.symm
          · exact Or.inr (Or.inr ⟨hvw,hw,_,e,e',hcolor _ (by simp)⟩)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · rintro (rfl | ⟨hvw,hcolor⟩ | ⟨hne,hw,u,hvu,huw,hu⟩)
    · exact ⟨0,.nil,rfl,by simp,by simp⟩
    · refine ⟨1,.cons hvw .nil,rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvw.ne]
      · simp [hcolor]
    · refine ⟨2,.cons hvu (.cons huw .nil),rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvu.ne, huw.ne, hne]
      · simp [hw,hu]

/-- Vertices at distance exactly two, as a finite set defined by the given
finite neighbor lists. -/
@[expose] public noncomputable def secondNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion (fun u => G.neighborFinset u) \ insert v (G.neighborFinset v)

/-- Common neighbors of two vertices. -/
@[expose] public noncomputable def commonNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v w : V) : Finset V :=
  G.neighborFinset v ∩ G.neighborFinset w

public theorem mass_short_self {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k] (v : V) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v v) = 1 := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v v) = Set.univ := by
    ext c
    simp only [short_event_cases, true_or, Set.mem_univ]
  rw [eq, colorLaw, measure_univ]

public theorem mass_short_neighbor {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k]
    {v w : V} (h : G.Adj v w) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) = (k : ℝ≥0∞)⁻¹ := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) = {c | c v = c w} := by
    ext c
    simp only [short_event_cases, h, h.ne.symm, false_or, true_and, Set.mem_ofPred_eq]
    exact ⟨fun hc => (hc.elim id (fun h' => h'.2.1)).symm, fun hc => Or.inl hc.symm⟩
  rw [eq, measure_color_agreement k h.ne]

public theorem mass_short_nonneighbor {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (k : ℕ) [NeZero k] {v w : V} (hne : v ≠ w)
    (h : ¬ G.Adj v w) : colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      (k : ℝ≥0∞)⁻¹ * (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      {c | c v = c w ∧ ∃ u ∈ commonNeighbors G v w, c u = c v} := by
    ext c
    simp only [short_event_cases, h, hne.symm, false_or, false_and, Set.mem_ofPred_eq,
      commonNeighbors, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨_,hw,u,hvu,huw,hu⟩ => ⟨hw.symm,u,⟨hvu,huw.symm⟩,hu⟩,
      fun ⟨hw,u,⟨hvu,hwu⟩,hu⟩ => ⟨hne,hw.symm,u,hvu,hwu.symm,hu⟩⟩
  rw [eq, measure_color_agreement_via_some k hne _ (by simp [commonNeighbors]) (by simp [commonNeighbors])]

/-- The mean with paths of fewer than three edges is an exact finite sum
over neighbors and distinct distance-two endpoints. -/
public theorem shortPathMean_three {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (k : ℕ) [NeZero k] (v : V) : shortPathMean G k 3 v =
      1 + (G.degree v : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ +
        ∑ w ∈ secondNeighbors G v, (k : ℝ≥0∞)⁻¹ *
          (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  let D := secondNeighbors G v
  let N := G.neighborFinset v
  let f (w : V) := colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w)
  have noRoot : v ∉ N := by simp [N]
  have distant (w : V) (hw : w ∈ D) : w ≠ v ∧ ¬ G.Adj v w := by
    simpa only [D, secondNeighbors, mem_sdiff, mem_insert, mem_neighborFinset, not_or] using (mem_sdiff.mp hw).2
  have separated : Disjoint (insert v N) D :=
    disjoint_left.mpr fun _ hw hi => (mem_sdiff.mp hi).2 hw
  have hfv : f v = 1 := mass_short_self G k v
  unfold shortPathMean
  change (∑' w, f w) = 1 + _ + _
  rw [tsum_eq_sum (s := insert v N ∪ D)]
  · rw [sum_union separated, sum_insert noRoot, hfv]
    congr 1
    · congr 1
      calc
        _ = ∑ _w ∈ N, (k : ℝ≥0∞)⁻¹ := sum_congr rfl fun w hw =>
          mass_short_neighbor G k ((mem_neighborFinset G v w).mp hw)
        _ = _ := by simp [N, card_neighborFinset_eq_degree, nsmul_eq_mul]
    · exact sum_congr rfl fun w hw =>
        mass_short_nonneighbor G k (distant w hw).1.symm (distant w hw).2
  · intro w hw
    have hnot : w ∉ insert v N := fun h => hw (mem_union_left _ h)
    have hne : w ≠ v := fun h => hnot (h ▸ mem_insert_self _ _)
    have hnon : ¬ G.Adj v w := fun h => hnot (mem_insert_of_mem ((mem_neighborFinset G v w).mpr h))
    have hempty : commonNeighbors G v w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hvu,hwu⟩ := mem_inter.mp hu
      exact hw (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hvu,
        (mem_neighborFinset G u w).mpr ((mem_neighborFinset G w u).mp hwu).symm⟩,hnot⟩))
    unfold f
    rw [mass_short_nonneighbor G k hne.symm hnon, hempty]
    simp

#print axioms shortPathMean_three

end MO407222

end MO407222_TwoStep

/-! ## MO407222_Cell -/

section MO407222_Cell

/-! The 30-color rooted estimates for the two plane tilings. -/

namespace MO407222.Tiling

open Finset MO407222.Geometry OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

@[instance_reducible, expose] public def neighborFintype {V U : Type} (G : SimpleGraph V) (e : V ≃ U) (nbr : U → Finset U)
    (h : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : Fintype (G.neighborSet v) :=
  Fintype.ofFinset ((nbr (e v)).map e.symm.toEmbedding) (fun w => by
    simpa only [mem_map_equiv, Equiv.symm_symm, mem_neighborSet] using (h v w).symm)

@[instance_reducible, expose] public noncomputable instance hexNeighborFintype (v : hexTiling.Cell) :
    Fintype (hexTiling.dual.neighborSet v) :=
  neighborFintype hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) v

@[instance_reducible, expose] public noncomputable instance cutNeighborFintype (v : truncTiling.Cell) :
    Fintype (truncTiling.dual.neighborSet v) :=
  neighborFintype truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v


public theorem degree_eq_neighbors {V U : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : G.degree v = (nbr (e v)).card := by
  rw [← card_neighborFinset_eq_degree, ← card_map e.toEmbedding]
  congr 1
  ext w
  simp only [mem_map_equiv, mem_neighborFinset, adj, Equiv.apply_symm_apply]

public theorem short_eq_estimate {V U : Type} [DecidableEq U] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) :
    shortPathMean G 30 3 v = ENNReal.ofReal (shortEstimate nbr (e v) : ℝ) := by
  let S := (nbr (e v)).biUnion nbr \ insert (e v) (nbr (e v))
  have hSec : (secondNeighbors G v).map e.toEmbedding = S := by
    ext w
    simp only [secondNeighbors, S, mem_map_equiv, mem_sdiff, mem_insert, mem_biUnion,
      mem_neighborFinset, adj, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      exact ⟨⟨e u,hvu,huw⟩,fun h => hn (h.imp (fun hh => by simpa using congrArg e.symm hh) id)⟩
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      refine ⟨⟨e.symm u, by simpa using hvu, by simpa using huw⟩,?_⟩
      exact fun h => hn (h.imp (fun h' => by simpa using congrArg e h') id)
  have hCom (w : V) : (commonNeighbors G v w).card = ((nbr (e v)) ∩ (nbr (e w))).card := by
    rw [← card_map e.toEmbedding]
    congr 1
    ext u
    simp only [commonNeighbors, mem_map_equiv, mem_inter, mem_neighborFinset, adj, Equiv.apply_symm_apply]
  have hPow (n : ℕ) : 0 ≤ (1 - (1 - (30 : ℝ)⁻¹) ^ n) := by
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hSum : ∀ w ∈ S, 0 ≤ (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^
      ((nbr (e v)) ∩ (nbr w)).card) := fun _ _ => mul_nonneg (by norm_num) (hPow _)
  rw [shortPathMean_three, degree_eq_neighbors G e nbr adj, shortEstimate]
  push_cast
  change _ = ENNReal.ofReal (1 + (nbr (e v)).card * (30 : ℝ)⁻¹ +
    ∑ w ∈ S, (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^ ((nbr (e v)) ∩ (nbr w)).card))
  rw [ENNReal.ofReal_add (by positivity) (sum_nonneg hSum),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg hSum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30)]
  simp only [ENNReal.ofReal_ofNat]
  congr 1
  rw [← hSec, sum_map]
  apply sum_congr rfl
  intro w _
  rw [hCom, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30), ENNReal.ofReal_ofNat]
  rfl

set_option maxRecDepth 10000 in
public theorem hex_degree (v : hexTiling.Cell) : hexTiling.dual.degree v ≤ 6 := by
  rw [degree_eq_neighbors hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm)]
  exact card_image_le.trans (show directions.card ≤ 6 by decide)

public theorem cut_degree (v : truncTiling.Cell) : truncTiling.dual.degree v ≤ 12 := by
  rw [degree_eq_neighbors truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj]
  exact cutNeighbors_card_le _

/-- A lower bound at each orbit representative, in the order of the
dodecagon and the two orientations of the triangle. -/
public theorem thirty_color_trunc_root_lower :
    (∑ b : Bool, rootMean truncTiling 30 (.inr (0,b))) + rootMean truncTiling 30 (.inl 0) ≥
      ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) := by
  have lower (v : TruncCell) : ENNReal.ofReal ((shortEstimate cutNeighbors (tileIndex v)) : ℝ) ≤
      rootMean truncTiling 30 v := by
    exact le_of_eq_of_le (short_eq_estimate truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v).symm
      ((reachability_mass_short_bounds truncTiling.dual 12 cut_degree 30 3 v).1.trans_eq
        (rootMean_eq_reachability_mass truncTiling 30 v).symm)
  rw [Fintype.sum_bool]
  refine le_trans ?_ (add_le_add (add_le_add (lower (.inr (0,true))) (lower (.inr (0,false)))) (lower (.inl 0)))
  change _ ≤ (ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 true)) : ℝ) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 false)) : ℝ)) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.original 0)) : ℝ)
  rw [estimates_at_representatives.2.2.2, estimates_at_representatives.2.2.1, estimates_at_representatives.2.1]
  push_cast
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- A bound for the hexagonal representative, including every path of
length three or more through the geometric tail. -/
public theorem thirty_color_hex_root_upper :
    rootMean hexTiling 30 (0 : Site) ≤ ENNReal.ofReal (1 + 6/30 + 18/900 - 6/27000 + 1/100) := by
  refine le_of_eq_of_le (rootMean_eq_reachability_mass hexTiling 30 (0 : Site)) ?_
  refine le_trans (reachability_mass_short_bounds hexTiling.dual 6 hex_degree 30 3 (0 : Site)).2 ?_
  have hShort := short_eq_estimate hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) (0 : Site)
  refine le_of_eq_of_le (congrArg (· + ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹) hShort) ?_
  change ENNReal.ofReal ((shortEstimate baseNeighbors 0 : ℚ) : ℝ) +
    ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ ≤ _
  rw [estimates_at_representatives.1]
  push_cast
  have htail : ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ = ENNReal.ofReal (1/100) := by
    have h : (6 : ℝ≥0∞) / 30 = ENNReal.ofReal (6/30) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 30)]
      simp
    rw [h, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  rw [htail, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]

public theorem latticeNeighbors_translate (i j u : Site) (h : latticeNeighbors i j) :
    latticeNeighbors (i+u) (j+u) := by
  rw [latticeNeighbors_iff_directions] at h ⊢
  rwa [add_sub_add_right_eq_sub]

public theorem triangleNeighbors_translate (i j u : Site) (b : Bool) (h : triangleNeighbors i j b) :
    triangleNeighbors (i+u) (j+u) b := by
  obtain ⟨o,ho,he⟩ := (triangleNeighbors_iff_corners i j b).mp h
  apply (triangleNeighbors_iff_corners _ _ _).mpr
  exact ⟨o,ho,by rw [add_right_comm, he]⟩

@[expose] public def hexIndex : (Site × Unit) ≃ hexTiling.Cell where
  toFun := Prod.fst
  invFun i := (i,())
  left_inv := by rintro ⟨i,⟨⟩⟩; rfl
  right_inv := fun _ => rfl

@[expose] public def cutIndex : (Site × Option Bool) ≃ truncTiling.Cell where
  toFun
  | (i,none) => .inl i
  | (i,some b) => .inr (i,b)
  invFun
  | .inl i => (i,none)
  | .inr (i,b) => (i,some b)
  left_inv := by rintro ⟨i,a⟩; cases a <;> rfl
  right_inv := by rintro (i | ⟨i,b⟩) <;> rfl

@[expose] public def hexWindows : LatticeWindows hexTiling Unit where
  index := hexIndex
  adjTranslate := fun u x y h => (hexTiling_dual_adj _ _).mpr
    (latticeNeighbors_translate x.1 y.1 u ((hexTiling_dual_adj _ _).mp h))
  inner := by
    intro r _ x hx
    have h := (mem_latticeSquare _ _).mp hx
    apply (hex_window_sandwich r x.1).1
    exact ⟨by omega, by omega⟩
  outer := by
    intro r x hx
    have h := (hex_window_sandwich r x.1).2 hx
    apply (mem_latticeSquare _ _).mpr
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨by omega, by omega⟩

@[expose] public def cutWindows : LatticeWindows truncTiling (Option Bool) where
  index := cutIndex
  adjTranslate := by
    rintro u ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact (cut_dual_original _ _).mpr (latticeNeighbors_translate i j u ((cut_dual_original i j).mp h))
    · exact ((cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate j i u _ ((cut_dual_triangle_original j i _).mp h.symm))).symm
    · exact (cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate i j u _ ((cut_dual_triangle_original i j _).mp h))
    · exact (cut_dual_no_triangles i j _ _ h).elim
  inner := by
    rintro r hr ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3-1) at hi
    obtain ⟨h₁,h₂⟩ := (mem_latticeSquare _ _).mp hi
    cases b
    · exact (trunc_window_sandwich r (.inl i)).1 ⟨by omega, by omega⟩
    · rw [abs_le] at h₁ h₂
      exact (trunc_window_sandwich r (.inr (i,_))).1 ⟨by omega, by omega, by omega, by omega⟩
  outer := by
    rintro r ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3+2)
    apply (mem_latticeSquare _ _).mpr
    cases b
    · exact (trunc_window_sandwich r (.inl i)).2 hi
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := (trunc_window_sandwich r (.inr (i,_))).2 hi
      exact ⟨abs_le.mpr ⟨h₁,by omega⟩,abs_le.mpr ⟨h₃,by omega⟩⟩

public theorem rootMean_ne_top_of_degree_lt (T : PlaneTiling) [∀ v, Fintype (T.dual.neighborSet v)]
    (d k : ℕ) [NeZero k] (hd : d < k) (degreeBound : ∀ v, T.dual.degree v ≤ d) (v : T.Cell) :
    rootMean T k v ≠ ∞ := by
  have hlt : (d : ℝ≥0∞) / k < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp [NeZero.ne k])) (Or.inl (by simp)), one_mul]
    exact_mod_cast hd
  apply ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
  rw [rootMean_eq_reachability_mass]
  simpa [shortPathMean] using (reachability_mass_short_bounds T.dual d degreeBound k 0 v).2

public theorem hex_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean hexTiling .cell k (spatialAnswer hexTiling .cell k) :=
  hexWindows.hasMean_cell_spatialAnswer k

public theorem trunc_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean truncTiling .cell k (spatialAnswer truncTiling .cell k) :=
  cutWindows.hasMean_cell_spatialAnswer k

/-- The true square-window means for uniformly sampled tiles at thirty
colors differ by at least `148/27000`. -/
public theorem thirty_color_plane_cell_gap : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    HasMean hexTiling .cell 30 (ENNReal.ofReal x) ∧ HasMean truncTiling .cell 30 (ENNReal.ofReal y) ∧
      (148 : ℝ)/27000 ≤ y-x := by
  have hHex := rootMean_ne_top_of_degree_lt hexTiling 6 30 (by decide) hex_degree
  have hCut := rootMean_ne_top_of_degree_lt truncTiling 12 30 (by decide) cut_degree
  let x := (∑ a : Unit, (rootMean hexTiling 30 (hexWindows.index (0,a))).toReal) / (Fintype.card Unit : ℝ)
  let y := (∑ a : Option Bool, (rootMean truncTiling 30 (cutWindows.index (0,a))).toReal) /
    (Fintype.card (Option Bool) : ℝ)
  refine ⟨x,y,by positivity,by positivity,hexWindows.hasMean_cell 30 (fun _ => hHex _),
    cutWindows.hasMean_cell 30 (fun _ => hCut _),?_⟩
  have hx : x ≤ 1 + 6/30 + 18/900 - 6/27000 + 1/100 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top thirty_color_hex_root_upper
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    dsimp only [x]
    rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
    exact h
  have hy : 1 + 6/30 + 32/900 - 8/27000 ≤ y := by
    let a := rootMean truncTiling 30 (.inr (0,true))
    let b := rootMean truncTiling 30 (.inr (0,false))
    let c := rootMean truncTiling 30 (.inl 0)
    have ha : a ≠ ∞ := hCut _
    have hb : b ≠ ∞ := hCut _
    have hc : c ≠ ∞ := hCut _
    have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
    have h : ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) ≤ a+b+c := by
      simpa only [Fintype.sum_bool] using thirty_color_trunc_root_lower
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hc⟩) h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add hab hc, ENNReal.toReal_add ha hb] at h'
    dsimp only [y]
    rw [Fintype.sum_option, Fintype.sum_bool, show (Fintype.card (Option Bool) : ℝ) = 3 by simp]
    change _ ≤ (c.toReal + (a.toReal + b.toReal)) / 3
    linarith
  linarith

/-- Corner incidence also fails to determine the spatial cell-sampled mean. -/
public theorem cell_not_determined_by_corners : ¬ DeterminedByCorners .cell := by
  intro determined
  obtain ⟨x,y,hx,hy,hHex,hCut,gap⟩ := thirty_color_plane_cell_gap
  have equal := determined 30 (by decide) hexTiling truncTiling 3 _ _
    hex_hasCornerMean trunc_hasCornerMean hHex hCut
  have realEqual := congrArg ENNReal.toReal equal
  rw [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] at realEqual
  linarith

#print axioms thirty_color_trunc_root_lower
#print axioms thirty_color_hex_root_upper
#print axioms thirty_color_plane_cell_gap
#print axioms cell_not_determined_by_corners

end MO407222.Tiling

end MO407222_Cell

/-! ## MO407222_Repetitive -/

section MO407222_Repetitive

/-! Uniform limits of superadditive rectangle statistics under linear repetitivity.
The argument follows the rectangle decomposition used by Damanik and Lenz,
*Linear repetitivity, I*, Theorem 1 (https://arxiv.org/abs/math/0005062). -/

namespace MO407222.Rectangle

open Filter Finset Set
open scoped BigOperators Topology

/-- The statistic is superadditive on disjoint rectangular partitions. -/
@[expose] public def Superadditive (F : Rectangle → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Rectangle) (R : ι → Rectangle),
    (∀ i, (R i).Fits B) → Pairwise (fun i j => Disjoint (R i).openRegion (R j).openRegion) →
    (∑ i, (R i).area) = B.area → (∑ i, F (R i)) ≤ F B

/-- Every sufficiently large rectangle contains a copy of each smaller
rectangle, with the same side lengths and at least its statistic. -/
@[expose] public def Repeats (F : Rectangle → ℝ) (c : ℝ) : Prop :=
  ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height →
    ∃ Q : Rectangle, Q.Fits B ∧ Q.width = A.width ∧ Q.height = A.height ∧ F A ≤ F Q

@[expose] public noncomputable def normalized (F : Rectangle → ℝ) (B : Rectangle) : ℝ := F B / B.area

public theorem lower_on_large_rectangles {F : Rectangle → ℝ} (hF : Superadditive F)
    {s a : ℝ} (hs : 0 < s) (ha : ∀ B, B.AtScale s → a ≤ normalized F B)
    {B : Rectangle} (hw : s ≤ B.width) (hh : s ≤ B.height) : a ≤ normalized F B := by
  obtain ⟨m,n,R,hfit,hdisj,harea⟩ := partition_atScale hs hw hh
  apply (le_div_iff₀ B.area_positive).mpr
  calc
    a * B.area = ∑ i, a * (R i).area := by rw [← mul_sum, harea]
    _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => (le_div_iff₀ (R i).area_positive).mp (ha _ (hfit i).2))
    _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea

@[expose] public noncomputable def centralThird (B : Rectangle) : Rectangle :=
  ⟨B.left+B.width/3,B.right-B.width/3,B.bottom+B.height/3,B.top-B.height/3,
    by have h := B.width_pos; dsimp [width]; linarith,
    by have h := B.height_pos; dsimp [height]; linarith⟩

public theorem centralThird_width (B : Rectangle) : (centralThird B).width = B.width/3 := by
  simp [centralThird, width]; ring

public theorem centralThird_height (B : Rectangle) : (centralThird B).height = B.height/3 := by
  simp [centralThird, height]; ring

public theorem add_density_from_copy {F : Rectangle → ℝ} (hF : Superadditive F) {c : ℝ} (hc : 1 ≤ c)
    (hrep : Repeats F c) {s t a : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hts : t ≤ s)
    (ha : ∀ B, B.AtScale t → a ≤ normalized F B) {A B : Rectangle} (hA : A.AtScale s)
    (hB : B.AtScale (3*c*s)) (hbetter : a ≤ normalized F A) :
    a + (1/(6*c)^2) * (normalized F A-a) ≤ normalized F B := by
  have hc' : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hs' : (0 : ℝ) < s := zero_lt_one.trans_le hs
  have hw : c*s ≤ B.width/3 := by linarith [hB.1]
  have hh : c*s ≤ B.height/3 := by linarith [hB.2.2.1]
  obtain ⟨Q,hQ,hqw,hqh,hvalue⟩ :=
    hrep A (centralThird B) s hs hA (by rwa [centralThird_width]) (by rwa [centralThird_height])
  have hpad : t ≤ c*s := hts.trans (by nlinarith)
  obtain ⟨R,hcenter,hfit,hdisj,harea⟩ := partition_around (B := B) (Q := Q) ht
    (by have h := hQ.1; change B.left+B.width/3 ≤ Q.left at h; linarith)
    (by have h := hQ.2.1; change Q.right ≤ B.right-B.width/3 at h; linarith)
    (by have h := hQ.2.2.1; change B.bottom+B.height/3 ≤ Q.bottom at h; linarith)
    (by have h := hQ.2.2.2; change Q.top ≤ B.top-B.height/3 at h; linarith)
    (by rw [hqw]; exact hts.trans hA.1) (by rw [hqh]; exact hts.trans hA.2.2.1)
  have hAq : Q.area = A.area := by simp [area, hqw, hqh]
  let gain := normalized F A - a
  have hgain : 0 ≤ gain := sub_nonneg.mpr hbetter
  let p : Fin 3 × Fin 3 := (1,1)
  have hpiece (i : Fin 3 × Fin 3) :
      a * (R i).area + (if i=p then gain * Q.area else 0) ≤ F (R i) := by
    by_cases hi : i=p
    · subst i
      rw [if_pos rfl, show R p = Q from hcenter, ← add_mul, hAq]
      have he : a+gain = normalized F A := by dsimp [gain]; ring
      rw [he, normalized, div_mul_cancel₀ _ A.area_positive.ne']
      exact hvalue
    · rw [if_neg hi, add_zero]
      exact (le_div_iff₀ (R i).area_positive).mp
        (lower_on_large_rectangles hF ht ha (hfit i).2.1 (hfit i).2.2)
  have htotal : a * B.area + gain * Q.area ≤ F B := by
    calc
      _ = ∑ i, (a * (R i).area + (if i=p then gain * Q.area else 0)) := by
        simp [sum_add_distrib, ← mul_sum, harea]
      _ ≤ ∑ i, F (R i) := sum_le_sum (fun i _ => hpiece i)
      _ ≤ F B := hF B R (fun i => (hfit i).1) hdisj harea
  have hqArea : s^2 ≤ Q.area := hAq ▸ hA.area_lower hs'.le
  have hbArea : B.area ≤ (6*c)^2*s^2 := hB.area_upper.trans (by ring_nf; rfl)
  have hcPow : 0 < (6*c)^2 := by positivity
  have hratio : 1/(6*c)^2 ≤ Q.area/B.area := by
    apply (le_div_iff₀ B.area_positive).mpr
    calc
      _ ≤ 1/(6*c)^2 * ((6*c)^2*s^2) := mul_le_mul_of_nonneg_left hbArea (by positivity)
      _ = s^2 := by field_simp
      _ ≤ _ := hqArea
  have hlower : a + Q.area/B.area * gain ≤ normalized F B := by
    refine (le_div_iff₀ B.area_positive).mpr ?_
    calc
      _ = a*B.area + gain*Q.area := by field_simp [B.area_positive.ne']
      _ ≤ F B := htotal
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio hgain)).trans hlower

/-- A uniformly bounded normalized statistic with superadditivity and
linear repetitivity has one uniform limit on all large rectangles of
aspect ratio at most two. -/
public theorem normalized_uniform_limit {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, ∀ ε > 0, ∃ t ≥ (1 : ℝ), ∀ s ≥ t, ∀ B, B.AtScale s → |normalized F B - L| < ε := by
  let values (s : ℝ) := {q : ℝ | ∃ B : Rectangle, B.AtScale s ∧ normalized F B = q}
  let low (s : ℝ) := sInf (values s)
  let levels := {q : ℝ | ∃ s ≥ (1 : ℝ), low s = q}
  let L := sSup levels
  have hnonempty {s : ℝ} (hs : 1 ≤ s) : (values s).Nonempty := by
    have hs' : 0 < s/2 := by linarith
    refine ⟨normalized F (centered (s/2) hs'),centered (s/2) hs',?_,rfl⟩
    have h := centered_atScale _ hs'
    rwa [show 2*(s/2) = s by ring] at h
  have hlo : ∀ s, BddBelow (values s) := fun _ => ⟨0,by
    rintro _ ⟨B,_,rfl⟩
    exact div_nonneg (hnonneg B) B.area_positive.le⟩
  have hlow (s : ℝ) (B : Rectangle) (h : B.AtScale s) : low s ≤ normalized F B :=
    csInf_le (hlo s) ⟨B,h,rfl⟩
  have hlevels : levels.Nonempty := ⟨low 1,1,le_rfl,rfl⟩
  have hhi : BddAbove levels := ⟨M,by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨_,B,hB,rfl⟩ := hnonempty hs
    exact (hlow s B hB).trans ((div_le_iff₀ B.area_positive).2
      (hbound B (hs.trans hB.1) (hs.trans hB.2.2.1)))⟩
  have hL (s : ℝ) (hs : 1 ≤ s) : low s ≤ L := le_csSup hhi ⟨s,hs,rfl⟩
  have hclose {δ : ℝ} (hδ : 0 < δ) : ∃ t ≥ (1 : ℝ), L-δ < low t := by
    obtain ⟨_,⟨t,ht,rfl⟩,ha⟩ := exists_lt_of_lt_csSup hlevels (sub_lt_self L hδ)
    exact ⟨t,ht,ha⟩
  refine ⟨L,fun ε hε => ?_⟩
  let α : ℝ := 1/(6*c)^2
  have hα : 0 < α := by
    have : (0 : ℝ) < c := zero_lt_one.trans_le hc
    positivity
  let δ := min ε (α*ε/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨t,ht,ha⟩ := hclose hδ
  refine ⟨t,ht,fun s hst B hB => ?_⟩
  have hbase : low t ≤ normalized F B := lower_on_large_rectangles hF (by linarith)
    (hlow t) (hst.trans hB.1) (hst.trans hB.2.2.1)
  have hlower : L-ε < normalized F B := (sub_le_sub_left (min_le_left _ _) _).trans_lt (ha.trans_le hbase)
  have hupper : normalized F B < L+ε := by
    by_contra! hnot
    let C := 3*c*s
    have hC : 1 ≤ C := by
      have hs : 1 ≤ s := ht.trans hst
      dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]
    have hgain : low t + α*ε ≤ low C := by
      apply le_csInf (hnonempty hC)
      rintro _ ⟨D,hD,rfl⟩
      have hh : ε ≤ normalized F B - low t := by linarith [hL t ht]
      have h' := add_density_from_copy hF hc hrep (ht.trans hst) (by linarith : 0<t)
        hst (hlow t) hB hD (by linarith)
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hα.le)).trans h'
    have hδle : δ ≤ α*ε/2 := min_le_right _ _
    have hpos : 0 < α*ε := mul_pos hα hε
    linarith [hL C hC]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

public theorem centered_tendsto_normalized {F : Rectangle → ℝ} {c M : ℝ} (hc : 1 ≤ c)
    (hF : Superadditive F) (hrep : Repeats F c) (hnonneg : ∀ B, 0 ≤ F B)
    (hbound : ∀ B, 1 ≤ B.width → 1 ≤ B.height → F B ≤ M * B.area) :
    ∃ L : ℝ, Tendsto (fun r : ℕ => normalized F (centered ((r : ℝ)+1) (by positivity))) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := normalized_uniform_limit hc hF hrep hnonneg hbound
  refine ⟨L,Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨t,_,ht⟩ := hL ε hε
  obtain ⟨n,hn⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  simpa only [Real.dist_eq] using ht (2*((r : ℝ)+1)) (by linarith)
    (centered ((r : ℝ)+1) (by positivity)) (centered_atScale _ (by positivity))

#print axioms centered_tendsto_normalized

end MO407222.Rectangle

end MO407222_Repetitive

/-! ## MO407222_Spatial -/

section MO407222_Spatial

/-! Reduction of the remaining spatial limit clause to convergence of the
finite statistics. -/

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

/-- The expected total rooted cluster size in a finite graph. -/
@[expose] public noncomputable def expectedClusterMass {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  ∑ v : V, edgeAverage G k (fun H => cellsInCluster H v)

public theorem meanOverColors_cell_eq_mass_div_card {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    meanOverColors .cell G k = expectedClusterMass G k / Fintype.card V := by
  let := Classical.decEq V
  unfold meanOverColors meanInGraph expectedClusterMass
  simp_rw [← finite_edge_average]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (V → Fin k))) (t := (univ : Finset V))]
  ring

public theorem rootAverage_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V) :
    0 ≤ edgeAverage G k (fun H => cellsInCluster H v) := by
  rw [← finite_edge_average]
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Disjoint copies of finite graphs contribute at least the sum of their
cluster masses to the containing graph. Extra edges may increase the mass. -/
public theorem sum_clusterMass_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedClusterMass (G i) k) ≤ expectedClusterMass H k := by
  let f (w : W) := edgeAverage H k (fun H' => cellsInCluster H' w)
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  have hInj (i : I) : Function.Injective (e i) := fun v w h => by
    have ha : (⟨i,v⟩ : Σ j, V j) = ⟨i,w⟩ := he h
    simpa using ha
  calc
    _ ≤ ∑ i, ∑ v : V i, f (e i v) := sum_le_sum (fun i _ => sum_le_sum (fun v _ =>
      finite_rootAverage_le_of_hom (e i) (hInj i) k v))
    _ = ∑ a ∈ (univ : Finset (Σ i, V i)).map emb, f a := by
      rw [sum_map, Fintype.sum_sigma]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => rootAverage_nonneg H k w)

/-- The number of vertices minus the expected number of monochromatic components. -/
@[expose] public noncomputable def expectedComponentDeficit {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  𝔼 c : V → Fin k, ((Fintype.card V : ℚ) - Nat.card (monoGraph G c).ConnectedComponent)

/-- The expected component deficit is superadditive over disjoint embedded graphs. -/
public theorem sum_componentDeficit_le {W I : Type} [Fintype W] [Fintype I]
    {V : I → Type} [∀ i, Fintype (V i)] (H : SimpleGraph W) (G : ∀ i, SimpleGraph (V i))
    (e : ∀ i, G i →g H) (he : Function.Injective (fun a : Σ i, V i => e a.1 a.2))
    (k : ℕ) [NeZero k] : (∑ i, expectedComponentDeficit (G i) k) ≤ expectedComponentDeficit H k := by
  let emb : (Σ i, V i) ↪ W := ⟨fun a => e a.1 a.2,he⟩
  let U := {w : W // w ∉ Set.range emb}
  let := Fintype.ofFinite U
  let equiv : (Σ i, V i) ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range emb))
  have hcard : Fintype.card W = (∑ i, Fintype.card (V i)) + Nat.card U := by
    rw [← Fintype.card_congr equiv, Fintype.card_sum, Fintype.card_sigma, Nat.card_eq_fintype_card]
  let Q (i : I) (c : V i → Fin k) : ℚ := (Fintype.card (V i) : ℚ) - Nat.card (monoGraph (G i) c).ConnectedComponent
  let em (i : I) : V i ↪ W := ⟨e i,fun x y h => by
    have eq : (⟨i,x⟩ : Σ j, V j) = ⟨i,y⟩ := he h
    simpa using eq⟩
  have point (c : W → Fin k) : (∑ i, Q i (c ∘ em i)) ≤
      (Fintype.card W : ℚ) - Nat.card (monoGraph H c).ConnectedComponent := by
    let hom (i : I) : monoGraph (G i) (c ∘ em i) →g monoGraph H c :=
      ⟨em i,fun h => ⟨(e i).map_adj h.1,h.2⟩⟩
    have covered (w : W) (hw : ¬ w ∉ Set.range emb) : ∃ i v, hom i v = w := by
      obtain ⟨⟨i,v⟩,hv⟩ := not_not.mp hw
      exact ⟨i,v,hv⟩
    have hc := componentCount_cover (monoGraph H c) (fun i => monoGraph (G i) (c ∘ em i))
      hom (fun w => w ∉ Set.range emb) covered
    have hcard' := (show (Fintype.card W : ℚ) = (∑ i, (Fintype.card (V i) : ℚ)) + Nat.card U by exact_mod_cast hcard)
    have hc' : (Nat.card (monoGraph H c).ConnectedComponent : ℚ) ≤
        (∑ i, (Nat.card (monoGraph (G i) (c ∘ em i)).ConnectedComponent : ℚ)) + Nat.card U := by
      exact_mod_cast hc
    simp only [Q, sum_sub_distrib]
    linarith
  change (∑ i, 𝔼 c : V i → Fin k, Q i c) ≤ _
  simp_rw [← expect_restrict_embedding (em _) (Q _) ]
  rw [← expect_sum_comm]
  simp only [expectedComponentDeficit, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => point c)) (by positivity)

/-- Capping the mass of a box by a constant times its volume preserves the
superadditive inequality on any finite partition. -/
public theorem sum_min_le_min_sums {I : Type} (s : Finset I) (f g : I → ℝ) :
    (∑ i ∈ s, min (f i) (g i)) ≤ min (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  le_min (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

/-- If all finite caps of a nonnegative sequence converge, the sequence
converges in the extended nonnegative reals. -/
public theorem tendsto_of_capped_limits {X : Type} {l : Filter X} (f : X → ℝ≥0∞)
    (h : ∀ n : ℕ, ∃ m : ℝ≥0∞, Tendsto (fun x => min (f x) (n : ℝ≥0∞)) l (𝓝 m)) :
    ∃ m : ℝ≥0∞, Tendsto f l (𝓝 m) := by
  choose m hm using h
  by_cases hb : ∃ n, m n < (n : ℝ≥0∞)
  · obtain ⟨n,hn⟩ := hb
    refine ⟨m n,(hm n).congr' ?_⟩
    filter_upwards [(tendsto_order.mp (hm n)).2 n hn] with x hx
    by_cases he : f x ≤ (n : ℝ≥0∞)
    · exact min_eq_left he
    · rw [min_eq_right (le_of_not_ge he)] at hx
      exact (lt_irrefl _ hx).elim
  · refine ⟨∞,tendsto_order.2 ⟨?_,fun _ h' => (not_lt_of_ge le_top h').elim⟩⟩
    intro a ha
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ha.ne
    have hlt : a < m n := hn.trans_le (le_of_not_gt fun h' => hb ⟨n,h'⟩)
    filter_upwards [(tendsto_order.mp (hm n)).1 a hlt] with x hx
    exact hx.trans_le (min_le_left _ _)

public theorem inv_expect_le_expect_inv {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (x : Ω → ℝ) (hx : ∀ a, 0 < x a) : (𝔼 a, x a)⁻¹ ≤ 𝔼 a, (x a)⁻¹ := by
  let m := 𝔼 a, x a
  have hm : 0 < m := by
    unfold m
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun a _ => hx a) univ_nonempty) (by exact_mod_cast Fintype.card_pos (α := Ω))
  have ht (a : Ω) : 2*m⁻¹ - x a * (m^2)⁻¹ ≤ (x a)⁻¹ := by
    rw [← one_div (x a), le_div_iff₀ (hx a)]
    field_simp
    nlinarith [sq_nonneg (m-x a)]
  have he : (𝔼 a, (2*m⁻¹ - x a * (m^2)⁻¹)) ≤ (𝔼 a, (x a)⁻¹) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ht a) (by positivity)
  have distrib : (𝔼 a, (x a * (m^2)⁻¹)) = m * (m^2)⁻¹ := by
    conv => left; simp only [Fintype.expect_eq_sum_div_card, ← sum_mul]
    change (∑ a, x a) * (m^2)⁻¹ / (Fintype.card Ω : ℝ) = m * (m^2)⁻¹
    rw [show m = (∑ a, x a) / (Fintype.card Ω : ℝ) from Fintype.expect_eq_sum_div_card _]
    ring
  rw [expect_sub_distrib, expect_const univ_nonempty, distrib] at he
  change (2*m⁻¹ - m * (m^2)⁻¹) ≤ _ at he
  have eq : 2*m⁻¹ - m * (m^2)⁻¹ = m⁻¹ := by field_simp; norm_num
  exact eq ▸ he

public theorem densityAtColor_pos {V K : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (c : V → K) : 0 < densityAtColor G c := by
  unfold densityAtColor
  exact div_pos (by exact_mod_cast Nat.card_pos (α := (monochromatic G c).ConnectedComponent))
    (by exact_mod_cast Fintype.card_pos (α := V))

/-- Once expected component densities converge, the uniformly sampled
component's expected size converges in the extended reals. This includes
divergence to infinity when the limiting density is zero. -/
public theorem graph_component_mean_converges {V : ℕ → Type} {K : Type} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    ∃ m : ℝ≥0∞, Tendsto (fun n => ENNReal.ofReal (expectedUniformComponentSize (K := K) (G n)))
      atTop (𝓝 m) := by
  let D (n : ℕ) := 𝔼 c : V n → K, densityAtColor (G n) c
  have hD (n : ℕ) : 0 < D n := by
    unfold D
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos (fun c _ => densityAtColor_pos (G n) c) univ_nonempty) (by positivity)
  by_cases hp : 0 < ρ
  · exact ⟨ENNReal.ofReal ρ⁻¹,(ENNReal.continuous_ofReal.tendsto _).comp
      (graph_component_mean_tendsto G hd hbound hsize hp hlim)⟩
  · have hz : ρ = 0 := le_antisymm (le_of_not_gt hp)
      (ge_of_tendsto hlim (Eventually.of_forall fun n => (hD n).le))
    have hDinv : Tendsto (fun n => (D n)⁻¹) atTop atTop := by
      apply tendsto_inv_nhdsGT_zero.comp
      rw [nhdsWithin, tendsto_inf, tendsto_principal]
      rw [hz] at hlim
      exact ⟨hlim,Eventually.of_forall hD⟩
    have hInvLe (n : ℕ) : (D n)⁻¹ ≤ expectedUniformComponentSize (K := K) (G n) := by
      have h := inv_expect_le_expect_inv (densityAtColor (K := K) (G n)) (densityAtColor_pos (G n))
      simpa only [expectedUniformComponentSize, densityAtColor, inv_div, D] using h
    exact ⟨∞,ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono hInvLe hDinv)⟩

public theorem meanOverColors_cluster_eq_expectedComponentSize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (meanOverColors .cluster G k : ℝ) = expectedUniformComponentSize (K := Fin k) G := by
  unfold meanOverColors meanInGraph expectedUniformComponentSize
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  push_cast
  apply congrArg (fun a : ℝ => a / (k : ℝ) ^ Fintype.card V)
  exact sum_congr (by ext c; simp) (fun _ _ => rfl)

/-- All other clauses of `main` follow from existence of the spatial limits
for the four named families. This isolates the remaining hypothesis. -/
public theorem main_from_spatial_convergence
    (converges : ∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      ∃ m, HasMean T s k m) :
    (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
      ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
        edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
    (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
      rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
    (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k)) ∧
    ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell := by
  refine ⟨fun T cells _ k _ s => meanOverColors_eq_edgeAverage (T.onCells cells) k s, ?_, ?_,
    Tiling.cluster_not_determined_by_corners, Tiling.cell_not_determined_by_corners⟩
  · intro T k _ v
    exact rootMean_eq_iSup_rootWindowSum T k v
  · intro T hT k hk s
    obtain ⟨_,hm⟩ := converges T hT k hk s
    exact hasMean_spatialAnswer_of_hasMean T s k hm

#print axioms main_from_spatial_convergence
#print axioms sum_clusterMass_le
#print axioms sum_componentDeficit_le
#print axioms tendsto_of_capped_limits
#print axioms graph_component_mean_converges

end MO407222

end MO407222_Spatial

/-! ## MO407222_TileBounds -/

section MO407222_TileBounds

/-! Uniform tile bounds and the geometry of the square windows. -/

namespace MO407222

open Filter Finset Set MeasureTheory OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

public theorem tile_region_nonempty (t : Tile) : t.region.Nonempty := by
  obtain ⟨e⟩ := t.closedDisk
  have h : (0 : Plane) ∈ windowBox 1 := by simp [windowBox, Prod.le_def]
  exact ⟨(e.symm ⟨0,h⟩).val,(e.symm ⟨0,h⟩).property⟩

public theorem region_injective (T : PlaneTiling) : Function.Injective (fun i => (T.tile i).region) := by
  intro i j he
  by_contra hij
  have ht : (_root_.interior (T.tile i).region).Nonempty := by
    apply closure_nonempty_iff.mp
    rw [(T.tile i).regularRegion]
    exact tile_region_nonempty (T.tile i)
  have h := T.disjointInteriors hij
  change (T.tile i).region = (T.tile j).region at he
  change Disjoint (_root_.interior (T.tile i).region) (_root_.interior (T.tile j).region) at h
  rw [← he] at h
  obtain ⟨p,hp⟩ := ht
  exact (Set.disjoint_left.mp h) hp hp

public theorem mem_windowBox_dist (p : Plane) (r : ℕ) : p ∈ windowBox r ↔ dist p 0 ≤ r := by
  simp only [windowBox, Set.mem_Icc, Prod.le_def, Prod.dist_eq, max_le_iff, Prod.fst_zero,
    Prod.snd_zero, Real.dist_eq, sub_zero, abs_le]
  tauto

public theorem rectangle_in_window (B : Rectangle) : ∃ r : ℕ, B.openRegion ⊆ windowBox r := by
  obtain ⟨r,hr⟩ := exists_nat_ge (|B.left|+|B.right|+|B.bottom|+|B.top|)
  refine ⟨r,?_⟩
  rintro p ⟨⟨hl,hr'⟩,⟨hb,ht⟩⟩
  change (-(r : ℝ) ≤ p.1 ∧ -(r : ℝ) ≤ p.2) ∧ (p.1 ≤ r ∧ p.2 ≤ r)
  have hL := abs_nonneg B.left
  have hR := abs_nonneg B.right
  have hB := abs_nonneg B.bottom
  have hT := abs_nonneg B.top
  have hl' : -(r : ℝ) ≤ B.left := by linarith [neg_abs_le B.left]
  have hr'' : B.right ≤ (r : ℝ) := by linarith [le_abs_self B.right]
  have hb' : -(r : ℝ) ≤ B.bottom := by linarith [neg_abs_le B.bottom]
  have ht' : B.top ≤ (r : ℝ) := by linarith [le_abs_self B.top]
  exact ⟨⟨hl'.trans hl.le,hb'.trans hb.le⟩,⟨hr'.le.trans hr'',ht.le.trans ht'⟩⟩

public theorem finite_contained (T : PlaneTiling) (B : Rectangle) :
    {i : T.Cell | (T.tile i).region ⊆ B.openRegion}.Finite := by
  obtain ⟨r,hr⟩ := rectangle_in_window B
  apply (T.finiteWindows r).subset
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact ⟨p,hp,hr (hi hp)⟩

/-- Tiles whose entire region is inside the open rectangle. Using full
tiles makes restrictions to disjoint open rectangles disjoint. -/
@[expose] public noncomputable def containedTiles (T : PlaneTiling) (B : Rectangle) : Finset T.Cell :=
  (finite_contained T B).toFinset

@[simp] public theorem mem_containedTiles (T : PlaneTiling) (B : Rectangle) (i : T.Cell) :
    i ∈ containedTiles T B ↔ (T.tile i).region ⊆ B.openRegion := Set.Finite.mem_toFinset _

public theorem containedTiles_disjoint (T : PlaneTiling) {A B : Rectangle}
    (h : Disjoint A.openRegion B.openRegion) : Disjoint (containedTiles T A) (containedTiles T B) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  exact (Set.disjoint_left.mp h) ((mem_containedTiles T A i).1 hi hp) ((mem_containedTiles T B i).1 hj hp)

public theorem containedTiles_mono (T : PlaneTiling) {A B : Rectangle} (h : A.Fits B) :
    containedTiles T A ⊆ containedTiles T B := by
  intro i hi
  exact (mem_containedTiles T B i).2 (((mem_containedTiles T A i).1 hi).trans h.openRegion_subset)

public theorem window_nonempty (T : PlaneTiling) (r : ℕ) : (T.window r).Nonempty := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ j, (T.tile j).region from
    T.covers.symm ▸ Set.mem_univ 0)
  refine ⟨i,(Tiling.mem_window_iff T r i).2 ⟨0,hi,?_⟩⟩
  rw [mem_windowBox_dist, dist_self]
  positivity

public theorem volume_openRegion (B : Rectangle) :
    volume B.openRegion = ENNReal.ofReal B.area := by
  change (volume.prod volume) (Ioo B.left B.right ×ˢ Ioo B.bottom B.top) = _
  simp only [Measure.prod_prod, Real.volume_Ioo]
  change ENNReal.ofReal B.width * ENNReal.ofReal B.height = ENNReal.ofReal B.area
  exact (ENNReal.ofReal_mul B.width_positive.le).symm

public theorem openRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).openRegion = Metric.ball p r := by
  ext q
  change ((-r+p.1 < q.1 ∧ q.1 < r+p.1) ∧ (-r+p.2 < q.2 ∧ q.2 < r+p.2)) ↔ dist q p < r
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

public theorem closedRegion_square (p : Plane) (r : ℝ) (hr : 0 < r) :
    ((Rectangle.centered r hr).translate p).closedRegion = Metric.closedBall p r := by
  ext q
  change ((-r+p.1 ≤ q.1 ∧ q.1 ≤ r+p.1) ∧ (-r+p.2 ≤ q.2 ∧ q.2 ≤ r+p.2)) ↔ dist q p ≤ r
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

public theorem volume_ball_plane (p : Plane) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball p r) = ENNReal.ofReal ((2*r)^2) := by
  rw [← openRegion_square p r hr, volume_openRegion, Rectangle.area,
    Rectangle.width_translate, Rectangle.height_translate]
  congr 1
  dsimp [Rectangle.centered, Rectangle.width, Rectangle.height]; ring

public theorem volume_closedBall_plane_zero (r : ℕ) :
    volume (windowBox r) = ENNReal.ofReal ((2*(r : ℝ))^2) := by
  have eq : windowBox r = Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r := by
    ext p; simp only [windowBox, Set.mem_Icc, Prod.le_def, mem_prod]; tauto
  rw [eq]
  change (volume.prod volume) _ = _
  simp only [Measure.prod_prod, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) r])]
  congr 1
  ring

/-- Uniform inscribed and circumscribed radii in the product metric. -/
public structure UniformTileBounds (T : PlaneTiling) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  outer_pos : 0 < outerRadius
  center : T.Cell → Plane
  inner_subset : ∀ i, Metric.ball (center i) innerRadius ⊆ _root_.interior (T.tile i).region
  subset_outer : ∀ i, (T.tile i).region ⊆ Metric.closedBall (center i) outerRadius

namespace UniformTileBounds

variable {T : PlaneTiling} (U : UniformTileBounds T)

public theorem inner_balls_disjoint : Pairwise (fun i j : T.Cell =>
    Disjoint (Metric.ball (U.center i) U.innerRadius) (Metric.ball (U.center j) U.innerRadius)) :=
  fun i j h => (T.disjointInteriors h).mono (U.inner_subset i) (U.inner_subset j)

public theorem pack_bound (s : Finset T.Cell) {A : Set Plane} {v : ℝ} (hv : 0 ≤ v)
    (hvol : volume A = ENNReal.ofReal v)
    (h : ∀ i ∈ s, Metric.ball (U.center i) U.innerRadius ⊆ A) :
    (s.card : ℝ) * (2*U.innerRadius)^2 ≤ v := by
  have hm : volume (⋃ i ∈ s, Metric.ball (U.center i) U.innerRadius) ≤ volume A :=
    measure_mono (iUnion₂_subset h)
  have hd : (s : Set T.Cell).PairwiseDisjoint (fun i => Metric.ball (U.center i) U.innerRadius) :=
    fun _ _ _ _ hne => U.inner_balls_disjoint hne
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),hvol] at hm
  simp_rw [volume_ball_plane _ _ U.inner_pos] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff hv).mp hm

public theorem card_contained_le (B : Rectangle) :
    ((containedTiles T B).card : ℝ) ≤ ((2*U.innerRadius)^2)⁻¹ * B.area := by
  have h := U.pack_bound (containedTiles T B) B.area_positive.le (volume_openRegion B) (by
    intro i hi
    exact ((U.inner_subset i).trans interior_subset).trans ((mem_containedTiles T B i).1 hi))
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (by have := U.inner_pos; positivity)).2 h

include U in
public theorem exists_degree_bound : ∃ d : ℕ, ∀ (r : ℕ) (v : ↥(T.window r)),
    ((univ : Finset ↥(T.window r)).filter fun w => (T.patch r).Adj v w).card ≤ d := by
  obtain ⟨d,hd⟩ := exists_nat_ge ((2*(2*U.outerRadius+U.innerRadius))^2 / (2*U.innerRadius)^2)
  refine ⟨d,fun r v => ?_⟩
  let e : ↥(T.window r) ↪ T.Cell := ⟨Subtype.val,Subtype.val_injective⟩
  let N := univ.filter fun w => (T.patch r).Adj v w
  let R := 2*U.outerRadius+U.innerRadius
  have hR : 0 < R := by have := U.outer_pos; have := U.inner_pos; dsimp [R]; positivity
  have hpack := U.pack_bound (N.map e) (sq_nonneg (2*R)) (volume_ball_plane (U.center v.val) R hR) (by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.1 hi
    have hadj : T.dual.Adj v.val w.val := (mem_filter.1 hw).2
    obtain ⟨_,p,q,_,hseg⟩ := hadj
    have hp := hseg (left_mem_segment ℝ p q)
    have hpv := U.subset_outer v.val hp.1
    have hpw := U.subset_outer w.val hp.2
    have hvc : dist (U.center w.val) (U.center v.val) ≤ 2*U.outerRadius := by
      rw [two_mul]
      exact (dist_triangle _ p _).trans (add_le_add (by simpa [dist_comm] using hpw) hpv)
    intro z hz
    change dist z (U.center w.val) < U.innerRadius at hz
    change dist z (U.center v.val) < R
    have ht := dist_triangle z (U.center w.val) (U.center v.val)
    dsimp [R]; linarith)
  rw [card_map] at hpack
  have hN := (le_div_iff₀ (show 0 < (2*U.innerRadius)^2 by have := U.inner_pos; positivity)).2 hpack
  exact_mod_cast hN.trans hd

public theorem card_window_lower (r : ℕ) : ((2*(r : ℝ))^2) ≤
    ((T.window r).card : ℝ) * (2*U.outerRadius)^2 := by
  have hcover' : windowBox r ⊆ ⋃ i ∈ T.window r, Metric.closedBall (U.center i) U.outerRadius := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (show p ∈ ⋃ j, (T.tile j).region from T.covers.symm ▸ mem_univ p)
    exact Set.mem_iUnion₂.2 ⟨i,(Tiling.mem_window_iff T r i).2 ⟨p,hi,hp⟩,U.subset_outer i hi⟩
  have hvol (p : Plane) : volume (Metric.closedBall p U.outerRadius) = ENNReal.ofReal ((2*U.outerRadius)^2) := by
    rw [← closedRegion_square p _ U.outer_pos]
    change (volume.prod volume) (Icc (-U.outerRadius+p.1) (U.outerRadius+p.1) ×ˢ
      Icc (-U.outerRadius+p.2) (U.outerRadius+p.2)) = _
    simp only [Measure.prod_prod, Real.volume_Icc]
    rw [
      show U.outerRadius+p.1-(-U.outerRadius+p.1) = 2*U.outerRadius by ring,
      show U.outerRadius+p.2-(-U.outerRadius+p.2) = 2*U.outerRadius by ring,
      pow_two, ← ENNReal.ofReal_mul (by have := U.outer_pos; positivity)]
  have hm := (measure_mono (μ := volume) hcover').trans (measure_biUnion_finset_le _ _)
  rw [volume_closedBall_plane_zero] at hm
  simp_rw [hvol] at hm
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm

include U in
public theorem card_window_tendsto : Tendsto (fun r => ((T.window r).card : ℝ)) atTop atTop := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  refine tendsto_atTop.2 fun z => ?_
  obtain ⟨n,hn⟩ := exists_nat_ge (max 1 (z*(2*U.outerRadius)^2))
  filter_upwards [eventually_ge_atTop n] with r hr
  have hr' : (n : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := (le_max_left 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  have h₂ := (le_max_right 1 (z*(2*U.outerRadius)^2)).trans (hn.trans hr')
  apply (le_of_mul_le_mul_right ?_ hR)
  exact h₂.trans ((show (r : ℝ) ≤ (2*(r : ℝ))^2 by nlinarith [sq_nonneg ((r : ℝ)-1)]).trans
    (U.card_window_lower r))

public theorem contained_centered_le_window {r : ℕ} (hr : 0 < (r : ℝ)) :
    containedTiles T (Rectangle.centered r hr) ⊆ T.window r := by
  intro i hi
  obtain ⟨p,hp⟩ := tile_region_nonempty (T.tile i)
  have h := (mem_containedTiles T _ i).1 hi hp
  exact (Tiling.mem_window_iff T r i).2 ⟨p,hp,by
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
    exact ⟨⟨h₁.le,h₃.le⟩,⟨h₂.le,h₄.le⟩⟩⟩

public theorem window_le_contained_centered {r d : ℕ} (hd : 2*U.outerRadius < d) :
    T.window r ⊆ containedTiles T (Rectangle.centered ((r : ℝ)+d) (by
      have : (0 : ℝ) < d := by linarith [U.outer_pos]
      positivity)) := by
  intro i hi
  obtain ⟨p,hp,hw⟩ := (Tiling.mem_window_iff T r i).1 hi
  refine (mem_containedTiles T _ i).2 fun q hq => ?_
  have hpc : dist p (U.center i) ≤ U.outerRadius := U.subset_outer i hp
  have hqc : dist q (U.center i) ≤ U.outerRadius := U.subset_outer i hq
  have hw' := (mem_windowBox_dist p r).1 hw
  have hq' : dist q 0 < (r : ℝ)+d := by
    have hqt := dist_triangle q (U.center i) p
    have hqt' := dist_triangle q p (0 : Plane)
    have hcp : dist (U.center i) p ≤ U.outerRadius := by rwa [dist_comm]
    linarith
  have h := hq'
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff, abs_lt] at h
  exact h

end UniformTileBounds

end MO407222

end MO407222_TileBounds

/-! ## MO407222_WindowLimits -/

section MO407222_WindowLimits

/-! Spatial graph statistics for linearly repetitive plane tilings. -/

namespace MO407222

open Filter Finset Set OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

/-- Each patch of full tiles recurs by translation within any rectangle
whose two side lengths are a fixed multiple of the patch's scale. -/
@[expose] public def LinearlyRepetitive (T : PlaneTiling) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A B : Rectangle) (s : ℝ), 1 ≤ s → A.AtScale s →
    c*s ≤ B.width → c*s ≤ B.height → ∃ u : Plane, (A.translate u).Fits B ∧
      ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region

public theorem containedTiles_translate_hom (T : PlaneTiling) (A : Rectangle) (u : Plane)
    (h : ∀ i ∈ containedTiles T A, ∃ j : T.Cell, (T.tile j).region = (fun p => u+p) '' (T.tile i).region) :
    ∃ e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)),
      Function.Injective e := by
  choose f hf using fun i : ↥(containedTiles T A) => h i.val i.property
  have hmem (i : ↥(containedTiles T A)) : f i ∈ containedTiles T (A.translate u) := by
    apply (mem_containedTiles T _ _).2
    rw [hf i]
    rintro _ ⟨p,hp,rfl⟩
    exact Rectangle.add_mem_openRegion_translate ((mem_containedTiles T _ _).1 i.property hp)
  have h_injective : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply region_injective T
    have e : (fun p => u+p) '' (T.tile i.val).region = (fun p => u+p) '' (T.tile j.val).region := by
      rw [← hf i, ← hf j, he]
    apply Set.image_injective.mpr (add_right_injective u)
    exact e
  let e : T.onCells (containedTiles T A) →g T.onCells (containedTiles T (A.translate u)) :=
    ⟨fun i => ⟨f i,hmem i⟩,?_⟩
  · exact ⟨e,fun i j he => h_injective (congrArg Subtype.val he)⟩
  · intro i j hij
    change T.dual.Adj i.val j.val at hij
    change T.dual.Adj (f i) (f j)
    obtain ⟨hne,p,q,hpq,hseg⟩ := hij
    refine ⟨fun h' => hne (congrArg Subtype.val (h_injective h')),u+p,u+q,fun h' => hpq (add_left_cancel h'),?_⟩
    rw [← segment_translate_image ℝ u p q, hf i, hf j]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,(hseg hz).1,rfl⟩,⟨z,(hseg hz).2,rfl⟩⟩

/-- A patch statistic increases at least by the sum of all contributions
from disjoint copies of graphs in the patch. -/
@[expose] public def PatchSuperadditive (T : PlaneTiling) (F : Finset T.Cell → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (s : I → Finset T.Cell) (t : Finset T.Cell)
    (e : ∀ i, T.onCells (s i) →g T.onCells t),
    Function.Injective (fun a : Σ i, ↥(s i) => e a.1 a.2) → (∑ i, F (s i)) ≤ F t

public theorem PatchSuperadditive.le_of_hom {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (e : T.onCells s →g T.onCells t)
    (he : Function.Injective e) : F s ≤ F t := by
  have h : Function.Injective (fun a : Σ _ : Unit, ↥s => e a.2) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ hj
    exact congrArg (Sigma.mk ()) (he hj)
  simpa using hF (fun _ : Unit => s) t (fun _ => e) h

public theorem PatchSuperadditive.mono {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) {s t : Finset T.Cell} (h : s ⊆ t) : F s ≤ F t := by
  let e : T.onCells s →g T.onCells t := ⟨fun i => ⟨i.val,h i.property⟩,fun h' => h'⟩
  exact hF.le_of_hom e (fun _ _ he => Subtype.ext (congrArg (fun v : ↥t => v.val) he))

public theorem PatchSuperadditive.on_containedTiles {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) : Rectangle.Superadditive (fun B => F (containedTiles T B)) := by
  intro I _ B R hfit hdisj _
  let e (i : I) : T.onCells (containedTiles T (R i)) →g T.onCells (containedTiles T B) :=
    ⟨fun v => ⟨v.val,containedTiles_mono T (hfit i) v.property⟩,fun h => h⟩
  apply hF (fun i => containedTiles T (R i)) _ e
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  have he : v.val = w.val := congrArg Subtype.val h
  by_cases hij : i = j
  · subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  · exact ((Finset.disjoint_left.mp (containedTiles_disjoint T (hdisj hij))) v.property
      (he.symm ▸ w.property)).elim

public theorem PatchSuperadditive.repeats {T : PlaneTiling} {F : Finset T.Cell → ℝ}
    (hF : PatchSuperadditive T F) (hrep : LinearlyRepetitive T) :
    ∃ c : ℝ, 1 ≤ c ∧ Rectangle.Repeats (fun B => F (containedTiles T B)) c := by
  obtain ⟨c,hc,h⟩ := hrep
  refine ⟨c,hc,fun A B s hs hA hbw hbh => ?_⟩
  obtain ⟨u,hfit,hu⟩ := h A B s hs hA hbw hbh
  obtain ⟨e,he⟩ := containedTiles_translate_hom T A u hu
  exact ⟨A.translate u,hfit,A.width_translate u,A.height_translate u,hF.le_of_hom e he⟩

@[expose] public noncomputable def cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) : ℝ :=
  min (F B) (m * B.area)

public theorem cap_superadditive {F : Rectangle → ℝ} (hF : Rectangle.Superadditive F) (m : ℝ) :
    Rectangle.Superadditive (cap F m) := by
  intro I _ B R hfit hdisj harea
  refine (sum_min_le_min_sums univ (fun i => F (R i)) (fun i => m*(R i).area)).trans (min_le_min ?_ ?_)
  · exact hF B R hfit hdisj harea
  · rw [← mul_sum, harea]

public theorem cap_repeats {F : Rectangle → ℝ} {c : ℝ} (h : Rectangle.Repeats F c) (m : ℝ) :
    Rectangle.Repeats (cap F m) c := by
  intro A B s hs hA hw hh
  obtain ⟨Q,hfit,hqw,hqh,hf⟩ := h A B s hs hA hw hh
  refine ⟨Q,hfit,hqw,hqh,min_le_min hf (le_of_eq ?_)⟩
  simp [Rectangle.area, hqw, hqh]

public theorem normalized_cap (F : Rectangle → ℝ) (m : ℝ) (B : Rectangle) :
    Rectangle.normalized (cap F m) B = min (Rectangle.normalized F B) m := by
  unfold Rectangle.normalized cap
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr B.area_positive.le),
    show m * B.area * B.area⁻¹ = m by rw [mul_assoc, mul_inv_cancel₀ B.area_positive.ne', mul_one],
    div_eq_mul_inv]

@[expose] public noncomputable def squareArea (r : ℕ) : ℝ := (2*(r : ℝ))^2

public theorem centered_area {r : ℕ} (hr : 0 < (r : ℝ)) :
    (Rectangle.centered r hr).area = squareArea r := by
  dsimp [Rectangle.centered, Rectangle.area, Rectangle.width, Rectangle.height, squareArea]
  ring

public theorem squareArea_pos {r : ℕ} (hr : 0 < r) : 0 < squareArea r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold squareArea
  positivity

public theorem squareArea_mono : Monotone squareArea := by
  intro r s hrs
  have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

public theorem shift_nat_atTop (d : ℕ) : Tendsto (fun r : ℕ => r+d) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_add_right r d) tendsto_id

public theorem squareArea_ratio (d : ℕ) :
    Tendsto (fun r : ℕ => squareArea (r+1+d)/squareArea (r+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).comp (shift_nat_atTop 1)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 2
  have ht : Tendsto (fun r : ℕ => (1 + (d : ℝ)/((r : ℝ)+1))^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero, one_pow] using h'
  refine ht.congr fun r => ?_
  have hn : (0 : ℝ) < (r : ℝ)+1 := by positivity
  simp only [squareArea, Nat.cast_add, Nat.cast_one]
  field_simp

@[expose] public noncomputable def windowDensity {T : PlaneTiling} (F : Finset T.Cell → ℝ) (r : ℕ) : ℝ :=
  F (T.window r)/squareArea r

public theorem capped_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (m : ℕ) : ∃ L : ℝ,
    Tendsto (fun r => min (windowDensity F r) (m : ℝ)) atTop (𝓝 L) := by
  obtain ⟨c,hc,hr⟩ := hF.repeats hrep
  obtain ⟨L,hL⟩ := Rectangle.centered_tendsto_normalized hc (cap_superadditive hF.on_containedTiles m)
    (cap_repeats hr m) (fun B => le_min (hp _) (by positivity [B.area_positive])) (fun B _ _ => min_le_right _ _)
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  have hr (r : ℕ) : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  let v (r : ℕ) := min (F (containedTiles T (Rectangle.centered (r+1 : ℕ) (hr r)))/squareArea (r+1)) (m : ℝ)
  have hv : Tendsto v atTop (𝓝 L) := by
    refine hL.congr fun r => ?_
    rw [normalized_cap]
    have he : Rectangle.centered ((r : ℝ)+1) (by positivity) = Rectangle.centered (r+1 : ℕ) (hr r) := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [he]
    simp only [Rectangle.normalized, centered_area, v]
  have hlarge := ((squareArea_ratio d).mul (hv.comp (shift_nat_atTop d)))
  have halg (r : ℕ) : (r+d)+1 = (r+1)+d := by omega
  have hlow (r : ℕ) : v r ≤ min (windowDensity F (r+1)) m := by
    apply min_le_min_right
    exact div_le_div_of_nonneg_right (hF.mono (UniformTileBounds.contained_centered_le_window (hr r)))
      (squareArea_pos (by omega)).le
  have hhigh (r : ℕ) : min (windowDensity F (r+1)) m ≤ squareArea (r+1+d)/squareArea (r+1) * v (r+d) := by
    let lo := squareArea (r+1)
    let hi := squareArea (r+d+1)
    have hlo : 0 < lo := squareArea_pos (by omega)
    have hhi : 0 < hi := squareArea_pos (by omega)
    have hrat : 1 ≤ hi/lo := (le_div_iff₀ hlo).2 (by simpa using squareArea_mono (show r+1 ≤ r+d+1 by omega))
    have hf' : F (T.window (r+1)) ≤ F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d)))) := by
      have h := hF.mono (U.window_le_contained_centered (r := r+1) hd)
      simpa only [halg, Nat.cast_add, Nat.cast_one] using h
    rw [show squareArea (r+1+d) = hi from congrArg squareArea (halg r).symm]
    let q := F (containedTiles T (Rectangle.centered (r+d+1 : ℕ) (hr (r+d))))
    change min (F (T.window (r+1))/lo) m ≤ (hi/lo) * min (q/hi) m
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min
    · calc
        _ ≤ q/lo := div_le_div_of_nonneg_right hf' hlo.le
        _ = _ := by field_simp
    · exact (by simpa using mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg (α := ℝ) m))
  refine ⟨L,(tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have hlarge' : Tendsto (fun r => squareArea (r+1+d)/squareArea (r+1) * v (r+d)) atTop (𝓝 L) := by
    simpa only [one_mul, Function.comp_def] using hlarge
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv hlarge' hlow hhigh

public theorem windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) : ∃ m : ℝ≥0∞, Tendsto (fun r => ENNReal.ofReal (windowDensity F r)) atTop (𝓝 m) := by
  apply tendsto_of_capped_limits
  intro n
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp n
  refine ⟨ENNReal.ofReal L,?_⟩
  simpa only [Function.comp_def, ENNReal.ofReal_min, ENNReal.ofReal_natCast] using
    (ENNReal.continuous_ofReal.tendsto L).comp hL

public theorem eventually_windowDensity_le {T : PlaneTiling} (U : UniformTileBounds T)
    {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F) (hcard : ∀ s, F s ≤ s.card) :
    ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, windowDensity F r ≤ M := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2*U.outerRadius)
  let a := ((2*U.innerRadius)^2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hratio := (tendsto_order.1 (squareArea_ratio d)).2 2 (by norm_num)
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 hratio
  refine ⟨a*2,?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with r hr
  have rp : 0 < r := by omega
  have hA : 0 < squareArea r := squareArea_pos rp
  have hR := hn (r-1) (by omega)
  have one_add : r-1+1 = r := by omega
  rw [one_add] at hR
  have hr' : (0 : ℝ) < r := by exact_mod_cast rp
  let B := Rectangle.centered ((r : ℝ)+d) (by positivity)
  have haB : B.area = squareArea (r+d) := by
    have hrd : (0 : ℝ) < ((r+d : ℕ) : ℝ) := by positivity
    simpa only [B, Nat.cast_add] using centered_area hrd
  have h' : F (T.window r) ≤ a * squareArea (r+d) := by
    calc
      _ ≤ F (containedTiles T B) := hF.mono (U.window_le_contained_centered hd)
      _ ≤ ((containedTiles T B).card : ℝ) := hcard _
      _ ≤ a * squareArea (r+d) := by rw [← haB]; exact U.card_contained_le B
  calc
    windowDensity F r ≤ (a*squareArea (r+d))/squareArea r := div_le_div_of_nonneg_right h' hA.le
    _ = a*(squareArea (r+d)/squareArea r) := by ring
    _ ≤ a*2 := mul_le_mul_of_nonneg_left hR.le ha

public theorem bounded_windowDensity_tendsto {T : PlaneTiling} (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) {F : Finset T.Cell → ℝ} (hF : PatchSuperadditive T F)
    (hp : ∀ a, 0 ≤ F a) (hcard : ∀ s, F s ≤ s.card) : ∃ L : ℝ,
    Tendsto (windowDensity F) atTop (𝓝 L) := by
  obtain ⟨M,hM⟩ := eventually_windowDensity_le U hF hcard
  obtain ⟨m,hm⟩ := exists_nat_ge M
  obtain ⟨L,hL⟩ := capped_windowDensity_tendsto U hrep hF hp m
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [hM] with r hr
  exact min_eq_left (hr.trans hm)

public theorem card_superadditive (T : PlaneTiling) : PatchSuperadditive T (fun s => s.card) := by
  intro I _ s t e he
  have h := Fintype.card_le_of_injective (fun a : Σ i, ↥(s i) => e a.1 a.2) he
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_coe] at h
  change (∑ i, ((s i).card : ℝ)) ≤ t.card
  exact_mod_cast h

@[expose] public noncomputable def patchMass (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedClusterMass (T.onCells s) k

@[expose] public noncomputable def patchDeficit (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : ℝ :=
  expectedComponentDeficit (T.onCells s) k

public theorem patchMass_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchMass T k) := by
  intro I _ s t e he
  change (∑ i, (expectedClusterMass (T.onCells (s i)) k : ℝ)) ≤ (expectedClusterMass (T.onCells t) k : ℝ)
  exact_mod_cast sum_clusterMass_le (T.onCells t) (fun i => T.onCells (s i)) e he k

public theorem patchDeficit_superadditive (T : PlaneTiling) (k : ℕ) [NeZero k] :
    PatchSuperadditive T (patchDeficit T k) := by
  intro I _ s t e he
  change (∑ i, (expectedComponentDeficit (T.onCells (s i)) k : ℝ)) ≤ (expectedComponentDeficit (T.onCells t) k : ℝ)
  exact_mod_cast sum_componentDeficit_le (T.onCells t) (fun i => T.onCells (s i)) e he k

public theorem patchMass_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchMass T k s := by
  unfold patchMass expectedClusterMass
  exact_mod_cast sum_nonneg fun v _ => rootAverage_nonneg (T.onCells s) k v

public theorem componentCount_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective G.connectedComponentMk (fun c => c.ind (fun v => ⟨v,rfl⟩))

public theorem patchDeficit_nonneg (T : PlaneTiling) (k : ℕ) (s : Finset T.Cell) : 0 ≤ patchDeficit T k s := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  suffices h : (0 : ℚ) ≤ 𝔼 c : ↥s → Fin k,
    ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent) by exact_mod_cast h
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro c _
  apply sub_nonneg.mpr
  exact_mod_cast (componentCount_le_card (monoGraph (T.onCells s) c))

public theorem patchDeficit_le_card (T : PlaneTiling) (k : ℕ) [NeZero k] (s : Finset T.Cell) :
    patchDeficit T k s ≤ s.card := by
  let := Classical.decEq ↥s
  unfold patchDeficit expectedComponentDeficit
  have h : (𝔼 c : ↥s → Fin k, ((Fintype.card ↥s : ℚ) - Nat.card (monoGraph (T.onCells s) c).ConnectedComponent)) ≤
      𝔼 _c : ↥s → Fin k, (Fintype.card ↥s : ℚ) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sub_le_self _ (by positivity)) (by positivity)
  rw [expect_const univ_nonempty] at h
  rw [← Fintype.card_coe s]
  exact_mod_cast h

public theorem density_eq_one_sub_deficit {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) [NeZero k] :
    (𝔼 c : V → Fin k, densityAtColor G c) = 1 - (expectedComponentDeficit G k : ℝ)/Fintype.card V := by
  let D (c : V → Fin k) := Nat.card (monochromatic G c).ConnectedComponent
  have hD : (expectedComponentDeficit G k : ℝ) = Fintype.card V - 𝔼 c : V → Fin k, (D c : ℝ) := by
    rw [expectedComponentDeficit, expect_sub_distrib, expect_const univ_nonempty]
    simp only [Fintype.expect_eq_sum_div_card]
    push_cast
    rfl
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold densityAtColor
  rw [← expect_div, hD]
  change (𝔼 c, (D c : ℝ))/Fintype.card V = _
  field_simp
  ring

public theorem positive_card_density_limit {T : PlaneTiling} (U : UniformTileBounds T) {N : ℝ}
    (hN : Tendsto (windowDensity (T := T) (fun s => s.card)) atTop (𝓝 N)) : 0 < N := by
  have hR : 0 < (2*U.outerRadius)^2 := by have := U.outer_pos; positivity
  apply lt_of_lt_of_le (show 0 < ((2*U.outerRadius)^2)⁻¹ from inv_pos.mpr hR)
  apply ge_of_tendsto hN
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  apply (le_div_iff₀ (squareArea_pos hr)).2
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hR).2 (U.card_window_lower r)

/-- For linearly repetitive tilings with uniformly bounded tile geometry,
both sampling laws have a spatial limit at every positive color count. -/
public theorem spatialAnswer_of_linearlyRepetitive (T : PlaneTiling) (U : UniformTileBounds T)
    (hrep : LinearlyRepetitive T) (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨N,hN⟩ := bounded_windowDensity_tendsto U hrep (card_superadditive T)
    (fun _ => by positivity) (fun _ => le_rfl)
  have hNp : 0 < N := positive_card_density_limit U hN
  cases s with
  | cell =>
    obtain ⟨L,hL⟩ := windowDensity_tendsto U hrep (patchMass_superadditive T k) (patchMass_nonneg T k)
    have hE := (ENNReal.continuous_ofReal.tendsto N).comp hN
    have h := ENNReal.Tendsto.div hL (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hNp)) hE (Or.inl ENNReal.ofReal_ne_top)
    apply hasMean_spatialAnswer_of_hasMean _ _ _ (m := L/ENNReal.ofReal N)
    change Tendsto _ _ _
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hA := squareArea_pos hr
    have hcard : (0 : ℝ) < (T.window r).card := by exact_mod_cast (window_nonempty T r).card_pos
    have hden : 0 < windowDensity (T := T) (fun s => s.card) r := div_pos hcard hA
    rw [Function.comp_apply, ← ENNReal.ofReal_div_of_pos hden, meanOverColors_cell_eq_mass_div_card]
    congr 1
    change (patchMass T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
      ((expectedClusterMass (T.patch r) k / (Fintype.card ↥(T.window r) : ℚ) : ℚ) : ℝ)
    push_cast
    rw [Fintype.card_coe]
    unfold patchMass
    field_simp
    rfl
  | cluster =>
    obtain ⟨D,hD⟩ := bounded_windowDensity_tendsto U hrep (patchDeficit_superadditive T k)
      (patchDeficit_nonneg T k) (patchDeficit_le_card T k)
    let := fun r : ℕ => Classical.decEq ↥(T.window r)
    have nonempty (r : ℕ) : Nonempty ↥(T.window r) := ⟨⟨_,(window_nonempty T r).choose_spec⟩⟩
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (hD.div hN hNp.ne')
    have hd' : Tendsto (fun r => 𝔼 c : ↥(T.window r) → Fin k, densityAtColor (T.patch r) c)
        atTop (𝓝 (1-D/N)) := by
      apply hd.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hA := squareArea_pos hr
      rw [density_eq_one_sub_deficit]
      congr 1
      change (patchDeficit T k (T.window r) / squareArea r) / ((T.window r).card / squareArea r) =
        (expectedComponentDeficit (T.patch r) k : ℝ) / Fintype.card ↥(T.window r)
      rw [Fintype.card_coe]
      unfold patchDeficit
      field_simp
      rfl
    obtain ⟨d,hd⟩ := U.exists_degree_bound
    have hbound (r : ℕ) : CoordinateBound
        (fun c : ↥(T.window r) → Fin k => (Nat.card (monochromatic (T.patch r) c).ConnectedComponent : ℝ)) d :=
      monochromatic_count_coordinateBound (T.patch r) (fun v => univ.filter ((T.patch r).Adj v))
        (fun _ _ h => mem_filter.2 ⟨mem_univ _,h⟩) (hd r)
    have hsize : Tendsto (fun r => (Fintype.card ↥(T.window r) : ℝ)) atTop atTop := by
      simpa only [Fintype.card_coe] using U.card_window_tendsto
    obtain ⟨m,hm⟩ := graph_component_mean_converges T.patch (Nat.cast_nonneg _) hbound hsize hd'
    exact hasMean_spatialAnswer_of_hasMean _ _ _ (m := m) (by
      simpa only [HasMean, meanOverColors_cluster_eq_expectedComponentSize] using hm)

#print axioms spatialAnswer_of_linearlyRepetitive

end MO407222

end MO407222_WindowLimits

/-! ## MO407222_Classify -/

section MO407222_Classify

/-! From a period lattice with bounded covering radius to linear repetitivity. -/

open Set Filter OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222

/-- A vector that translates the tiling onto itself. -/
@[expose] public def IsPeriod (T : PlaneTiling) (v : Plane) : Prop :=
  ∀ i : T.Cell, ∃ j : T.Cell, (T.tile j).region = (fun p => v + p) '' (T.tile i).region

/-- A lattice of periods with bounded covering radius makes a tiling linearly
repetitive: any patch inside a rectangle of scale `s` is reproduced inside every
rectangle whose sides exceed `(2R+4) s`. -/
public theorem linearlyRepetitive_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R) :
    LinearlyRepetitive T := by
  obtain ⟨R, hR⟩ := hcov
  obtain ⟨v0, _, hv0⟩ := hR 0
  have hRnonneg : 0 ≤ R := le_trans dist_nonneg hv0
  refine ⟨2*R + 4, by linarith, ?_⟩
  intro A B s hs hA hw hh
  set ca : Plane := ((A.left + A.right)/2, (A.bottom + A.top)/2) with hca
  set cb : Plane := ((B.left + B.right)/2, (B.bottom + B.top)/2) with hcb
  obtain ⟨u, huL, hudist⟩ := hR (cb - ca)
  have hdu : dist (cb - ca) u = max |(cb - ca).1 - u.1| |(cb - ca).2 - u.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hdu] at hudist
  have hu1 : |u.1 - (cb.1 - ca.1)| ≤ R := by
    have h : |(cb - ca).1 - u.1| ≤ R := le_trans (le_max_left _ _) hudist
    simpa [abs_sub_comm] using h
  have hu2 : |u.2 - (cb.2 - ca.2)| ≤ R := by
    have h : |(cb - ca).2 - u.2| ≤ R := le_trans (le_max_right _ _) hudist
    simpa [abs_sub_comm] using h
  have hu1' : -(R) ≤ u.1 - (cb.1 - ca.1) := (abs_le.1 hu1).1
  have hu1'' : u.1 - (cb.1 - ca.1) ≤ R := (abs_le.1 hu1).2
  have hu2' : -(R) ≤ u.2 - (cb.2 - ca.2) := (abs_le.1 hu2).1
  have hu2'' : u.2 - (cb.2 - ca.2) ≤ R := (abs_le.1 hu2).2
  have hAw : A.right - A.left ≤ 2*s := by
    have := hA.2.1
    simpa [Rectangle.width] using this
  have hAh : A.top - A.bottom ≤ 2*s := by
    have := hA.2.2.2
    simpa [Rectangle.height] using this
  have hBw : (2*R + 4)*s ≤ B.right - B.left := by
    simpa [Rectangle.width] using hw
  have hBh : (2*R + 4)*s ≤ B.top - B.bottom := by
    simpa [Rectangle.height] using hh
  refine ⟨u, ?_, fun i _ => hper u huL i⟩
  have hca1 : ca.1 = (A.left + A.right)/2 := by simp [hca]
  have hca2 : ca.2 = (A.bottom + A.top)/2 := by simp [hca]
  have hcb1 : cb.1 = (B.left + B.right)/2 := by simp [hcb]
  have hcb2 : cb.2 = (B.bottom + B.top)/2 := by simp [hcb]
  have aw : A.width = A.right - A.left := rfl
  have ah : A.height = A.top - A.bottom := rfl
  have bw : B.width = B.right - B.left := rfl
  have bh : B.height = B.top - B.bottom := rfl
  simp only [Rectangle.Fits, Rectangle.translate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hu1', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu1'', hAw, hBw, hs, hRnonneg, hca1, hcb1, aw, bw]
  · nlinarith [hu2', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]
  · nlinarith [hu2'', hAh, hBh, hs, hRnonneg, hca2, hcb2, ah, bh]

/-- The interface actually consumed by `converges`: period lattice plus uniform
tile bounds give the spatial limit at every colour count and sampling law. -/
public theorem hasMean_spatialAnswer_of_lattice (T : PlaneTiling) (L : AddSubgroup Plane)
    (hper : ∀ v ∈ L, IsPeriod T v)
    (hcov : ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R)
    (U : UniformTileBounds T) (k : ℕ) (hk : 0 < k) (s : Sampling) :
    HasMean T s k (spatialAnswer T s k) :=
  spatialAnswer_of_linearlyRepetitive T U (linearlyRepetitive_of_lattice T L hper hcov) k hk s

#print axioms linearlyRepetitive_of_lattice
#print axioms hasMean_spatialAnswer_of_lattice

end MO407222

end MO407222_Classify

/-! ## MO407222_Jordan -/

section MO407222_Jordan

/-! Compactness of a tile region, from the closed-disk homeomorphism. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

public theorem region_isCompact (T : PlaneTiling) (i : T.Cell) : IsCompact (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hbase : IsCompact (windowBox 1 : Set Plane) := by
    simpa [windowBox] using isCompact_Icc
  have hcomp : IsCompact (Set.univ : Set ↥(windowBox 1)) := isCompact_iff_isCompact_univ.mp hbase
  have himg : IsCompact (Set.univ : Set ↥(T.tile i).region) := by
    have h := hcomp.image e.symm.continuous
    rwa [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective] at h
  rwa [isCompact_iff_isCompact_univ]

public theorem region_isClosed (T : PlaneTiling) (i : T.Cell) : IsClosed (T.tile i).region :=
  (region_isCompact T i).isClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset of a preconnected set that is clopen there is empty or everything. -/
public theorem eq_empty_or_subset_of_isClopen {s U : Set X} (hU : IsPreconnected U)
    (h : IsClopen ((↑) ⁻¹' s : Set U)) : s ∩ U = ∅ ∨ U ⊆ s := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp h.2
  obtain ⟨O', hO', hO'U⟩ := isOpen_induced_iff.mp h.1.isOpen_compl
  have hOs : O ∩ U = s ∩ U := by
    ext x
    constructor
    · rintro ⟨hxO, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := hxO
      rw [hOU] at hx
      exact ⟨hx, hxU⟩
    · rintro ⟨hxs, hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hxs
      exact ⟨hx, hxU⟩
  have hO's : O' ∩ U = U \ s := by
    ext x
    constructor
    · rintro ⟨hxO', hxU⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := hxO'
      rw [hO'U] at hx
      exact ⟨hxU, hx⟩
    · rintro ⟨hxU, hxs⟩
      have hx : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hxs
      exact ⟨hx, hxU⟩
  by_cases hne : (s ∩ U).Nonempty
  · right
    intro x hxU
    by_contra hxs
    have hne2 : (U \ s).Nonempty := ⟨x, hxU, hxs⟩
    have hsub : U ⊆ O ∪ O' := by
      intro y hy
      by_cases hys : y ∈ s
      · left
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O : Set U) := by rw [hOU]; exact hys
        exact this
      · right
        have : (⟨y, hy⟩ : U) ∈ ((↑) ⁻¹' O' : Set U) := by rw [hO'U]; exact hys
        exact this
    have h1 : (U ∩ O).Nonempty := by
      obtain ⟨y, hys, hyU⟩ := hne
      have hy : y ∈ O ∩ U := by rw [hOs]; exact ⟨hys, hyU⟩
      exact ⟨y, hyU, hy.1⟩
    have h2 : (U ∩ O').Nonempty := by
      obtain ⟨y, hyU, hys⟩ := hne2
      have hy : y ∈ O' ∩ U := by rw [hO's]; exact ⟨hyU, hys⟩
      exact ⟨y, hyU, hy.1⟩
    obtain ⟨y, hyU, hyO, hyO'⟩ := hU O O' hO hO' hsub h1 h2
    have hys : y ∈ s := by
      have : y ∈ O ∩ U := ⟨hyO, hyU⟩
      rw [hOs] at this
      exact this.1
    have hyns : y ∉ s := by
      have : y ∈ O' ∩ U := ⟨hyO', hyU⟩
      rw [hO's] at this
      exact this.2
    exact hyns hys
  · left
    ext x
    constructor
    · rintro ⟨hxs, hxU⟩
      exact hne ⟨x, hxs, hxU⟩
    · intro h
      exact absurd h (by simp)

public theorem frontier_disjoint_interior (P : Set X) : Disjoint (frontier P) (_root_.interior P) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hx2 : x ∉ _root_.interior P := by
    simpa only [frontier, Set.mem_sdiff] using hx.2
  exact hx2 hx'

/-- If a tile boundary equals the boundary of a convex set `P`, the tile region
either misses the interior of `P` or contains it. -/
public theorem region_interior_eq_empty_or_subset {T : PlaneTiling} (i : T.Cell) {P : Set Plane}
    (hP : Convex ℝ P) (hfront : frontier (T.tile i).region = frontier P) :
    (T.tile i).region ∩ _root_.interior P = ∅ ∨
      _root_.interior P ⊆ (T.tile i).region := by
  have hdisj : Disjoint (frontier (T.tile i).region) (_root_.interior P) := by
    rw [hfront]
    exact frontier_disjoint_interior P
  have hclopen : IsClopen ((↑) ⁻¹' (T.tile i).region : Set ↥(_root_.interior P)) := by
    constructor
    · exact (region_isClosed T i).preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior (T.tile i).region, isOpen_interior, ?_⟩
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        by_contra hxint
        have hxcl : (x : Plane) ∈ closure (T.tile i).region := subset_closure hxK
        have hxf : (x : Plane) ∈ frontier (T.tile i).region := ⟨hxcl, hxint⟩
        exact (Set.disjoint_left.1 hdisj) hxf x.2
  exact eq_empty_or_subset_of_isClopen (hP.interior.isPreconnected) hclopen

/-- A point of a closed set that is not on its frontier is an interior point. -/
public theorem mem_interior_of_mem_of_not_frontier {K : Set X} {x : X}
    (hxK : x ∈ K) (hxf : x ∉ frontier K) : x ∈ _root_.interior K := by
  by_contra h
  exact hxf ⟨subset_closure hxK, h⟩

/-- A tile region is connected: it is homeomorphic to a closed square. -/
public theorem region_connected (T : PlaneTiling) (i : T.Cell) : IsConnected (T.tile i).region := by
  obtain ⟨e⟩ := (T.tile i).closedDisk
  have hne : (windowBox 1 : Set Plane).Nonempty := by
    refine ⟨(0,0), ?_⟩
    simp [windowBox]
  have hbase : IsConnected (windowBox 1 : Set Plane) :=
    MO407222.HexTile.windowBox_convex.isConnected hne
  have hbase' : IsConnected (Set.univ : Set ↥(windowBox 1)) := by
    rw [← connectedSpace_iff_univ]
    rwa [isConnected_iff_connectedSpace] at hbase
  have himg : e.symm '' (Set.univ : Set ↥(windowBox 1)) = (Set.univ : Set ↥(T.tile i).region) := by
    rw [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective]
  have hconn : IsConnected (Set.univ : Set ↥(T.tile i).region) := by
    rw [← himg]
    exact hbase'.image e.symm e.symm.continuous.continuousOn
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_univ]
  exact hconn

/-- A regular closed set is contained in every closed set that contains its
interior. This reduces `K ⊆ P` to `interior K ⊆ P`. -/
public theorem subset_of_interior_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : IsClosed P) (h : _root_.interior K ⊆ P) : K ⊆ P := by
  rw [← hK]
  calc closure (_root_.interior K) ⊆ closure P := closure_mono h
    _ = P := hP.closure_eq

/-- Two closed sets with the same interior closure that contain each other's
interiors coincide. -/
public theorem eq_of_interior_subset_of_subset {K P : Set X} (hK : closure (_root_.interior K) = K)
    (hP : closure (_root_.interior P) = P) (h1 : _root_.interior K ⊆ P)
    (h2 : _root_.interior P ⊆ K) : K = P := by
  have hPcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  have hKcl : IsClosed K := by rw [← hK]; exact isClosed_closure
  exact le_antisymm (subset_of_interior_subset hK hPcl h1)
    (subset_of_interior_subset hP hKcl h2)

/-- A convex set containing a sphere contains the closed ball, by the midpoint
trick: the centre is the midpoint of two antipodal points, and every interior
point lies on a segment from the centre to the sphere. -/
public theorem closedBall_subset_of_sphere_subset {P : Set Plane} (hP : Convex ℝ P)
    {c : Plane} {r : ℝ} (hr : 0 < r) (h : Metric.sphere c r ⊆ P) :
    Metric.closedBall c r ⊆ P := by
  have hc : c ∈ P := by
    have ha : c + (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c + (r, 0)).1 - c.1 = r := by simp
      have e2 : (c + (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hb : c - (r, 0) ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : (c - (r, 0)).1 - c.1 = -r := by simp
      have e2 : (c - (r, 0)).2 - c.2 = 0 := by simp
      rw [e1, e2]
      simp only [abs_zero, abs_neg, abs_of_pos hr]
      exact max_eq_left (le_of_lt hr)
    have hmid := hP (h ha) (h hb) (by norm_num) (by norm_num)
      (by norm_num : (1:ℝ)/2 + 1/2 = 1)
    convert hmid using 1
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  intro y hy
  rw [Metric.mem_closedBall] at hy
  by_cases hyd : y = c
  · rwa [hyd]
  · have hd : dist y c = max |y.1 - c.1| |y.2 - c.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    set d : ℝ := max |y.1 - c.1| |y.2 - c.2| with hdd
    have hdpos : 0 < d := by
      rw [← hd]
      exact dist_pos.mpr hyd
    have hdler : d ≤ r := by rw [← hd]; exact hy
    set z : Plane := (c.1 + (r/d)*(y.1 - c.1), c.2 + (r/d)*(y.2 - c.2)) with hzz
    have hzdist : dist z c = r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : z.1 - c.1 = (r/d)*(y.1 - c.1) := by simp [hzz]
      have h2 : z.2 - c.2 = (r/d)*(y.2 - c.2) := by simp [hzz]
      rw [h1, h2, abs_mul, abs_mul, abs_of_pos (div_pos hr hdpos)]
      rw [← mul_max_of_nonneg _ _ (le_of_lt (div_pos hr hdpos))]
      rw [← hdd]
      field_simp
    have hzP : z ∈ P := h hzdist
    have hyz : y = (1 - d/r) • c + (d/r) • z := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        simp [hzz]
        field_simp [hr.ne', hdpos.ne']
        try ring
    rw [hyz]
    exact hP hc hzP (by
      have : d/r ≤ 1 := (div_le_one hr).mpr hdler
      linarith) (by positivity) (by field_simp; ring)

/-- A closed bounded set with nonempty interior has nonempty frontier. -/
public theorem frontier_nonempty_of_bounded {P : Set Plane} (hP : IsClosed P)
    (hbdd : ∃ R : ℝ, P ⊆ Metric.closedBall (0 : Plane) R)
    (hne : (_root_.interior P).Nonempty) : (frontier P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : P ⊆ _root_.interior P := by
    intro x hx
    by_contra hxint
    have hxf : x ∈ frontier P := ⟨subset_closure hx, hxint⟩
    rw [h] at hxf
    exact hxf
  have hPeq : P = _root_.interior P := Subset.antisymm hsub interior_subset
  have hopen : IsOpen P := by
    rw [hPeq]
    exact isOpen_interior
  have hneP : P.Nonempty := hne.mono interior_subset
  have hneC : Pᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hbdd
    have hR0 : 0 ≤ R := by
      obtain ⟨x0, hx0⟩ := hneP
      exact le_trans dist_nonneg (hR hx0)
    refine ⟨(R + 1, 0), ?_⟩
    simp only [mem_compl_iff]
    intro hmem
    have hdist := hR hmem
    have hdist' : max |R + 1| 0 ≤ R := by simpa using hdist
    have h2 : |R + 1| ≤ R := le_trans (le_max_left _ _) hdist'
    have h3 : |R + 1| = R + 1 := abs_of_pos (by linarith)
    rw [h3] at h2
    linarith
  have hCopen : IsOpen Pᶜ := by
    rw [isOpen_compl_iff]
    exact hP
  have hcover : (Set.univ : Set Plane) ⊆ P ∪ Pᶜ := by
    intro x _
    simp
  have hcontra := isPreconnected_univ P Pᶜ hopen hCopen hcover
    ⟨hneP.choose, trivial, hneP.choose_spec⟩
    ⟨hneC.choose, trivial, hneC.choose_spec⟩
  obtain ⟨x, -, hxP, hxC⟩ := hcontra
  exact hxC hxP

/-- The ray from a point of `P` through a point outside `P` stays outside `P`
beyond the second point. This is the geometric heart of the connectedness of
the exterior of a convex set. -/
public theorem ray_not_mem_of_convex {P : Set Plane} (hP : Convex ℝ P) {c u : Plane}
    (hc : c ∈ P) (hu : u ∉ P) {t : ℝ} (ht : 1 ≤ t) : c + t • (u - c) ∉ P := by
  intro hmem
  apply hu
  have htpos : 0 < t := by linarith
  have hone : (1 : ℝ) - 1/t = (t - 1)/t := by field_simp
  have hcoe : u = (1 - 1/t) • c + (1/t) • (c + t • (u - c)) := by
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · field_simp
      try ring
    · field_simp
      try ring
  rw [hcoe]
  refine hP hc hmem ?_ ?_ ?_
  · rw [hone]; apply div_nonneg (by linarith) (by linarith)
  · positivity
  · rw [hone]; field_simp; ring

/-! ## The exterior of a convex bounded set is path connected -/

/-- A point farther than `r` from `c` lies outside any set contained in the
closed ball of radius `r` around `c`. -/
public theorem not_mem_of_dist_gt {P : Set Plane} {c : Plane} {r : ℝ}
    (hsub : P ⊆ Metric.closedBall c r) {y : Plane} (hy : r < dist y c) : y ∉ P := by
  intro hyP
  have hle : dist y c ≤ r := by
    simpa using hsub hyP
  linarith

/-- Distance from `c` of the point `a` steps along the ray from `c` through `x`. -/
public theorem dist_center_add_smul (c x : Plane) (a : ℝ) :
    dist (c + a • (x - c)) c = |a| * dist x c := by
  rw [dist_eq_norm]
  have h1 : c + a • (x - c) - c = a • (x - c) := by abel
  rw [h1, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

/-- The radial projection of a point onto the sphere of radius `R` around `c`. -/
public theorem proj_mem_sphere (c x : Plane) {R : ℝ} (hR0 : 0 < R) (hd : 0 < dist x c) :
    c + (R / dist x c) • (x - c) ∈ Metric.sphere c R := by
  rw [Metric.mem_sphere, dist_center_add_smul]
  rw [abs_of_nonneg (div_nonneg hR0.le hd.le)]
  exact div_mul_cancel₀ R hd.ne'

/-- A point outside `P` is joined inside the complement to its radial projection
onto a large sphere around an interior point of `P`. -/
public theorem radial_joined {P : Set Plane} (hP : Convex ℝ P) {c : Plane} (hc : c ∈ P)
    {r R : ℝ} (hsub : P ⊆ Metric.closedBall c r) (hrR : r < R) {x : Plane}
    (hx : x ∉ P) : JoinedIn Pᶜ x (c + (R / dist x c) • (x - c)) := by
  have hxne : x ≠ c := by rintro rfl; exact hx hc
  have hdpos : 0 < dist x c := dist_pos.mpr hxne
  have hdne : dist x c ≠ 0 := hdpos.ne'
  have hr0 : 0 ≤ r := by
    have h := hsub hc
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  let f : ℝ → Plane := fun t => c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
  have hcont : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    change Continuous fun t : ℝ =>
      c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)
    fun_prop
  have hf0 : f 0 = x := by
    show c + (((1 - (0:ℝ)) * dist x c + 0 * R) / dist x c) • (x - c) = x
    have h1 : (1 - (0:ℝ)) * dist x c + 0 * R = dist x c := by ring
    rw [h1, div_self hdne, one_smul, add_sub_cancel]
  have hf1 : f 1 = c + (R / dist x c) • (x - c) := by
    show c + (((1 - (1:ℝ)) * dist x c + 1 * R) / dist x c) • (x - c)
      = c + (R / dist x c) • (x - c)
    have h1 : (1 - (1:ℝ)) * dist x c + 1 * R = R := by ring
    rw [h1]
  have hmem : f '' Set.Icc (0:ℝ) 1 ⊆ Pᶜ := by
    rintro y ⟨t, ht, rfl⟩
    rw [mem_compl_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnum : 0 ≤ (1 - t) * dist x c + t * R := by
      have h1t : 0 ≤ 1 - t := by linarith
      nlinarith [hdpos.le, hR0.le]
    rcases le_total (dist x c) R with hdR | hRd
    · have hlam : 1 ≤ ((1 - t) * dist x c + t * R) / dist x c := by
        rw [le_div_iff₀ hdpos]
        nlinarith
      show f t ∉ P
      exact ray_not_mem_of_convex hP hc hx hlam
    · have hge : R ≤ dist (f t) c := by
        show R ≤ dist (c + (((1 - t) * dist x c + t * R) / dist x c) • (x - c)) c
        rw [dist_center_add_smul]
        rw [abs_of_nonneg (div_nonneg hnum hdpos.le)]
        rw [div_mul_cancel₀ _ hdne]
        nlinarith
      show f t ∉ P
      exact not_mem_of_dist_gt hsub (lt_of_lt_of_le hrR hge)
  exact JoinedIn.ofLine hcont hf0 hf1 hmem

/-- The complement of a convex bounded set with nonempty interior is path connected. -/
public theorem isPathConnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPathConnected Pᶜ := by
  obtain ⟨c, hcint⟩ := hne
  have hcP : c ∈ P := interior_subset hcint
  obtain ⟨r, hsub⟩ := hbdd.subset_closedBall c
  have hr0 : 0 ≤ r := by
    have h := hsub hcP
    rw [Metric.mem_closedBall] at h
    simpa using h
  have hrR : r < r + 1 := by linarith
  have hR0 : 0 < r + 1 := by linarith
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  have hsphere : IsPathConnected (Metric.sphere c (r + 1)) :=
    isPathConnected_sphere hrank c hR0.le
  have hsphere_sub : Metric.sphere c (r + 1) ⊆ Pᶜ := by
    intro y hy
    rw [mem_compl_iff, Metric.mem_sphere] at *
    exact not_mem_of_dist_gt hsub (by linarith)
  have hp0sphere : c + (r + 1, 0) ∈ Metric.sphere c (r + 1) := by
    rw [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : (c + (r + 1, 0)).1 - c.1 = r + 1 := by simp
    have e2 : (c + (r + 1, 0)).2 - c.2 = 0 := by simp
    rw [e1, e2, abs_zero, abs_of_pos hR0]
    exact max_eq_left hR0.le
  refine ⟨c + (r + 1, 0), hsphere_sub hp0sphere, ?_⟩
  intro y hy
  have hdpos : 0 < dist y c := dist_pos.mpr (by rintro rfl; exact hy hcP)
  have h1 : JoinedIn Pᶜ (c + (r + 1, 0)) (c + ((r + 1) / dist y c) • (y - c)) :=
    (hsphere.joinedIn (c + (r + 1, 0)) hp0sphere (c + ((r + 1) / dist y c) • (y - c))
      (proj_mem_sphere c y hR0 hdpos)).mono hsphere_sub
  have h2 : JoinedIn Pᶜ y (c + ((r + 1) / dist y c) • (y - c)) :=
    radial_joined hP hcP hsub hrR hy
  exact h1.trans h2.symm

/-- The exterior of a convex bounded set is preconnected. -/
public theorem isPreconnected_compl_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected Pᶜ :=
  (isPathConnected_compl_of_convex hP hne hbdd).isConnected.isPreconnected

/-- The exterior of the closure of a convex bounded set with nonempty interior is
preconnected. This is the form consumed by the Jordan-type argument for a tile
region. -/
public theorem isPreconnected_compl_closure_of_convex {P : Set Plane} (hP : Convex ℝ P)
    (hne : (_root_.interior P).Nonempty) (hbdd : Bornology.IsBounded P) :
    IsPreconnected (closure P)ᶜ :=
  isPreconnected_compl_of_convex hP.closure (hne.mono (interior_mono subset_closure))
    hbdd.closure

/-! ## Identifying a tile region with the convex hull of its vertices -/

/-- A closed bounded regular closed set and a closed convex bounded set with
nonempty interior coincide when they have the same frontier. This is the final
assembly of the Jordan-type argument: both the interior of `P` and its exterior
are connected, so `K` cannot cross the common frontier in either direction. -/
public theorem eq_of_frontier_eq_of_convex {K P : Set Plane}
    (hKcl : IsClosed K) (hKreg : closure (_root_.interior K) = K)
    (hKbdd : Bornology.IsBounded K) (hKne : K.Nonempty)
    (hPcl : IsClosed P) (hPconv : Convex ℝ P) (hPne : (_root_.interior P).Nonempty)
    (hPbdd : Bornology.IsBounded P) (hPreg : closure (_root_.interior P) = P)
    (hfront : frontier K = frontier P) : K = P := by
  have hKint : (_root_.interior K).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hKempty : K = ∅ := by rw [← hKreg, h, closure_empty]
    exact hKne.ne_empty hKempty
  obtain ⟨rP, hPsub⟩ := hPbdd.subset_closedBall (0 : Plane)
  obtain ⟨rK, hKsub⟩ := hKbdd.subset_closedBall (0 : Plane)
  have hrP : 0 ≤ rP := by
    obtain ⟨x0, hx0⟩ := hPne
    have h := hPsub (interior_subset hx0)
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  obtain ⟨x0, hx0⟩ := hKne
  have hrK : 0 ≤ rK := by
    have h := hKsub hx0
    rw [Metric.mem_closedBall] at h
    linarith [dist_nonneg (x := x0) (y := (0 : Plane))]
  have hyP : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ P := by
    intro hmem
    have hd := hPsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_left rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_left rP rK]
  have hyK : ((max rP rK + 1 : ℝ), (0 : ℝ)) ∉ K := by
    intro hmem
    have hd := hKsub hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hd
    have h1 : |max rP rK + 1| = max rP rK + 1 := abs_of_pos (by linarith [le_max_right rP rK])
    rw [h1] at hd
    have h2 : max rP rK + 1 ≤ max (max rP rK + 1) 0 := le_max_left _ _
    linarith [le_max_right rP rK]
  have hclopen : IsClopen ((↑) ⁻¹' K : Set ↥(Pᶜ)) := by
    constructor
    · exact hKcl.preimage continuous_subtype_val
    · rw [isOpen_induced_iff]
      refine ⟨_root_.interior K, isOpen_interior, ?_⟩
      ext x
      simp only [mem_preimage]
      constructor
      · intro hx
        exact interior_subset hx
      · intro hxK
        have hxP : (x : Plane) ∉ P := fun h => x.property h
        have hxfP : (x : Plane) ∉ frontier P := by
          intro h
          exact hxP (by simpa [hPcl.closure_eq] using frontier_subset_closure h)
        have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
        exact mem_interior_of_mem_of_not_frontier hxK hxfK
  have hPc : IsPreconnected Pᶜ := isPreconnected_compl_of_convex hPconv hPne hPbdd
  have hKP : K ⊆ P := by
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := Pᶜ) hPc hclopen with hdisj | hsub
    · intro x hxK
      by_contra hxP
      have hxmem : x ∈ K ∩ Pᶜ := ⟨hxK, by simpa using hxP⟩
      rw [hdisj] at hxmem
      exact hxmem
    · exact absurd (hsub (by simpa using hyP)) hyK
  have hintPK : _root_.interior P ⊆ K := by
    have hclopen2 : IsClopen ((↑) ⁻¹' K : Set ↥(_root_.interior P)) := by
      constructor
      · exact hKcl.preimage continuous_subtype_val
      · rw [isOpen_induced_iff]
        refine ⟨_root_.interior K, isOpen_interior, ?_⟩
        ext x
        simp only [mem_preimage]
        constructor
        · intro hx
          exact interior_subset hx
        · intro hxK
          have hxfP : (x : Plane) ∉ frontier P := by
            intro h
            exact (Set.disjoint_left.1 (frontier_disjoint_interior P)) h x.2
          have hxfK : (x : Plane) ∉ frontier K := by rw [hfront]; exact hxfP
          exact mem_interior_of_mem_of_not_frontier hxK hxfK
    have hintKsub : _root_.interior K ⊆ _root_.interior P :=
      interior_maximal (Subset.trans interior_subset hKP) isOpen_interior
    have hne : (K ∩ _root_.interior P).Nonempty :=
      hKint.mono fun x hx => ⟨interior_subset hx, hintKsub hx⟩
    rcases eq_empty_or_subset_of_isClopen (s := K) (U := _root_.interior P)
      hPconv.interior.isPreconnected hclopen2 with hdisj | hsub
    · have h0 : K ∩ _root_.interior P = ∅ := hdisj
      exact absurd hne (by rw [h0]; exact not_nonempty_empty)
    · exact hsub
  have hPK : P ⊆ K := by
    rw [← hPreg]
    calc closure (_root_.interior P) ⊆ closure K := closure_mono hintPK
      _ = K := hKcl.closure_eq
  exact Subset.antisymm hKP hPK

/-- For a tile region it remains only to identify the frontier of the convex hull
of the vertices with the polygon boundary. -/
public theorem region_eq_convexHull_of_frontier_eq (T : PlaneTiling) (i : T.Cell)
    (hfront : frontier (convexHull ℝ (Set.range (T.tile i).polygon)) =
      (T.tile i).polygon.boundary ℝ) :
    (T.tile i).region = convexHull ℝ (Set.range (T.tile i).polygon) := by
  let i0 : Fin (T.tile i).sideCount :=
    ⟨0, by have h := (T.tile i).atLeastThree; omega⟩
  set P : Set Plane := convexHull ℝ (Set.range (T.tile i).polygon) with hP
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have hPcl : IsClosed P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isClosed
  have hPbdd : Bornology.IsBounded P := by
    rw [hP]
    exact ((Set.finite_range (T.tile i).polygon).isCompact_convexHull ℝ).isBounded
  have hfinrank : Module.finrank ℝ Plane = 2 := by
    simp [Module.finrank_prod]
  let p1 : Plane := (T.tile i).polygon i0
  let p2 : Plane := (T.tile i).polygon (finRotate (T.tile i).sideCount i0)
  let p3 : Plane := (T.tile i).polygon
    (finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0))
  have hindep : AffineIndependent ℝ ![p1, p2, p3] := by
    rw [affineIndependent_iff_not_collinear_set]
    simpa [p1, p2, p3] using (T.tile i).genuineCorners i0
  let S : Affine.Simplex ℝ Plane 2 := ⟨![p1, p2, p3], hindep⟩
  have hspan3 : affineSpan ℝ (Set.range ![p1, p2, p3]) = ⊤ := by
    have h := S.span_eq_top hfinrank
    have hS : Set.range S.points = Set.range ![p1, p2, p3] := rfl
    rwa [hS] at h
  have hsub : Set.range ![p1, p2, p3] ⊆ Set.range (T.tile i).polygon := by
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact ⟨i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount i0, rfl⟩
    · exact ⟨finRotate (T.tile i).sideCount (finRotate (T.tile i).sideCount i0), rfl⟩
  have hPne : (_root_.interior P).Nonempty := by
    rw [hP]
    refine (interior_convexHull_nonempty_iff_affineSpan_eq_top
      (s := Set.range (T.tile i).polygon)).mpr ?_
    have hle : (⊤ : AffineSubspace ℝ Plane) ≤ affineSpan ℝ (Set.range (T.tile i).polygon) := by
      rw [← hspan3]
      exact affineSpan_mono ℝ hsub
    exact top_le_iff.mp hle
  have hPreg : closure (_root_.interior P) = P := by
    rw [hPconv.closure_interior_eq_closure_of_nonempty_interior hPne, hPcl.closure_eq]
  have hfront' : frontier (T.tile i).region = frontier P := by
    rw [(T.tile i).boundaryEq, ← hfront]
  exact eq_of_frontier_eq_of_convex (region_isClosed T i) (T.tile i).regularRegion
    (region_isCompact T i).isBounded (region_connected T i).nonempty
    hPcl hPconv hPne hPbdd hPreg hfront'

end MO407222

end MO407222_Jordan

/-! ## MO407222_TileTopology -/

section MO407222_TileTopology

/-! Punctured neighborhoods in the closed disk carried by a tile. -/

open Set OMA.S_mo_407222
open scoped Topology Affine

namespace MO407222

public theorem dense_compl_line {a b : Plane} (hab : a ≠ b) :
    Dense ((line[ℝ, a, b] : Set Plane)ᶜ) := by
  let L := line[ℝ, a, b]
  have hd : Module.finrank ℝ L.direction = 1 := by
    change Module.finrank ℝ (affineSpan ℝ ({a, b} : Set Plane)).direction = 1
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hi : _root_.interior (L : Set Plane) = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    intro h
    have htop : L = ⊤ := by
      have hle : affineSpan ℝ (_root_.interior (L : Set Plane)) ≤ L :=
        affineSpan_le.mpr interior_subset
      rw [isOpen_interior.affineSpan_eq_top h, top_le_iff] at hle
      exact hle
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_prod] at hd
    norm_num at hd
  intro x
  change x ∈ closure (L : Set Plane)ᶜ
  rw [closure_compl, hi, compl_empty]
  exact mem_univ _

public theorem segment_avoids_puncture {p x z : Plane} (hx : x ≠ p)
    (hz : z ∉ line[ℝ, p, x]) : p ∉ segment ℝ x z := by
  intro hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have hline : line[ℝ, AffineMap.lineMap x z t, x] = line[ℝ, x, z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (left_mem_affineSpan_pair ℝ _ _) hx.symm
  rw [hline] at hz
  exact hz (right_mem_affineSpan_pair ℝ _ _)

/-- Removing a point from a planar convex set with nonempty interior leaves
it path connected, including when the removed point is on the boundary. -/
public theorem isPathConnected_punctured_convex {K : Set Plane} (hK : Convex ℝ K)
    (hint : (_root_.interior K).Nonempty) (p : Plane) :
    IsPathConnected (K \ {p}) := by
  obtain ⟨x, hxne, hxint⟩ := (dense_compl_singleton p).exists_mem_open isOpen_interior hint
  refine ⟨x, ⟨interior_subset hxint, hxne⟩, ?_⟩
  intro y hy
  have hx : x ≠ p := hxne
  have hy' : y ≠ p := hy.2
  have hopen : IsOpen ((line[ℝ, p, y] : Set Plane)ᶜ) :=
    (line[ℝ, p, y]).closed_of_finiteDimensional.isOpen_compl
  have hdense : Dense ((line[ℝ, p, x] : Set Plane)ᶜ ∩ (line[ℝ, p, y] : Set Plane)ᶜ) :=
    (dense_compl_line hx.symm).inter_of_isOpen_right (dense_compl_line hy'.symm) hopen
  obtain ⟨z, ⟨hzx, hzy⟩, hz⟩ := hdense.exists_mem_open isOpen_interior hint
  have hseg (a : Plane) (ha : a ∈ K) (hne : a ≠ p) (h : z ∉ line[ℝ, p, a]) :
      JoinedIn (K \ {p}) a z := by
    apply JoinedIn.of_segment_subset
    intro w hw
    refine ⟨hK.segment_subset ha (interior_subset hz) hw, ?_⟩
    rintro (rfl : w = p)
    exact segment_avoids_puncture hne h hw
  exact (hseg x (interior_subset hxint) hx hzx).trans (hseg y hy.1 hy' hzy).symm

/-- The relative neighborhoods of any point of a closed disk have a basis whose
members remain path connected after removing that point. -/
public theorem exists_disk_nhds_pathConnected_puncture {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K)
    {V : Set K} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) := by
  obtain ⟨e⟩ := disk
  have hW : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨W, hW', hsub⟩ := (mem_nhds_subtype _ _ _).mp hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW'
  let B := Metric.ball (↑(e p) : Plane) r
  let D : Set Plane := windowBox 1
  let U₀ : Set D := Subtype.val ⁻¹' B
  have hU₀ : U₀ ∈ 𝓝 (e p) :=
    (mem_nhds_subtype _ _ _).mpr ⟨B, Metric.ball_mem_nhds _ hr, Subset.rfl⟩
  have hUV : U₀ ⊆ e.symm ⁻¹' V := (preimage_mono hrW).trans hsub
  have hreg : closure (_root_.interior D) = D := by
    rw [HexTile.windowBox_convex.closure_interior_eq_closure_of_nonempty_interior
      HexTile.windowBox_interior_nonempty]
    exact isClosed_Icc.closure_eq
  have hpD : (↑(e p) : Plane) ∈ closure (_root_.interior D) := by
    rw [hreg]
    exact (e p).property
  have hI : (_root_.interior (B ∩ D)).Nonempty := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact (mem_closure_iff_nhds.mp hpD) B (Metric.ball_mem_nhds _ hr)
  have hB := isPathConnected_punctured_convex
    ((convex_ball _ _).inter HexTile.windowBox_convex) hI (↑(e p) : Plane)
  have hconn : IsPathConnected (U₀ \ {e p}) := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    have himage : (Subtype.val : D → Plane) '' (U₀ \ {e p}) = (B ∩ D) \ {↑(e p)} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨hy.1, y.property⟩, fun he => hy.2 (Subtype.ext he)⟩
      · rintro ⟨⟨hxB, hxD⟩, hne⟩
        exact ⟨⟨x, hxD⟩, ⟨hxB, fun he => hne (congrArg Subtype.val he)⟩, rfl⟩
    rwa [himage]
  let U := e ⁻¹' U₀
  refine ⟨U, e.continuous.continuousAt.preimage_mem_nhds hU₀, ?_, ?_⟩
  · intro x hx
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hUV hx
  · have hpuncture : U \ {p} = e ⁻¹' (U₀ \ {e p}) := by
      rw [preimage_sdiff, show e ⁻¹' ({e p} : Set D) = {p} by ext x; simp]
    exact hpuncture.symm ▸ e.isPathConnected_preimage.mpr hconn

/-- Two disjoint open sets accumulating at a point of a closed disk cannot
cover a whole punctured neighborhood in that disk. -/
public theorem disk_punctured_nhds_cannot_split {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (p : K) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (K ∩ A))
    (hpB : (p : Plane) ∈ closure (K ∩ B))
    (hcover : (K ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False := by
  obtain ⟨U, hU, hUV, hconn⟩ := exists_disk_nhds_pathConnected_puncture disk p
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ _ _).mp hU
  have hnotA : (p : Plane) ∉ A := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpB A (hA.mem_nhds hp)
    exact disjoint_left.mp hAB hx.1 hx.2.2
  have hnotB : (p : Plane) ∉ B := by
    intro hp
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hpA B (hB.mem_nhds hp)
    exact disjoint_left.mp hAB hx.2.2 hx.1
  have hmeet (C : Set Plane) (hpC : (p : Plane) ∈ closure (K ∩ C))
      (hnotC : (p : Plane) ∉ C) :
      ((U \ {p}) ∩ (Subtype.val ⁻¹' C : Set K)).Nonempty := by
    obtain ⟨x, hxW, hxR, hxC⟩ := mem_closure_iff_nhds.mp hpC W hW
    refine ⟨⟨x, hxR⟩, ⟨hWU hxW, ?_⟩, hxC⟩
    intro he
    have hx := congrArg Subtype.val (mem_singleton_iff.mp he)
    exact hnotC (hx ▸ hxC)
  have hsub : U \ {p} ⊆ (Subtype.val ⁻¹' A : Set K) ∪ Subtype.val ⁻¹' B := by
    rintro x ⟨hx, hxp⟩
    exact hcover ⟨⟨x.property, hUV hx⟩, fun he => hxp (Subtype.ext he)⟩
  obtain ⟨x, _, hxA, hxB⟩ := hconn.isConnected.isPreconnected _ _
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    hsub (hmeet A hpA hnotA) (hmeet B hpB hnotB)
  exact disjoint_left.mp hAB hxA hxB

public theorem exists_tile_nhds_pathConnected_puncture (t : Tile) (p : t.region)
    {V : Set t.region} (hV : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPathConnected (U \ {p}) :=
  exists_disk_nhds_pathConnected_puncture t.closedDisk p hV

public theorem tile_punctured_nhds_cannot_split (t : Tile) (p : t.region) {V A B : Set Plane}
    (hV : V ∈ 𝓝 (p : Plane)) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hpA : (p : Plane) ∈ closure (t.region ∩ A))
    (hpB : (p : Plane) ∈ closure (t.region ∩ B))
    (hcover : (t.region ∩ V) \ {(p : Plane)} ⊆ A ∪ B) : False :=
  disk_punctured_nhds_cannot_split t.closedDisk p hV hA hB hAB hpA hpB hcover

/-- A connected chamber away from the frontier of a closed region is entirely
inside it or entirely outside it. -/
public theorem chamber_inside_or_outside {K C : Set Plane} (hK : IsClosed K)
    (hC : IsPreconnected C) (havoid : Disjoint C (frontier K)) :
    C ⊆ K ∨ Disjoint C K := by
  by_cases hin : (C ∩ K).Nonempty
  · left
    intro x hx
    by_contra hxK
    have hinterior (y : Plane) (hy : y ∈ C) (hyK : y ∈ K) : y ∈ _root_.interior K :=
      mem_interior_of_mem_of_not_frontier hyK (fun hyf => disjoint_left.mp havoid hy hyf)
    have hcover : C ⊆ _root_.interior K ∪ Kᶜ := by
      intro y hy
      by_cases hyK : y ∈ K
      · exact Or.inl (hinterior y hy hyK)
      · exact Or.inr hyK
    obtain ⟨y, hyC, hyK⟩ := hin
    obtain ⟨z, _, hzI, hzC⟩ := hC _ _ isOpen_interior hK.isOpen_compl hcover
      ⟨y, hyC, hinterior y hyC hyK⟩ ⟨x, hx, hxK⟩
    exact hzC (interior_subset hzI)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hin))

/-- If an open neighborhood of a frontier point meets only two chambers off
the frontier, exactly one chamber lies in the region. -/
public theorem adjacent_chambers_opposite {K A B V : Set Plane} (hK : IsClosed K)
    (hreg : closure (_root_.interior K) = K)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAf : Disjoint A (frontier K)) (hBf : Disjoint B (frontier K))
    (hV : IsOpen V) (hVf : (V ∩ frontier K).Nonempty)
    (hcover : V \ frontier K ⊆ A ∪ B) :
    (A ⊆ K ∧ Disjoint B K) ∨ (Disjoint A K ∧ B ⊆ K) := by
  obtain ⟨x, hxV, hxf⟩ := hVf
  rw [frontier_eq_closure_inter_closure] at hxf
  have hxI : x ∈ closure (_root_.interior K) := by
    rw [hreg, ← hK.closure_eq]
    exact hxf.1
  obtain ⟨a, haV, haK⟩ := mem_closure_iff_nhds.mp hxI V (hV.mem_nhds hxV)
  obtain ⟨b, hbV, hbK⟩ := mem_closure_iff_nhds.mp hxf.2 V (hV.mem_nhds hxV)
  have ha : a ∈ A ∪ B := hcover ⟨haV, fun haf =>
    disjoint_left.mp (frontier_disjoint_interior K) haf haK⟩
  have hfK : frontier K ⊆ K := by
    simpa only [hK.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
  have hb : b ∈ A ∪ B := hcover ⟨hbV, fun hbf => hbK (hfK hbf)⟩
  rcases chamber_inside_or_outside hK hA hAf with hAi | hAo
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact (hbK (hb.elim (fun h => hAi h) (fun h => hBi h))).elim
    · exact Or.inl ⟨hAi, hBo⟩
  · rcases chamber_inside_or_outside hK hB hBf with hBi | hBo
    · exact Or.inr ⟨hAo, hBi⟩
    · have hai := interior_subset haK
      exact (ha.elim (fun h => disjoint_left.mp hAo h hai)
        (fun h => disjoint_left.mp hBo h hai)).elim

#print axioms isPathConnected_punctured_convex
#print axioms exists_tile_nhds_pathConnected_puncture
#print axioms tile_punctured_nhds_cannot_split
#print axioms adjacent_chambers_opposite

end MO407222

end MO407222_TileTopology

/-! ## MO407222_Crossing -/

section MO407222_Crossing

/-! A transverse crossing of two full edge interiors is impossible on a disk frontier. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

@[expose] public def quadrant (r a b : ℝ) : Set Plane :=
  Metric.ball 0 r ∩ {p | 0 < a * p.1} ∩ {p | 0 < b * p.2}

public theorem mem_ball_zero {p : Plane} {r : ℝ} :
    p ∈ Metric.ball 0 r ↔ |p.1| < r ∧ |p.2| < r := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]

public theorem quadrant_convex (r a b : ℝ) : Convex ℝ (quadrant r a b) :=
  ((convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (a • LinearMap.fst ℝ ℝ ℝ))).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (b • LinearMap.snd ℝ ℝ ℝ))

public theorem nonempty_quadrant {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (quadrant r a b).Nonempty := by
  have ha' : a * a = 1 := by nlinarith [sq_abs a]
  have hb' : b * b = 1 := by nlinarith [sq_abs b]
  refine ⟨(a * (r / 2), b * (r / 2)), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |b * (r / 2)| < r
    simp only [abs_mul, ha, hb, one_mul, abs_of_pos (show 0 < r / 2 by positivity)]
    exact ⟨by linarith, by linarith⟩
  · change 0 < a * (a * (r / 2))
    rw [← mul_assoc, ha', one_mul]
    positivity
  · change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hb', one_mul]
    positivity

public theorem quadrant_avoids_axes {K : Set Plane} {r a b : ℝ}
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    Disjoint (quadrant r a b) (frontier K) := by
  rw [disjoint_left]
  rintro p ⟨⟨hp, hpx⟩, hpy⟩ hpf
  change 0 < a * p.1 at hpx
  change 0 < b * p.2 at hpy
  rcases (haxes p hp).mp hpf with hx | hy
  · simp [hx] at hpx
  · simp [hy] at hpy

public theorem horizontal_ray_chambers {K : Set Plane} {r a : ℝ} (hr : 0 < r)
    (ha : |a| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r a 1 ⊆ K ∧ Disjoint (quadrant r a (-1)) K) ∨
      (Disjoint (quadrant r a 1) K ∧ quadrant r a (-1) ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < a * p.1}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hav : a * a = 1 := by nlinarith [sq_abs a]
  have hpoint : ((a * (r / 2), 0) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |a * (r / 2)| < r ∧ |(0 : ℝ)| < r
    rw [abs_mul, ha, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨by linarith, hr⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(a * (r / 2), 0), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inr rfl)⟩
    change 0 < a * (a * (r / 2))
    rw [← mul_assoc, hav, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.2 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inr h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨hp, by change 0 < (-1 : ℝ) * p.2; linarith⟩
  · exact Or.inl ⟨hp, by change 0 < (1 : ℝ) * p.2; linarith⟩

public theorem vertical_ray_chambers {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (hb : |b| = 1) (hK : IsClosed K) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    (quadrant r 1 b ⊆ K ∧ Disjoint (quadrant r (-1) b) K) ∨
      (Disjoint (quadrant r 1 b) K ∧ quadrant r (-1) b ⊆ K) := by
  let V : Set Plane := Metric.ball 0 r ∩ {p | 0 < b * p.2}
  have hV : IsOpen V := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hbv : b * b = 1 := by nlinarith [sq_abs b]
  have hpoint : ((0, b * (r / 2)) : Plane) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero]
    change |(0 : ℝ)| < r ∧ |b * (r / 2)| < r
    rw [abs_mul, hb, one_mul, abs_zero, abs_of_pos (by positivity)]
    exact ⟨hr, by linarith⟩
  have hVf : (V ∩ frontier K).Nonempty := by
    refine ⟨(0, b * (r / 2)), ⟨hpoint, ?_⟩, (haxes _ hpoint).mpr (Or.inl rfl)⟩
    change 0 < b * (b * (r / 2))
    rw [← mul_assoc, hbv, one_mul]
    positivity
  apply adjacent_chambers_opposite hK hreg (quadrant_convex _ _ _).isPreconnected
    (quadrant_convex _ _ _).isPreconnected (quadrant_avoids_axes haxes)
    (quadrant_avoids_axes haxes) hV hVf
  rintro p ⟨hp, hpf⟩
  have hne : p.1 ≠ 0 := fun h => hpf ((haxes p hp.1).mpr (Or.inl h))
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨⟨hp.1, by change 0 < (-1 : ℝ) * p.1; linarith⟩, hp.2⟩
  · exact Or.inl ⟨⟨hp.1, by change 0 < (1 : ℝ) * p.1; linarith⟩, hp.2⟩

public theorem quadrant_accumulates {r a b : ℝ} (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    (0 : Plane) ∈ closure (quadrant r a b) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, ⟨⟨hp, hx⟩, hy⟩⟩ := nonempty_quadrant (lt_min hr hε) ha hb
  rw [Metric.mem_ball, lt_min_iff] at hp
  exact ⟨p, ⟨⟨hp.1, hx⟩, hy⟩, by simpa only [dist_comm] using hp.2⟩

public theorem split_of_opposite_quadrants {K : Set Plane} {r b : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hb : |b| = 1) (h0 : (0 : Plane) ∈ K)
    (hin : quadrant r 1 b ⊆ K) (hin' : quadrant r (-1) (-b) ⊆ K)
    (hout : Disjoint (quadrant r 1 (-b)) K) (hout' : Disjoint (quadrant r (-1) b) K) : False := by
  let A : Set Plane := {p | 0 < p.1 + b * p.2}
  let B : Set Plane := {p | p.1 + b * p.2 < 0}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_fst.add (continuous_const.mul continuous_snd))
  have hB : IsOpen B := isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro p hp hq
    exact lt_asymm (show 0 < p.1 + b * p.2 from hp) hq
  have hQA : quadrant r 1 b ⊆ K ∩ A := by
    rintro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (1 : ℝ) * p.1 at hx
    change 0 < b * p.2 at hy
    change 0 < p.1 + b * p.2
    linarith
  have hQB : quadrant r (-1) (-b) ⊆ K ∩ B := by
    rintro p hp
    refine ⟨hin' hp, ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    change 0 < (-1 : ℝ) * p.1 at hx
    change 0 < -b * p.2 at hy
    change p.1 + b * p.2 < 0
    rw [neg_mul] at hy
    linarith
  have hnegb : |-b| = 1 := by rwa [abs_neg]
  have haccA := closure_mono hQA (quadrant_accumulates hr (by norm_num) hb)
  have haccB := closure_mono hQB (quadrant_accumulates hr (by norm_num) hnegb)
  apply disk_punctured_nhds_cannot_split disk ⟨0, h0⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB haccA haccB
  rintro p ⟨⟨hpK, hpV⟩, hp₀⟩
  by_contra h
  have hline : p.1 + b * p.2 = 0 := by
    change ¬ (0 < p.1 + b * p.2 ∨ p.1 + b * p.2 < 0) at h
    exact le_antisymm (le_of_not_gt (fun h' => h (Or.inl h'))) (le_of_not_gt (fun h' => h (Or.inr h')))
  have hpx : p.1 ≠ 0 := by
    intro hx
    have hb₀ : b ≠ 0 := by intro h'; simp [h'] at hb
    have hpy : p.2 = 0 := (mul_eq_zero.mp (by linarith : b * p.2 = 0)).resolve_left hb₀
    exact hp₀ (Prod.ext hx hpy)
  rcases lt_or_gt_of_ne hpx with hx | hx
  · apply disjoint_left.mp hout' _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (-1 : ℝ) * p.1
      linarith
    · change 0 < b * p.2
      linarith
  · apply disjoint_left.mp hout _ hpK
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change 0 < (1 : ℝ) * p.1
      linarith
    · change 0 < -b * p.2
      rw [neg_mul]
      linarith

/-- Inside a neighborhood of a point of a regular closed disk, the frontier
cannot consist of both coordinate axes. -/
public theorem disk_frontier_not_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) :
    False := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  have h0 : (0 : Plane) ∈ K := by
    rw [← hK.closure_eq]
    exact frontier_subset_closure ((haxes 0 (Metric.mem_ball_self hr)).mpr (Or.inl rfl))
  have right := horizontal_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have left := horizontal_ray_chambers hr (by norm_num : |(-1 : ℝ)| = 1) hK hreg haxes
  have top := vertical_ray_chambers hr (by norm_num : |(1 : ℝ)| = 1) hK hreg haxes
  have incompatible {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
      ¬ (quadrant r a b ⊆ K ∧ Disjoint (quadrant r a b) K) := by
    rintro ⟨hsub, hdis⟩
    obtain ⟨p, hp⟩ := nonempty_quadrant hr ha hb
    exact disjoint_left.mp hdis hp (hsub hp)
  have hNE := incompatible (by norm_num : |(1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hNW := incompatible (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : |(1 : ℝ)| = 1)
  have hcases :
      (quadrant r 1 1 ⊆ K ∧ quadrant r (-1) (-1) ⊆ K ∧
        Disjoint (quadrant r 1 (-1)) K ∧ Disjoint (quadrant r (-1) 1) K) ∨
      (quadrant r 1 (-1) ⊆ K ∧ quadrant r (-1) 1 ⊆ K ∧
        Disjoint (quadrant r 1 1) K ∧ Disjoint (quadrant r (-1) (-1)) K) := by tauto
  rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact split_of_opposite_quadrants hr disk (by norm_num) h0 h₁ h₂ h₃ h₄
  · apply split_of_opposite_quadrants (b := -1) hr disk (by norm_num) h0 h₁ _ _ h₄
    · simpa only [neg_neg] using h₂
    · simpa only [neg_neg] using h₃

/-- The obstruction for coordinate axes is invariant under an affine chart. -/
public theorem disk_frontier_not_axes_in_chart {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (F : Plane ≃ᵃ[ℝ] Plane) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ p ∈ Metric.ball (0 : Plane) r, F p ∈ frontier K ↔ p.1 = 0 ∨ p.2 = 0) : False := by
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hd : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hgreg : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  apply disk_frontier_not_axes hd hgreg hr
  intro p hp
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  exact haxes p hp

/-- The oriented area of the parallelogram spanned by two Cartesian vectors. -/
@[expose] public def planeDet (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The coordinate isomorphism for two transverse Cartesian directions. -/
@[expose] public noncomputable def directionsEquiv (u v : Plane) (h : planeDet u v ≠ 0) :
    Plane ≃ₗ[ℝ] Plane where
  toFun z := z.1 • u + z.2 • v
  invFun w := (planeDet w v / planeDet u v, planeDet u w / planeDet u v)
  left_inv z := by
    apply Prod.ext
    · change planeDet (z.1 • u + z.2 • v) v / planeDet u v = z.1
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · change planeDet u (z.1 • u + z.2 • v) / planeDet u v = z.2
      apply (div_eq_iff h).2
      simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  right_inv z := by
    have hcoord (a b c : ℝ) (he : planeDet z v * a + planeDet u z * b = c * planeDet u v) :
        (planeDet z v / planeDet u v) * a + (planeDet u z / planeDet u v) * b = c := by
      calc
        _ = (planeDet z v * a + planeDet u z * b) / planeDet u v := by ring
        _ = c := (div_eq_iff h).2 he
    exact Prod.ext (hcoord u.1 v.1 z.1 (by unfold planeDet; ring))
      (hcoord u.2 v.2 z.2 (by unfold planeDet; ring))
  map_add' x y := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  map_smul' a x := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply] <;> ring

/-- A disk frontier cannot agree locally with exactly two transverse lines. -/
public theorem disk_frontier_not_transverse_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (p u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball p δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => p + t • u) ∪ range (fun t : ℝ => p + t • v)) : False := by
  let F := (directionsEquiv u v hdet).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane p)
  have hF (q : Plane) : F q = p + (q.1 • u + q.2 • v) := rfl
  have hF₀ : F 0 = p := by rw [hF]; simp
  have hN : F ⁻¹' Metric.ball p δ ∈ 𝓝 (0 : Plane) := by
    apply F.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
    rw [hF₀]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_axes_in_chart disk hreg F hr
  intro q hq
  have hloc : F q ∈ Metric.ball p δ := hrF hq
  rw [hfront _ hloc]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have he : F ((t, 0) : Plane) = F q := by rw [hF]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (congrArg Prod.snd (F.injective he)).symm
    · have he : F ((0, t) : Plane) = F q := by rw [hF]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (F.injective he)).symm
  · rintro (hx | hy)
    · exact Or.inr ⟨q.2, by rw [hF, hx, zero_smul, zero_add]⟩
    · exact Or.inl ⟨q.1, by rw [hF, hy, zero_smul, add_zero]⟩

/-- Near an interior point of a nondegenerate segment, the segment agrees with
its supporting line. -/
public theorem segment_agrees_with_line_near_interior {a b p : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) :
    ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
      q ∈ segment ℝ a b ↔ q ∈ range (fun s : ℝ => p + s • (b - a)) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hnorm : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hline (s : ℝ) : AffineMap.lineMap a b (t + s) =
      AffineMap.lineMap a b t + s • (b - a) := by
    simp only [AffineMap.lineMap_apply_module', add_smul]
    abel
  refine ⟨min t (1 - t) * ‖b - a‖, mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) hnorm, ?_⟩
  intro q hq
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨s, _, rfl⟩
    refine ⟨s - t, ?_⟩
    change AffineMap.lineMap a b t + (s - t) • (b - a) = AffineMap.lineMap a b s
    rw [← hline, show t + (s - t) = s by ring]
  · rintro ⟨s, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hq
    have hs := (abs_lt.mp ((mul_lt_mul_iff_left₀ hnorm).mp hq))
    refine ⟨t + s, ⟨?_, ?_⟩, hline s⟩
    · exact le_of_lt (by linarith [min_le_left t (1 - t), hs.1])
    · exact le_of_lt (by linarith [min_le_right t (1 - t), hs.2])

public theorem planar_segment_isClosed (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  have hc := (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional
  exact (isCompact_Icc.image hc).isClosed

/-- Two transverse edges passing through the interior of each segment are
impossible if they are the only stored edges containing the crossing point. -/
public theorem disk_frontier_not_isolated_crossing {K : Set Plane} {ι : Type*} [Finite ι]
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (a b : ι → Plane) (hfront : frontier K = ⋃ k, segment ℝ (a k) (b k))
    (i j : ι) (p : Plane)
    (hi : p ∈ openSegment ℝ (a i) (b i)) (hj : p ∈ openSegment ℝ (a j) (b j))
    (hdet : planeDet (b i - a i) (b j - a j) ≠ 0)
    (honly : ∀ k, p ∈ segment ℝ (a k) (b k) → k = i ∨ k = j) : False := by
  have hi' : a i ≠ b i := by
    intro h
    apply hdet
    simp [h, planeDet]
  have hj' : a j ≠ b j := by
    intro h
    apply hdet
    simp [h, planeDet]
  obtain ⟨r, hr, hlinei⟩ := segment_agrees_with_line_near_interior hi' hi
  obtain ⟨s, hs, hlinej⟩ := segment_agrees_with_line_near_interior hj' hj
  let E := ⋃ k : {k // k ≠ i ∧ k ≠ j}, segment ℝ (a k) (b k)
  have hclosed : IsClosed E := by
    apply isClosed_iUnion_of_finite
    intro k
    exact planar_segment_isClosed _ _
  have hpE : p ∉ E := by
    intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact (honly k hk).elim k.property.1 k.property.2
  have hN : (Metric.ball p r ∩ Metric.ball p s) ∩ Eᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr) (Metric.ball_mem_nhds _ hs))
      (hclosed.isOpen_compl.mem_nhds hpE)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_transverse_lines disk hreg p _ _ hdet hδ
  intro q hq
  obtain ⟨⟨hqr, hqs⟩, hqE⟩ := hδN hq
  rw [hfront, mem_union, ← hlinei q hqr, ← hlinej q hqs]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hk)
    exact (hqE (mem_iUnion.mpr ⟨⟨k, hki, hkj⟩, hk⟩)).elim
  · rintro (hi | hj)
    · exact mem_iUnion.mpr ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨j, hj⟩

#print axioms disk_frontier_not_axes
#print axioms disk_frontier_not_transverse_lines
#print axioms disk_frontier_not_isolated_crossing

end MO407222

end MO407222_Crossing

/-! ## MO407222_FiniteFrontiers -/

section MO407222_FiniteFrontiers

/-! Uniform inradii for regions with boundaries supported on finitely many lines. -/

open Set OMA.S_mo_407222

namespace MO407222

/-- The line supporting a Cartesian segment, expressed as the zero set of an
real affine functional. -/
@[expose] public def segmentLine (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (((b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ -
    (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ).toAffineMap).comp
      (AffineEquiv.constVAdd ℝ Plane (-a)).toAffineMap

public theorem segmentLine_apply (a b p : Plane) :
    segmentLine a b p = (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) := by
  change (b.1 - a.1) * ((-a).2 + p.2) - (b.2 - a.2) * ((-a).1 + p.1) = _
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

public theorem segmentLine_eq_zero_of_mem {a b p : Plane} (hp : p ∈ segment ℝ a b) :
    segmentLine a b p = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  have ha : segmentLine a b a = 0 := by rw [segmentLine_apply]; ring
  have hb : segmentLine a b b = 0 := by rw [segmentLine_apply]; ring
  rw [AffineMap.apply_lineMap, ha, hb, AffineMap.lineMap_apply_module, smul_zero, smul_zero, add_zero]

public theorem dense_off_segmentLine {a b : Plane} (hab : a ≠ b) :
    Dense {p : Plane | segmentLine a b p ≠ 0} := by
  have hsurj : Function.Surjective (segmentLine a b) := by
    intro y
    by_cases hx : b.1 = a.1
    · have hy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun h => hab (Prod.ext hx h).symm
      refine ⟨(a.1 - y / (b.2 - a.2), a.2), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 - a.2) -
          (b.2 - a.2) * (a.1 - y / (b.2 - a.2) - a.1) = _
      rw [show a.1 - y / (b.2 - a.2) - a.1 = -(y / (b.2 - a.2)) by ring,
        sub_self, mul_zero, zero_sub, mul_neg, neg_neg, mul_comm (b.2 - a.2), div_mul_cancel₀ _ hy]
    · have hx' := sub_ne_zero.mpr hx
      refine ⟨(a.1, a.2 + y / (b.1 - a.1)), ?_⟩
      rw [segmentLine_apply]
      change (b.1 - a.1) * (a.2 + y / (b.1 - a.1) - a.2) -
          (b.2 - a.2) * (a.1 - a.1) = _
      rw [add_sub_cancel_left, sub_self, mul_zero, sub_zero, mul_comm (b.1 - a.1),
        div_mul_cancel₀ _ hx']
  have hopen := (segmentLine a b).isOpenMap (segmentLine a b).continuous_of_finiteDimensional hsurj
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, hy, x, hx, rfl⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
    (hopen U hU) (hne.image _)
  exact ⟨x, hx, hy⟩

/-- Fixing finitely many lines gives a common positive inscribed radius for
every closed region with nonempty interior whose frontier lies on those lines. -/
public theorem uniform_innerRadius_of_finite_frontiers {ι : Type*} [Fintype ι]
    (f : ι → Plane →ᵃ[ℝ] ℝ)
    (hdense : ∀ i, Dense {p : Plane | f i p ≠ 0}) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Set Plane, IsClosed K → (_root_.interior K).Nonempty →
      frontier K ⊆ ⋃ i, {p : Plane | f i p = 0} →
      ∃ c : Plane, Metric.ball c r ⊆ _root_.interior K := by
  classical
  let C (σ : ι → Bool) : Set Plane :=
    ⋂ i, f i ⁻¹' (if σ i then Ioi 0 else Iio 0)
  have hCopen (σ : ι → Bool) : IsOpen (C σ) := by
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.preimage (f i).continuous_of_finiteDimensional
    split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio
  have hCconv (σ : ι → Bool) : Convex ℝ (C σ) := by
    apply convex_iInter
    intro i
    apply Convex.affine_preimage
    split_ifs <;> first | exact convex_Ioi _ | exact convex_Iio _
  have hCball (σ : ι → Bool) : ∃ c r, 0 < r ∧
      ((C σ).Nonempty → Metric.ball c r ⊆ C σ) := by
    by_cases h : (C σ).Nonempty
    · obtain ⟨c, hc⟩ := h
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((hCopen σ).mem_nhds hc)
      exact ⟨c, r, hr, fun _ => hsub⟩
    · exact ⟨0, 1, zero_lt_one, fun h' => (h h').elim⟩
  choose center radius hpos hball using hCball
  have hn : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  let r := Finset.univ.inf' hn radius
  have hr : 0 < r := by
    dsimp [r]
    rw [Finset.lt_inf'_iff]
    exact fun σ _ => hpos σ
  refine ⟨r, hr, ?_⟩
  intro K hK hInt hfront
  have hd : Dense (⋂ i, {p : Plane | f i p ≠ 0}) :=
    dense_iInter_of_isOpen (fun i =>
      (isClosed_eq (f i).continuous_of_finiteDimensional continuous_const).isOpen_compl) hdense
  obtain ⟨x, hnz, hx⟩ := hd.exists_mem_open isOpen_interior hInt
  let σ (i : ι) : Bool := decide (0 < f i x)
  have hxC : x ∈ C σ := by
    apply mem_iInter.mpr
    intro i
    have hne : f i x ≠ 0 := mem_iInter.mp hnz i
    change f i x ∈ (if σ i then Ioi 0 else Iio 0)
    rcases lt_or_gt_of_ne hne with hi | hi
    · simpa [σ, not_lt_of_ge hi.le] using hi
    · simp [σ, hi]
  have hdis : Disjoint (C σ) (frontier K) := by
    rw [disjoint_left]
    intro p hp hpf
    obtain ⟨i, hzero⟩ := mem_iUnion.mp (hfront hpf)
    have hm := mem_iInter.mp hp i
    change f i p = 0 at hzero
    change f i p ∈ (if σ i then Ioi 0 else Iio 0) at hm
    cases hi : σ i <;> simp [hi, hzero] at hm
  have hsub : C σ ⊆ K := by
    rcases chamber_inside_or_outside hK (hCconv σ).isPreconnected hdis with h | h
    · exact h
    · exact (disjoint_left.mp h hxC (interior_subset hx)).elim
  have hrσ : r ≤ radius σ := Finset.inf'_le radius (Finset.mem_univ σ)
  exact ⟨center σ, (Metric.ball_subset_ball hrσ).trans
    ((hball σ ⟨x, hxC⟩).trans (interior_maximal hsub (hCopen σ)))⟩

/-- A compact region whose frontier lies in a closed ball is contained in that
ball as well. -/
public theorem subset_closedBall_of_frontier_subset {K : Set Plane} (hK : IsCompact K)
    (c : Plane) {r : ℝ} (hr : 0 < r) (hfront : frontier K ⊆ Metric.closedBall c r) :
    K ⊆ Metric.closedBall c r := by
  let P := Metric.closedBall c r
  have hPint : (_root_.interior P).Nonempty :=
    ⟨c, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have hC : IsPreconnected Pᶜ :=
    isPreconnected_compl_of_convex (convex_closedBall c r) hPint Metric.isBounded_closedBall
  have hdis : Disjoint Pᶜ (frontier K) := by
    rw [disjoint_left]
    exact fun _ hx hxf => hx (hfront hxf)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall c
  let t := max r R + 1
  let p : Plane := c + (t, 0)
  have ht : 0 < t := by dsimp [t]; linarith [le_max_left r R]
  have hdist : dist p c = t := by
    rw [dist_eq_norm]
    change ‖c + (t, 0) - c‖ = t
    rw [add_sub_cancel_left, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_pos ht, abs_zero, max_eq_left ht.le]
  have hpP : p ∈ Pᶜ := by
    change ¬ dist p c ≤ r
    rw [hdist]
    dsimp [t]
    linarith [le_max_left r R]
  have hpK : p ∉ K := by
    intro hp
    have hle : dist p c ≤ R := hR hp
    rw [hdist] at hle
    dsimp [t] at hle
    linarith [le_max_right r R]
  rcases chamber_inside_or_outside hK.isClosed hC hdis with h | h
  · exact (hpK (h hpP)).elim
  · intro x hx
    by_contra hxp
    exact disjoint_left.mp h hxp hx

#print axioms uniform_innerRadius_of_finite_frontiers
#print axioms subset_closedBall_of_frontier_subset

end MO407222

end MO407222_FiniteFrontiers

/-! ## MO407222_HexFinite -/

section MO407222_HexFinite

/-! Finite certificates for the six-vertex reference model. -/

namespace MO407222

/-- A particular unordered pair of vertices occurs consecutively in a stored
hexagon order. -/
@[expose] public def HexStoredEdge (f : Fin 6 → Fin 6) (a b : Fin 6) : Prop :=
  ∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

public instance (f : Fin 6 → Fin 6) (a b : Fin 6) : Decidable (HexStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 6, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

/-- The endpoints of two chords, each listed in increasing order, alternate
on the outside cycle. -/
@[expose] public def HexChordsAlternate (a b c d : Fin 6) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

public instance (a b c d : Fin 6) : Decidable (HexChordsAlternate a b c d) :=
  inferInstanceAs (Decidable ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
/-- A hexagon order either follows the outside cycle or contains two chords
whose endpoints alternate. -/
public theorem hex_order_cyclic_or_alternating : ∀ f : Equiv.Perm (Fin 6),
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      ∃ a b c d : Fin 6, HexChordsAlternate a b c d ∧ HexStoredEdge f a b ∧ HexStoredEdge f c d := by
  decide

namespace HexFinite

@[expose] public def hexVInt : Fin 6 → ℤ × ℤ := ![(1, 1), (2, -1), (1, -2), (-1, -1), (-2, 1), (-1, 2)]

@[expose] public def chordX (a b : Fin 6) : ℤ := (hexVInt a).2 - (hexVInt b).2
@[expose] public def chordY (a b : Fin 6) : ℤ := (hexVInt b).1 - (hexVInt a).1
@[expose] public def chordC (a b : Fin 6) : ℤ :=
  (hexVInt a).1 * (hexVInt b).2 - (hexVInt b).1 * (hexVInt a).2

@[expose] public def chordDet (a b c d e f : Fin 6) : ℤ :=
  (chordX c d * chordY e f - chordY c d * chordX e f) * chordC a b +
  (chordX e f * chordY a b - chordY e f * chordX a b) * chordC c d +
  (chordX a b * chordY c d - chordY a b * chordX c d) * chordC e f

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
public theorem chordDet_zero_only_diameters : ∀ a b c d e f : Fin 6,
    HexChordsAlternate a b c d → e < f → (e, f) ≠ (a, b) → (e, f) ≠ (c, d) →
    chordDet a b c d e f = 0 → b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  decide

@[expose] public def chordVector (a b : Fin 6) : ℤ × ℤ := hexVInt b - hexVInt a

@[expose] public def intDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

@[expose] public def crossingDen (a b c d : Fin 6) : ℤ := intDet (chordVector a b) (chordVector c d)

@[expose] public def crossingT (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector c d) / (crossingDen a b c d : ℚ)

@[expose] public def crossingU (a b c d : Fin 6) : ℚ :=
  intDet (chordVector a c) (chordVector a b) / (crossingDen a b c d : ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
public theorem crossing_numerators : ∀ a b c d : Fin 6, HexChordsAlternate a b c d →
    let D := crossingDen a b c d
    let N := intDet (chordVector a c) (chordVector c d)
    let M := intDet (chordVector a c) (chordVector a b)
    (0 < N ∧ N < D ∧ 0 < M ∧ M < D ∧ 0 < D) ∨
      (D < N ∧ N < 0 ∧ D < M ∧ M < 0 ∧ D < 0) := by
  decide

public theorem crossing_parameters (a b c d : Fin 6) (h : HexChordsAlternate a b c d) :
    crossingDen a b c d ≠ 0 ∧
      (0 < crossingT a b c d ∧ crossingT a b c d < 1) ∧
      (0 < crossingU a b c d ∧ crossingU a b c d < 1) := by
  rcases crossing_numerators a b c d h with ⟨ht, ht', hu, hu', hd⟩ | ⟨ht', ht, hu', hu, hd⟩
  · have hd' : (0 : ℚ) < (crossingDen a b c d : ℚ) := by exact_mod_cast hd
    refine ⟨hd.ne', ⟨div_pos (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast hu'
  · have hd' : (crossingDen a b c d : ℚ) < 0 := by exact_mod_cast hd
    refine ⟨hd.ne, ⟨div_pos_of_neg_of_neg (by exact_mod_cast ht) hd', ?_⟩,
      ⟨div_pos_of_neg_of_neg (by exact_mod_cast hu) hd', ?_⟩⟩
    · unfold crossingT
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast ht'
    · unfold crossingU
      apply (div_lt_iff_of_neg hd').2
      rw [one_mul]
      exact_mod_cast hu'

end HexFinite

#print axioms hex_order_cyclic_or_alternating

end MO407222

end MO407222_HexFinite

/-! ## MO407222_Regular -/

section MO407222_Regular

/-! Geometry of the regular-grid hypotheses in the problem statement. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

/-- The frontier of a nondegenerate triangle is the union of its three stored edges. -/
public theorem triangle_frontier_convexHull (p : Polygon Plane 3)
    (hi : AffineIndependent ℝ p.vertices) :
    frontier (convexHull ℝ (range p)) = p.boundary ℝ := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨p.vertices, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  have hclosed : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  change frontier (convexHull ℝ (range b)) = p.boundary ℝ
  rw [frontier, hclosed.closure_eq, b.interior_convexHull,
    b.convexHull_eq_nonneg_coord]
  have hedge (i : Fin 3) : p.edgeSet ℝ i = segment ℝ (b i) (b (finRotate 3 i)) :=
    affineSegment_eq_segment _ _ _
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  have hrot2 : finRotate 3 (2 : Fin 3) = 0 := by decide
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨h₀, hpos⟩
    push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hz : b.coord j x = 0 := le_antisymm hj (h₀ j)
    have hsum := b.sum_coord_apply_eq_one x
    have hx := b.linear_combination_coord_eq_self x
    rw [Fin.sum_univ_three] at hsum hx
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      rw [hedge, hrot1]
      refine ⟨_, _, h₀ 1, h₀ 2, ?_, ?_⟩
      · simpa only [hz, zero_add] using hsum
      · simpa only [hz, zero_smul, zero_add] using hx
    · refine ⟨2, ?_⟩
      rw [hedge, hrot2]
      refine ⟨_, _, h₀ 2, h₀ 0, ?_, ?_⟩
      · rw [add_comm]
        simpa only [hz, add_zero] using hsum
      · rw [add_comm]
        simpa only [hz, zero_smul, add_zero] using hx
    · refine ⟨0, ?_⟩
      rw [hedge, hrot0]
      refine ⟨_, _, h₀ 0, h₀ 1, ?_, ?_⟩
      · simpa only [hz, add_zero] using hsum
      · simpa only [hz, zero_smul, add_zero] using hx
  · rintro ⟨i, hi⟩
    rw [hedge, segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have hc (j : Fin 3) :
        b.coord j (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) =
          (1 - t) * (if j = i then 1 else 0) +
            t * (if j = finRotate 3 i then 1 else 0) := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        b.coord_apply, b.coord_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨fun j => ?_, ?_⟩
    · rw [hc]
      have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      split_ifs <;> simp [ht.1, ht']
    · have hz : b.coord (finRotate 3 (finRotate 3 i))
          (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) = 0 := by
        rw [hc]
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> simp [hrot0, hrot1, hrot2]
      exact fun hp => (ne_of_gt (hp _)) hz

/-- The region of a three-sided tile is its vertex hull. -/
public theorem triangle_region_eq_convexHull (T : PlaneTiling) (i : T.Cell)
    (h : (T.tile i).sideCount = 3) :
    (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  apply region_eq_convexHull_of_frontier_eq
  generalize ht : T.tile i = t at h ⊢
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at h
  subst n
  apply triangle_frontier_convexHull
  have hpoints : p.vertices = ![p 0, p 1, p 2] := by
    funext j
    fin_cases j <;> rfl
  change AffineIndependent ℝ p.vertices
  rw [hpoints]
  rw [affineIndependent_iff_not_collinear_set]
  have hrot0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have hrot1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  simpa only [hrot0, hrot1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] using hg 0

/-- In the problem's definition of a regular grid, the stored vertex count equals
the number of roots of unity. -/
public theorem regularGrid_sideCount {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n) (i : T.Cell) : (T.tile i).sideCount = n := by
  classical
  obtain ⟨_, radius, hr, htile⟩ := h
  obtain ⟨c, s, hs, hvertices⟩ := htile i
  have hs0 : s ≠ 0 := by
    intro hzero
    simp [hzero] at hs
    linarith
  have h₁ : Function.Injective (fun j => Complex.mk ((T.tile i).polygon j).1
      ((T.tile i).polygon j).2) :=
    Complex.equivRealProd.symm.injective.comp (T.tile i).distinctCorners
  have h₂ : Function.Injective (fun z : ℂ => c + s * z) := fun _ _ h =>
    mul_left_cancel₀ hs0 (add_left_cancel h)
  have hroots : {z : ℂ | z ^ n = 1} = ↑(Polynomial.nthRootsFinset n (1 : ℂ)) := by
    ext z
    exact (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).symm
  have hcard := congrArg Set.ncard hvertices
  rw [ncard_range_of_injective h₁, Nat.card_fin, ncard_image_of_injective _ h₂,
    hroots, ncard_coe_finset, (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset] at hcard
  exact hcard

/-- Every tile of a regular triangular grid is the convex hull of its vertices. -/
public theorem regularGrid_three_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) :=
  triangle_region_eq_convexHull T i (regularGrid_sideCount (by decide) h i)

/-- A complex similarity written as an affine equivalence to the Cartesian plane. -/
@[expose] public noncomputable def complexSimilarity (c s : ℂ) (hs : s ≠ 0) : ℂ ≃ᵃ[ℝ] Plane :=
  ((Units.mulLeftLinearEquiv ℝ ℂ (Units.mk0 s hs)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ c)).trans Complex.equivRealProdLm.toAffineEquiv

public theorem complexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    complexSimilarity c s hs z = Complex.equivRealProd (c + s * z) := rfl

/-- The Cartesian product metric is bounded above by Euclidean distance and
below by half that distance, including after a complex similarity. -/
public theorem complexSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (z w : ℂ) :
    dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) ≤ ‖s‖ * dist z w ∧
    ‖s‖ * dist z w ≤ 2 * dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) := by
  have hsub : (c + s * z) - (c + s * w) = s * (z - w) := by ring
  have hd : dist (complexSimilarity c s hs z) (complexSimilarity c s hs w) =
      max |(s * (z - w)).re| |(s * (z - w)).im| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change max |(c + s * z).re - (c + s * w).re| |(c + s * z).im - (c + s * w).im| = _
    rw [← Complex.sub_re, ← Complex.sub_im, hsub]
  rw [hd, dist_eq_norm, ← norm_mul]
  refine ⟨max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _), ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm

/-- The same similarity with Cartesian coordinates on the source plane. -/
@[expose] public noncomputable def cartesianSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  Complex.equivRealProdLm.symm.toAffineEquiv.trans (complexSimilarity c s hs)

public theorem cartesianSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    cartesianSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

public theorem cartesianSimilarity_dist (c s : ℂ) (hs : s ≠ 0) (x y : Plane) :
    dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) ≤ 2 * ‖s‖ * dist x y ∧
    ‖s‖ * dist x y ≤ 2 * dist (cartesianSimilarity c s hs x) (cartesianSimilarity c s hs y) := by
  let u := Complex.equivRealProd.symm x
  let v := Complex.equivRealProd.symm y
  have hid : dist x y ≤ dist u v ∧ dist u v ≤ 2 * dist x y := by
    simpa only [u, v, complexSimilarity_apply, norm_one, one_mul, zero_add, Equiv.apply_symm_apply]
      using complexSimilarity_dist 0 1 one_ne_zero u v
  have h := complexSimilarity_dist c s hs u v
  refine ⟨?_, (mul_le_mul_of_nonneg_left hid.1 (norm_nonneg s)).trans h.2⟩
  calc
    _ ≤ ‖s‖ * dist u v := h.1
    _ ≤ ‖s‖ * (2 * dist x y) := mul_le_mul_of_nonneg_left hid.2 (norm_nonneg s)
    _ = 2 * ‖s‖ * dist x y := by ring

public theorem normSq_cartesian_sub (x y : Plane) :
    Complex.normSq (Complex.equivRealProd.symm x - Complex.equivRealProd.symm y) =
      planeDistSq x y := by
  change (x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2) = _
  unfold planeDistSq
  ring

/-- Once their regions are identified with the vertex hulls, a family of regular
tiles of common radius has uniform inner and outer bounds in the window metric. -/
public theorem regularGrid_uniformTileBounds_of_convexHull {T : PlaneTiling} {n : ℕ} (hn : 0 < n)
    (h : T.regularGrid n)
    (hregion : ∀ i, (T.tile i).region = convexHull ℝ (range (T.tile i).polygon)) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, radius, hr, htiles⟩ := h
  choose center scale hscale hvertices using htiles
  have hscale₀ (i : T.Cell) : scale i ≠ 0 := by
    intro hzero
    have h := hscale i
    rw [hzero, norm_zero] at h
    exact hr.ne' h.symm
  let A (i : T.Cell) := complexSimilarity (center i) (scale i) (hscale₀ i)
  let e (i : T.Cell) : ℂ ≃ₜ Plane := (A i).toContinuousAffineEquiv.toHomeomorph
  let roots : Set ℂ := {z | z ^ n = 1}
  let P := convexHull ℝ roots
  have himage (i : T.Cell) : (T.tile i).region = e i '' P := by
    rw [hregion]
    change convexHull ℝ (range (T.tile i).polygon) = (A i).toAffineMap '' convexHull ℝ roots
    rw [(A i).toAffineMap.image_convexHull]
    congr 1
    have hh := congrArg (fun s : Set ℂ => Complex.equivRealProd '' s) (hvertices i)
    rw [← Set.range_comp, Set.image_image] at hh
    exact hh
  have hint (i : T.Cell) : _root_.interior (T.tile i).region = e i '' _root_.interior P := by
    rw [himage, (e i).image_interior]
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.1 (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  have hnonempty : (_root_.interior (T.tile i₀).region).Nonempty := by
    rw [← closure_nonempty_iff, (T.tile i₀).regularRegion]
    exact tile_region_nonempty (T.tile i₀)
  rw [hint, image_nonempty] at hnonempty
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
    (show p ∈ _root_.interior (_root_.interior P) from by rwa [interior_interior]))
  have hPbounded : Bornology.IsBounded P := by
    refine Metric.isBounded_closedBall.subset (convexHull_min ?_ (convex_closedBall (0 : ℂ) 1))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_one_of_pow_eq_one hz hn.ne']
  obtain ⟨R, hR, hP⟩ := hPbounded.subset_closedBall_lt 0 p
  have hmetric (i : T.Cell) (z w : ℂ) :
      dist (e i z) (e i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (e i z) (e i w) := by
    change dist (A i z) (A i w) ≤ radius * dist z w ∧
      radius * dist z w ≤ 2 * dist (A i z) (A i w)
    simpa only [hscale i] using complexSimilarity_dist (center i) (scale i) (hscale₀ i) z w
  refine ⟨{
    innerRadius := radius * δ / 2
    outerRadius := radius * R
    inner_pos := by positivity
    outer_pos := mul_pos hr hR
    center := fun i => e i p
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨z, rfl⟩ := (e i).surjective x
    rw [hint]
    refine ⟨z, hball ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hd := (hmetric i z p).2
    exact (mul_lt_mul_iff_right₀ hr).mp (by nlinarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (hmetric i z p).1.trans (mul_le_mul_of_nonneg_left (hP hz) hr.le)

/-- Uniform inner and outer radii for every tiling satisfying `regularGrid 3`. -/
public theorem regularGrid_three_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 3) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_three_region_eq_convexHull h)

public theorem extremePoints_segment_pair {a b : Plane} (hab : a ≠ b) :
    (segment ℝ a b).extremePoints ℝ = ({a, b} : Set Plane) := by
  have hleft (x y : Plane) (hne : x ≠ y) : x ∈ (segment ℝ x y).extremePoints ℝ := by
    refine mem_extremePoints_iff_forall_segment.mpr ⟨left_mem_segment ℝ x y, ?_⟩
    simp only [segment_eq_image_lineMap]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨t, ht, hx⟩
    have hzero : AffineMap.lineMap u v t = 0 := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_zero]
      exact hx
    by_cases hu₀ : u = 0
    · exact Or.inl (by simp [hu₀])
    by_cases hv₀ : v = 0
    · exact Or.inr (by simp [hv₀])
    have hu' := lt_of_le_of_ne hu.1 (Ne.symm hu₀)
    have hv' := lt_of_le_of_ne hv.1 (Ne.symm hv₀)
    exfalso
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hzero
    rcases eq_or_lt_of_le ht.2 with ht₁ | ht₁
    · simp [ht₁, hv₀] at hzero
    · nlinarith [mul_pos (sub_pos.mpr ht₁) hu', mul_nonneg ht.1 hv'.le]
  apply Subset.antisymm
  · rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  · rw [insert_subset_iff, singleton_subset_iff]
    refine ⟨hleft a b hab, ?_⟩
    rw [segment_symm]
    exact hleft b a hab.symm

public theorem tile_eq_of_mem_interior_mem {T : PlaneTiling} {i j : T.Cell} {p : Plane}
    (hi : p ∈ _root_.interior (T.tile i).region) (hj : p ∈ (T.tile j).region) : i = j := by
  by_contra hne
  rw [← (T.tile j).regularRegion] at hj
  obtain ⟨q, hq⟩ := mem_closure_iff_nhds.mp hj _
    (isOpen_interior.mem_nhds hi)
  exact (Set.disjoint_left.mp (T.disjointInteriors hne)) hq.1 hq.2

public theorem segment_endpoints {a b x y : Plane} (hab : a ≠ b) (hxy : x ≠ y)
    (h : segment ℝ a b = segment ℝ x y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have he : ({x, y} : Set Plane) = {a, b} := by
    rw [← extremePoints_segment_pair hxy, ← extremePoints_segment_pair hab, h]
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Set Plane) := he ▸ (by simp : x ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  have hy : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Set Plane) := he ▸ (by simp : y ∈ ({x, y} : Set Plane))
    simpa only [mem_insert_iff, mem_singleton_iff] using this
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> grind

#print axioms regularGrid_three_region_eq_convexHull
#print axioms regularGrid_three_uniformTileBounds

end MO407222

end MO407222_Regular

/-! ## MO407222_HexReference -/

section MO407222_HexReference

/-! Euclidean coordinates for the existing affine hexagon tiling. -/

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

/-- The change from the integer-coordinate reference hexagon to the complex
plane in which its vertices lie on the unit circle. -/
@[expose] public noncomputable def hexToComplex : Plane ≃ₗ[ℝ] ℂ where
  toFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) * Real.sqrt 3 / 6⟩
  invFun z := (z.re + Real.sqrt 3 * z.im, z.re - Real.sqrt 3 * z.im)
  left_inv p := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Prod.ext
    · change (p.1 + p.2) / 2 + Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.1
      linear_combination (p.1 - p.2) / 6 * h
    · change (p.1 + p.2) / 2 - Real.sqrt 3 * ((p.1 - p.2) * Real.sqrt 3 / 6) = p.2
      linear_combination -(p.1 - p.2) / 6 * h
  right_inv z := by
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · change (z.re + Real.sqrt 3 * z.im + (z.re - Real.sqrt 3 * z.im)) / 2 = z.re
      ring
    · change ((z.re + Real.sqrt 3 * z.im) - (z.re - Real.sqrt 3 * z.im)) * Real.sqrt 3 / 6 = z.im
      linear_combination z.im / 3 * h
  map_add' p q := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    apply Complex.ext <;>
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The root with argument π/3, written in Cartesian complex coordinates. -/
@[expose] public noncomputable def hexRoot : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

public theorem hexRoot_sq : hexRoot ^ 2 = hexRoot - 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, hexRoot]
    linear_combination -h / 4
  · simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, hexRoot]
    ring

public theorem hexRoot_cube : hexRoot ^ 3 = -1 := by
  rw [pow_succ, hexRoot_sq, sub_mul, one_mul, ← pow_two, hexRoot_sq]
  ring

public theorem hexRoot_pow_four : hexRoot ^ 4 = -hexRoot := by
  rw [pow_succ, hexRoot_cube, neg_one_mul]

public theorem hexRoot_pow_five : hexRoot ^ 5 = 1 - hexRoot := by
  rw [pow_succ, hexRoot_pow_four, neg_mul, ← pow_two, hexRoot_sq]
  ring

public theorem hexRoot_primitive : IsPrimitiveRoot hexRoot 6 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ ?_
  · rw [show 6 = 3 * 2 by decide, pow_mul, hexRoot_cube, neg_one_sq]
  · intro k hk hk'
    interval_cases k <;> intro h <;>
      simp only [pow_one, hexRoot_sq, hexRoot_cube, hexRoot_pow_four, hexRoot_pow_five] at h <;>
      have he := congrArg Complex.re h <;>
      norm_num [Complex.sub_re, hexRoot] at he

public theorem hexV_toComplex (i : Fin 6) : hexToComplex (hexV i) = hexRoot ^ i.val := by
  have htab (j : Fin 6) :
      hexRoot ^ j.val = ![1, hexRoot, hexRoot - 1, -1, -hexRoot, 1 - hexRoot] j := by
    fin_cases j
    · exact pow_zero _
    · exact pow_one _
    · exact hexRoot_sq
    · exact hexRoot_cube
    · exact hexRoot_pow_four
    · exact hexRoot_pow_five
  rw [htab]
  fin_cases i <;> apply Complex.ext <;>
    norm_num [hexToComplex, hexV, hexRoot, Complex.sub_re, Complex.sub_im] <;> ring

public theorem sixthRoots_eq_hexVertices : {z : ℂ | z ^ 6 = 1} = range (fun i => hexToComplex (hexV i)) := by
  ext z
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := hexRoot_primitive.eq_pow_of_pow_eq_one h
    exact ⟨⟨i, hi⟩, (hexV_toComplex ⟨i, hi⟩).trans he⟩
  · rintro ⟨i, rfl⟩
    change (hexToComplex (hexV i)) ^ 6 = 1
    rw [hexV_toComplex, ← pow_mul, mul_comm i.val, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]

/-- The reference hexagon chart whose complex center and scale are `c` and `s`. -/
@[expose] public noncomputable def hexSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  hexToComplex.toAffineEquiv.trans (complexSimilarity c s hs)

public theorem hexSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    hexSimilarity c s hs p = Complex.equivRealProd (c + s * hexToComplex p) := rfl

public theorem hex_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    range t.polygon = hexSimilarity c s hs '' range hexV := by
  rw [sixthRoots_eq_hexVertices] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, hexSimilarity_apply] using hh

/-- Centers of the affine reference hexagon tiling, in complex coordinates. -/
public theorem hex_shift_toComplex (i : ℤ × ℤ) :
    hexToComplex (Tiling.hexShift i) = i.1 • (1 + hexRoot) + i.2 • (2 - hexRoot) := by
  rw [← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  apply Complex.ext
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_re, Complex.sub_re, hexRoot]
    ring
  · simp [hexToComplex, Tiling.hexShift, smul_eq_mul, Complex.mul_im, Complex.sub_im, hexRoot]
    ring

/-- Translates of the reference hexagon in any chart cover the whole plane. -/
public theorem hex_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ hexSimilarity (c + s * hexToComplex (Tiling.hexShift i)) s hs '' hexReg := by
  obtain ⟨q, rfl⟩ := (hexSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, Tiling.hexRegion i from Tiling.hexTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, hexSimilarity_apply, hexSimilarity_apply, map_add hexToComplex]
  congr 1
  ring

#print axioms hex_vertices_image
#print axioms hex_chart_covers

end MO407222

end MO407222_HexReference

/-! ## MO407222_TripleCrossing -/

section MO407222_TripleCrossing

/-! The local obstruction to a three-line crossing on a closed disk. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

@[expose] public def xCoord : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
@[expose] public def yCoord : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

@[expose] public def positiveSector (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : Set Plane :=
  Metric.ball 0 r ∩ l ⁻¹' Ioi 0 ∩ m ⁻¹' Ioi 0

public theorem sector_convex (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) :
    Convex ℝ (positiveSector r l m) :=
  ((convex_ball _ _).inter ((convex_Ioi _).linear_preimage l)).inter
    ((convex_Ioi _).linear_preimage m)

public theorem sector_open (r : ℝ) (l m : Plane →ₗ[ℝ] ℝ) : IsOpen (positiveSector r l m) :=
  (Metric.isOpen_ball.inter (isOpen_Ioi.preimage l.continuous_of_finiteDimensional)).inter
    (isOpen_Ioi.preimage m.continuous_of_finiteDimensional)

public theorem sector_accumulates {r : ℝ} (hr : 0 < r) {l m : Plane →ₗ[ℝ] ℝ}
    {v : Plane} (hl : 0 < l v) (hm : 0 < m v) : (0 : Plane) ∈ closure (positiveSector r l m) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min r ε / (‖v‖ + 1)
  have ht : 0 < t := div_pos (lt_min hr hε) (by positivity)
  have hd : dist (t • v) 0 < min r ε := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change min r ε / (‖v‖ + 1) * ‖v‖ < min r ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [lt_min hr hε]
  refine ⟨t • v, ⟨⟨(lt_min_iff.mp hd).1, ?_⟩, ?_⟩,
    by rw [dist_comm]; exact (lt_min_iff.mp hd).2⟩
  · change 0 < l (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hl
  · change 0 < m (t • v)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht hm

@[expose] public def lowerPositive (r : ℝ) : Set Plane := positiveSector r yCoord (xCoord - yCoord)
@[expose] public def upperPositive (r : ℝ) : Set Plane := positiveSector r xCoord (yCoord - xCoord)
@[expose] public def northwest (r : ℝ) : Set Plane := positiveSector r (-xCoord) yCoord
@[expose] public def southeast (r : ℝ) : Set Plane := positiveSector r xCoord (-yCoord)

public theorem midpoints_ball {r : ℝ} (hr : 0 < r) :
    ((r / 2, r / 2) : Plane) ∈ Metric.ball 0 r ∧
    ((r / 2, 0) : Plane) ∈ Metric.ball 0 r ∧ ((0, r / 2) : Plane) ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  norm_num [abs_of_pos (show 0 < r / 2 by positivity), hr]

public theorem triple_avoid {K : Set Plane} {r : ℝ}
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    Disjoint (lowerPositive r) (frontier K) ∧ Disjoint (upperPositive r) (frontier K) ∧
      Disjoint (northwest r) (frontier K) ∧ Disjoint (southeast r) (frontier K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [disjoint_left] <;>
    rintro p ⟨⟨hp, h₁⟩, h₂⟩ hpf
  all_goals
    simp only [mem_preimage, mem_Ioi, xCoord, yCoord, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
    rcases (haxes p hp).mp hpf with h | h | h <;> linarith

public theorem triple_adjacent {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) :
    ((lowerPositive r ⊆ K ∧ Disjoint (upperPositive r) K) ∨
      (Disjoint (lowerPositive r) K ∧ upperPositive r ⊆ K)) ∧
    ((lowerPositive r ⊆ K ∧ Disjoint (southeast r) K) ∨
      (Disjoint (lowerPositive r) K ∧ southeast r ⊆ K)) ∧
    ((upperPositive r ⊆ K ∧ Disjoint (northwest r) K) ∨
      (Disjoint (upperPositive r) K ∧ northwest r ⊆ K)) := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  obtain ⟨ha, hb, hc, hd⟩ := triple_avoid haxes
  obtain ⟨hdiag, hright, htop⟩ := midpoints_ball hr
  have hhalf : 0 < r / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord yCoord) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hb (sector_open _ _ _)
    · exact ⟨(r / 2, r / 2), ⟨⟨hdiag, hhalf⟩, hhalf⟩, (haxes _ hdiag).mpr (Or.inr (Or.inr rfl))⟩
    · rintro q ⟨⟨⟨hq, hx⟩, hy⟩, hqf⟩
      have hne : q.2 ≠ q.1 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inr h.symm)))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hq, hy⟩, sub_pos.mpr h⟩
      · exact Or.inr ⟨⟨hq, hx⟩, sub_pos.mpr h⟩
  · apply adjacent_chambers_opposite (V := positiveSector r xCoord (xCoord - yCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected ha hd (sector_open _ _ _)
    · refine ⟨(r / 2, 0), ⟨⟨hright, hhalf⟩, ?_⟩, (haxes _ hright).mpr (Or.inr (Or.inl rfl))⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hx⟩, hyx⟩, hqf⟩
      have hy : q.2 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inr (Or.inl h)))
      rcases lt_or_gt_of_ne hy with h | h
      · exact Or.inr ⟨⟨hq, hx⟩, neg_pos.mpr h⟩
      · exact Or.inl ⟨⟨hq, h⟩, hyx⟩
  · apply adjacent_chambers_opposite (V := positiveSector r yCoord (yCoord - xCoord)) hK hreg
      (sector_convex _ _ _).isPreconnected (sector_convex _ _ _).isPreconnected hb hc (sector_open _ _ _)
    · refine ⟨(0, r / 2), ⟨⟨htop, hhalf⟩, ?_⟩, (haxes _ htop).mpr (Or.inl rfl)⟩
      change 0 < r / 2 - 0
      rwa [sub_zero]
    · rintro q ⟨⟨⟨hq, hy⟩, hxy⟩, hqf⟩
      have hx : q.1 ≠ 0 := fun h => hqf ((haxes q hq).mpr (Or.inl h))
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr ⟨⟨hq, neg_pos.mpr h⟩, hy⟩
      · exact Or.inl ⟨⟨hq, h⟩, hxy⟩

public theorem triple_lower_inside_impossible {K : Set Plane} {r : ℝ} (hr : 0 < r)
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2)
    (hin : lowerPositive r ⊆ K) (hout : Disjoint (upperPositive r) K) : False := by
  obtain ⟨_, hR, hT⟩ := triple_adjacent hr hreg haxes
  have acc₀ : (0 : Plane) ∈ closure (lowerPositive r) := by
    apply sector_accumulates hr (v := (2, 1))
    · norm_num [yCoord]
    · norm_num [xCoord, yCoord]
  have acc₁ : (0 : Plane) ∈ closure (upperPositive r) := by
    apply sector_accumulates hr (v := (1, 2))
    · norm_num [xCoord]
    · norm_num [xCoord, yCoord]
  have acc₂ : (0 : Plane) ∈ closure (northwest r) := by
    apply sector_accumulates hr (v := (-1, 1))
    · norm_num [xCoord]
    · norm_num [yCoord]
  have hout₅ : Disjoint (southeast r) K := by
    rcases hR with ⟨_, hh⟩ | ⟨hdis, _⟩
    · exact hh
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₀⟩
      exact (disjoint_left.mp hdis hp (hin hp)).elim
  have hin₂ : northwest r ⊆ K := by
    rcases hT with ⟨hsub, _⟩ | ⟨_, hh⟩
    · obtain ⟨p, hp⟩ := closure_nonempty_iff.mp ⟨(0 : Plane), acc₁⟩
      exact (disjoint_left.mp hout hp (hsub hp)).elim
    · exact hh
  let A : Set Plane := {p | 0 < p.1 + 2 * p.2} ∩ {p | 0 < 2 * p.1 - p.2}
  let B : Set Plane := {p | p.1 + 2 * p.2 < 0} ∪ {p | 2 * p.1 - p.2 < 0}
  have hL : Continuous (fun p : Plane => p.1 + 2 * p.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hM : Continuous (fun p : Plane => 2 * p.1 - p.2) :=
    (continuous_const.mul continuous_fst).sub continuous_snd
  have hA : IsOpen A := (isOpen_lt continuous_const hL).inter (isOpen_lt continuous_const hM)
  have hB : IsOpen B := (isOpen_lt hL continuous_const).union (isOpen_lt hM continuous_const)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro p ⟨hl, hm⟩ (h | h)
    · exact lt_asymm (show 0 < p.1 + 2 * p.2 from hl) h
    · exact lt_asymm (show 0 < 2 * p.1 - p.2 from hm) h
  have hQA : lowerPositive r ⊆ K ∩ A := by
    intro p hp
    refine ⟨hin hp, ?_⟩
    obtain ⟨⟨_, hy⟩, hyx⟩ := hp
    have hy' : 0 < p.2 := hy
    have hyx' : 0 < p.1 - p.2 := hyx
    exact ⟨show 0 < p.1 + 2 * p.2 by linarith, show 0 < 2 * p.1 - p.2 by linarith⟩
  have hQB : northwest r ⊆ K ∩ B := by
    intro p hp
    refine ⟨hin₂ hp, Or.inr ?_⟩
    obtain ⟨⟨_, hx⟩, hy⟩ := hp
    have hx' : 0 < -p.1 := hx
    have hy' : 0 < p.2 := hy
    show 2 * p.1 - p.2 < 0
    linarith
  have hzF := (haxes 0 (Metric.mem_ball_self hr)).2 (Or.inl rfl)
  have hzK : (0 : Plane) ∈ K := by
    have hK : IsClosed K := hreg ▸ isClosed_closure
    simpa only [hK.closure_eq] using (frontier_subset_closure hzF : (0 : Plane) ∈ closure K)
  apply disk_punctured_nhds_cannot_split disk ⟨0, hzK⟩ (Metric.ball_mem_nhds _ hr)
    hA hB hAB (closure_mono hQA acc₀) (closure_mono hQB acc₂)
  rintro p ⟨⟨hpK, hpV⟩, h0⟩
  by_contra hp
  change ¬ ((0 < p.1 + 2 * p.2 ∧ 0 < 2 * p.1 - p.2) ∨
    (p.1 + 2 * p.2 < 0 ∨ 2 * p.1 - p.2 < 0)) at hp
  have hl : 0 ≤ p.1 + 2 * p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inl h)))
  have hm : 0 ≤ 2 * p.1 - p.2 := le_of_not_gt (fun h => hp (Or.inr (Or.inr h)))
  rcases hl.eq_or_lt with he | hl'
  · have hx : 0 < p.1 := by
      by_contra! hh
      exact h0 (Prod.ext (by linarith : p.1 = 0) (by linarith : p.2 = 0))
    apply disjoint_left.mp hout₅ _ hpK
    exact ⟨⟨hpV, hx⟩, show 0 < -p.2 by linarith⟩
  · have he : 0 = 2 * p.1 - p.2 := le_antisymm hm (le_of_not_gt (fun h => hp (Or.inl ⟨hl', h⟩)))
    apply disjoint_left.mp hout _ hpK
    exact ⟨⟨hpV, show 0 < p.1 by linarith⟩, show 0 < p.2 - p.1 by linarith⟩

/-- A regular closed disk cannot have the two axes and the diagonal as its
local frontier at the origin. -/
public theorem disk_frontier_not_three_axes {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {r : ℝ} (hr : 0 < r)
    (haxes : ∀ q ∈ Metric.ball (0 : Plane) r, q ∈ frontier K ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 = q.2) : False := by
  rcases (triple_adjacent hr hreg haxes).1 with ⟨hin, hout⟩ | ⟨hout, hin⟩
  · exact triple_lower_inside_impossible hr disk hreg haxes hin hout
  · let swap := Homeomorph.prodComm ℝ ℝ
    let K' := swap.symm '' K
    obtain ⟨e⟩ := disk
    have hd : Nonempty (K' ≃ₜ ↥(windowBox 1)) := ⟨(swap.symm.image K).symm.trans e⟩
    have hreg' : closure (_root_.interior K') = K' := by
      rw [← swap.symm.image_interior, ← swap.symm.image_closure, hreg]
    have haxes' (p : Plane) (hp : p ∈ Metric.ball (0 : Plane) r) :
        p ∈ frontier K' ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
      have hs : swap p ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp ⊢
        simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hp
      rw [← swap.symm.image_frontier, swap.symm.image_eq_preimage_symm]
      change swap p ∈ frontier K ↔ _
      rw [haxes (swap p) hs]
      change (p.2 = 0 ∨ p.1 = 0 ∨ p.2 = p.1) ↔ _
      tauto
    apply triple_lower_inside_impossible hr hd hreg' haxes'
    · intro p hp
      refine ⟨swap p, hin ⟨⟨?_, hp.1.2⟩, hp.2⟩, swap.symm_apply_apply p⟩
      have hball := hp.1.1
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
      simpa only [show (swap p).1 = p.2 from rfl, show (swap p).2 = p.1 from rfl, max_comm] using hball
    · rw [disjoint_left]
      rintro p hp ⟨q, hq, rfl⟩
      have hball := hp.1.1
      have hball' : q ∈ Metric.ball (0 : Plane) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball ⊢
        simpa only [show (swap.symm q).1 = q.2 from rfl, show (swap.symm q).2 = q.1 from rfl, max_comm] using hball
      exact disjoint_left.mp hout ⟨⟨hball', hp.1.2⟩, hp.2⟩ hq

/-- The three-line obstruction in the chart whose coordinate vectors are
`u` and `v`. The third line points in direction `u + v`. -/
public theorem disk_frontier_not_three_lines {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (u v : Plane) (hdet : planeDet u v ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hfront : ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • u) ∨ q ∈ range (fun t : ℝ => t • v) ∨
        q ∈ range (fun t : ℝ => t • (u + v))) : False := by
  let e := (directionsEquiv u v hdet).toContinuousLinearEquiv.toHomeomorph
  let P := e.symm '' K
  obtain ⟨D⟩ := disk
  have hD : Nonempty (P ≃ₜ ↥(windowBox 1)) := ⟨(e.symm.image K).symm.trans D⟩
  have hP : closure (_root_.interior P) = P := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have heval (q : Plane) : e q = q.1 • u + q.2 • v := rfl
  have he0 : e 0 = 0 := by rw [heval]; simp
  have hN : e ⁻¹' Metric.ball (0 : Plane) δ ∈ 𝓝 (0 : Plane) := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    rw [he0]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  apply disk_frontier_not_three_axes hD hP hr
  intro q hq
  rw [← e.symm.image_frontier, e.symm.image_eq_preimage_symm]
  change e q ∈ frontier K ↔ _
  rw [hfront (e q) (hball hq)]
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩)
    · have hh : e ((t, 0) : Plane) = e q := by rw [heval]; simpa only [zero_smul, add_zero] using ht
      exact Or.inr (Or.inl (congrArg Prod.snd (e.injective hh)).symm)
    · have hh : e ((0, t) : Plane) = e q := by rw [heval]; simpa only [zero_smul, zero_add] using ht
      exact Or.inl (congrArg Prod.fst (e.injective hh)).symm
    · have hh : e ((t, t) : Plane) = e q := by rw [heval]; simpa only [smul_add] using ht
      exact Or.inr (Or.inr ((congrArg Prod.fst (e.injective hh)).symm.trans (congrArg Prod.snd (e.injective hh))))
  · rintro (h | h | h)
    · exact Or.inr (Or.inl ⟨q.2, by rw [heval, h, zero_smul, zero_add]⟩)
    · exact Or.inl ⟨q.1, by rw [heval, h, zero_smul, add_zero]⟩
    · exact Or.inr (Or.inr ⟨q.1, by
        change q.1 • (u + v) = e q
        rw [heval, smul_add, ← h]⟩)

#print axioms disk_frontier_not_three_axes
#print axioms disk_frontier_not_three_lines

end MO407222

end MO407222_TripleCrossing

/-! ## MO407222_HexOrder -/

section MO407222_HexOrder

/-! Finite chord geometry of the reference hexagon. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open HexTile HexFinite

public theorem hexVInt_cast (i : Fin 6) :
    hexV i = (((hexVInt i).1 : ℝ), ((hexVInt i).2 : ℝ)) := by
  fin_cases i <;> norm_num [hexV, hexVInt]

public theorem point_on_chord_line {a b : Fin 6} {p : Plane}
    (hp : p ∈ segment ℝ (hexV a) (hexV b)) :
    (chordX a b : ℝ) * p.1 + (chordY a b : ℝ) * p.2 + (chordC a b : ℝ) = 0 := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, _, rfl⟩ := hp
  rw [AffineMap.lineMap_apply_module, hexVInt_cast, hexVInt_cast]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, chordX, chordY, chordC]
  push_cast
  ring

/-- Three different reference chords with a common point, the first two having
alternating endpoints, must all be diameters. -/
public theorem hex_concurrent_chords_are_diameters {a b c d e f : Fin 6} {p : Plane}
    (halt : HexChordsAlternate a b c d) (hef : e < f) (h₁ : (e, f) ≠ (a, b))
    (h₂ : (e, f) ≠ (c, d)) (hp₁ : p ∈ segment ℝ (hexV a) (hexV b))
    (hp₂ : p ∈ segment ℝ (hexV c) (hexV d)) (hp₃ : p ∈ segment ℝ (hexV e) (hexV f)) :
    b = a + 3 ∧ d = c + 3 ∧ f = e + 3 := by
  have h1 := point_on_chord_line hp₁
  have h2 := point_on_chord_line hp₂
  have h3 := point_on_chord_line hp₃
  apply chordDet_zero_only_diameters a b c d e f halt hef h₁ h₂
  have hreal : (chordDet a b c d e f : ℝ) = 0 := by
    unfold chordDet
    push_cast
    linear_combination
      ((chordX c d : ℝ) * (chordY e f : ℝ) - (chordY c d : ℝ) * (chordX e f : ℝ)) * h1 +
      ((chordX e f : ℝ) * (chordY a b : ℝ) - (chordY e f : ℝ) * (chordX a b : ℝ)) * h2 +
      ((chordX a b : ℝ) * (chordY c d : ℝ) - (chordY a b : ℝ) * (chordX c d : ℝ)) * h3
  exact_mod_cast hreal

/-- Alternating endpoint pairs meet transversely in the interiors of both
reference hexagon chords. -/
public theorem hex_alternating_chords_cross {a b c d : Fin 6} (halt : HexChordsAlternate a b c d) :
    ∃ p : Plane, p ∈ openSegment ℝ (hexV a) (hexV b) ∧ p ∈ openSegment ℝ (hexV c) (hexV d) ∧
      planeDet (hexV b - hexV a) (hexV d - hexV c) ≠ 0 := by
  obtain ⟨hden, ⟨ht₀, ht₁⟩, ⟨hu₀, hu₁⟩⟩ := crossing_parameters a b c d halt
  let t : ℝ := crossingT a b c d
  let u : ℝ := crossingU a b c d
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingT a b c d : ℝ); exact_mod_cast ht₀,
      by change (crossingT a b c d : ℝ) < 1; exact_mod_cast ht₁⟩
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨by change 0 < (crossingU a b c d : ℝ); exact_mod_cast hu₀,
      by change (crossingU a b c d : ℝ) < 1; exact_mod_cast hu₁⟩
  have hd : (crossingDen a b c d : ℝ) ≠ 0 := by exact_mod_cast hden
  have he : AffineMap.lineMap (hexV a) (hexV b) t = AffineMap.lineMap (hexV c) (hexV d) u := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [hexVInt_cast, t, u, crossingT, crossingU, Rat.cast_div, Rat.cast_intCast]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      field_simp [hd] <;> simp only [crossingDen, chordVector, intDet, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  refine ⟨AffineMap.lineMap (hexV a) (hexV b) t, lineMap_mem_openSegment ℝ _ _ ht, ?_, ?_⟩
  · rw [he]
    exact lineMap_mem_openSegment ℝ _ _ hu
  · have hde : (crossingDen a b c d : ℝ) = planeDet (hexV b - hexV a) (hexV d - hexV c) := by
      simp only [crossingDen, chordVector, intDet, planeDet, hexVInt_cast, Prod.fst_sub, Prod.snd_sub]
      push_cast
      rfl
    rwa [← hde]

@[expose] public def lowerEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := min (f i) (f (i + 1))
@[expose] public def upperEndpoint (f : Fin 6 → Fin 6) (i : Fin 6) : Fin 6 := max (f i) (f (i + 1))

public theorem sorted_endpoints_pair (f : Fin 6 → Fin 6) (i : Fin 6) :
    ({lowerEndpoint f i, upperEndpoint f i} : Set (Fin 6)) = {f i, f (i + 1)} := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pair_comm]

public theorem sorted_endpoints_injective {f : Fin 6 → Fin 6} (hf : Function.Injective f) :
    Function.Injective (fun i => (lowerEndpoint f i, upperEndpoint f i)) := by
  intro i j h
  have he : ({f i, f (i + 1)} : Set (Fin 6)) = {f j, f (j + 1)} := by
    rw [← sorted_endpoints_pair f i, ← sorted_endpoints_pair f j]
    exact congrArg (fun ab : Fin 6 × Fin 6 => ({ab.1, ab.2} : Set (Fin 6))) h
  have hfirst : f i ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  have hsecond : f (i + 1) ∈ ({f j, f (j + 1)} : Set (Fin 6)) := he ▸ (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at hfirst hsecond
  rcases hfirst with hfirst | hfirst
  · exact hf hfirst
  · rcases hsecond with hsecond | hsecond
    · exact ((by decide : ∀ x y : Fin 6, x = y + 1 → x + 1 ≠ y) i j (hf hfirst) (hf hsecond)).elim
    · exact add_right_cancel (hf hsecond)

public theorem hexStoredEdge_iff_sorted {f : Fin 6 → Fin 6} {a b : Fin 6} (hab : a ≤ b) :
    HexStoredEdge f a b ↔ ∃ i, (lowerEndpoint f i, upperEndpoint f i) = (a, b) := by
  constructor
  · rintro ⟨i, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_left hab, max_eq_right hab]⟩
    · exact ⟨i, by simp only [lowerEndpoint, upperEndpoint, h₁, h₂, min_eq_right hab, max_eq_left hab]⟩
  · rintro ⟨i, hi⟩
    have h₁ := congrArg Prod.fst hi
    have h₂ := congrArg Prod.snd hi
    change min (f i) (f (i + 1)) = a at h₁
    change max (f i) (f (i + 1)) = b at h₂
    refine ⟨i, ?_⟩
    rcases le_total (f i) (f (i + 1)) with h | h
    · rw [min_eq_left h] at h₁
      rw [max_eq_right h] at h₂
      exact Or.inl ⟨h₁, h₂⟩
    · rw [min_eq_right h] at h₁
      rw [max_eq_left h] at h₂
      exact Or.inr ⟨h₂, h₁⟩

public theorem sorted_segment_eq (f : Fin 6 → Fin 6) (i : Fin 6) :
    segment ℝ (hexV (lowerEndpoint f i)) (hexV (upperEndpoint f i)) =
      segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
  unfold lowerEndpoint upperEndpoint
  rcases le_total (f i) (f (i + 1)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, segment_symm]

public theorem HexChordsAlternate.ordered {a b c d : Fin 6} (h : HexChordsAlternate a b c d) :
    a < b ∧ c < d := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨h₁.trans h₂, h₂.trans h₃⟩
  · exact ⟨h₂.trans h₃, h₁.trans h₂⟩

/-- An alternating crossing on a disk frontier forces a third stored edge
through the crossing point. All three chords must be diameters. -/
public theorem hex_disk_alternating_requires_three_diameters {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    {a b c d : Fin 6} (halt : HexChordsAlternate a b c d)
    (hab : HexStoredEdge f a b) (hcd : HexStoredEdge f c d) :
    ∃ e g : Fin 6, e < g ∧ HexStoredEdge f e g ∧ (e, g) ≠ (a, b) ∧ (e, g) ≠ (c, d) ∧
      b = a + 3 ∧ d = c + 3 ∧ g = e + 3 := by
  let low := lowerEndpoint f
  let high := upperEndpoint f
  obtain ⟨i, hi⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.1)).1 hab
  obtain ⟨j, hj⟩ := (hexStoredEdge_iff_sorted (le_of_lt halt.ordered.2)).1 hcd
  obtain ⟨p, hp₁, hp₂, hdet⟩ := hex_alternating_chords_cross halt
  change (low i, high i) = (a, b) at hi
  change (low j, high j) = (c, d) at hj
  have hfront' : frontier K = ⋃ k : Fin 6, segment ℝ (hexV (low k)) (hexV (high k)) := by
    simpa only [low, high, sorted_segment_eq] using hfront
  have hia : low i = a := congrArg Prod.fst hi
  have hib : high i = b := congrArg Prod.snd hi
  have hjc : low j = c := congrArg Prod.fst hj
  have hjd : high j = d := congrArg Prod.snd hj
  have hp₁' : p ∈ openSegment ℝ (hexV (low i)) (hexV (high i)) := by
    rwa [hia, hib]
  have hp₂' : p ∈ openSegment ℝ (hexV (low j)) (hexV (high j)) := by
    rwa [hjc, hjd]
  have hdet' : planeDet (hexV (high i) - hexV (low i)) (hexV (high j) - hexV (low j)) ≠ 0 := by
    rwa [hia, hib, hjc, hjd]
  have hthird : ∃ k, k ≠ i ∧ k ≠ j ∧ p ∈ segment ℝ (hexV (low k)) (hexV (high k)) := by
    by_contra hnone
    apply disk_frontier_not_isolated_crossing disk hreg _ _ hfront' i j p hp₁' hp₂' hdet'
    intro k hk
    by_contra! he
    exact hnone ⟨k, he.1, he.2, hk⟩
  obtain ⟨k, hki, hkj, hp₃⟩ := hthird
  have he : low k < high k := by
    change min (f k) (f (k + 1)) < max (f k) (f (k + 1))
    have hn : f k ≠ f (k + 1) := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    rcases lt_or_gt_of_ne hn with hl | hl
    · rwa [min_eq_left hl.le, max_eq_right hl.le]
    · rwa [min_eq_right hl.le, max_eq_left hl.le]
  have hpair₁ : (low k, high k) ≠ (a, b) :=
    fun e => hki (sorted_endpoints_injective hf (e.trans hi.symm))
  have hpair₂ : (low k, high k) ≠ (c, d) :=
    fun e => hkj (sorted_endpoints_injective hf (e.trans hj.symm))
  exact ⟨low k, high k, he, (hexStoredEdge_iff_sorted he.le).2 ⟨k, rfl⟩,
    hpair₁, hpair₂, hex_concurrent_chords_are_diameters halt he hpair₁ hpair₂
      (openSegment_subset_segment _ _ _ hp₁) (openSegment_subset_segment _ _ _ hp₂) hp₃⟩

public theorem sorted_diameter_cases : ∀ a b : Fin 6, a < b → b = a + 3 →
    (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by decide

/-- The only remaining noncyclic frontier pattern for the reference hexagon
has all three diameters among its stored edges. -/
public theorem hex_disk_cyclic_or_three_diameters (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    (∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HexStoredEdge f 0 3 ∧ HexStoredEdge f 1 4 ∧ HexStoredEdge f 2 5) := by
  rcases hex_order_cyclic_or_alternating f with h | ⟨a, b, c, d, halt, hab, hcd⟩
  · exact Or.inl h
  · right
    obtain ⟨e, g, heg, hedge, he₁, he₂, hdiam₁, hdiam₂, hdiam₃⟩ :=
      hex_disk_alternating_requires_three_diameters f.injective disk hreg hfront halt hab hcd
    have hne : (a, b) ≠ (c, d) := by
      intro eq
      have heq : a = c := congrArg Prod.fst eq
      rcases halt with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [heq] at h
    have h₁ := sorted_diameter_cases a b halt.ordered.1 hdiam₁
    have h₂ := sorted_diameter_cases c d halt.ordered.2 hdiam₂
    have h₃ := sorted_diameter_cases e g heg hdiam₃
    clear halt hdiam₁ hdiam₂ hdiam₃
    rcases h₁ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₂ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h₃ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first | exact ⟨by assumption, by assumption, by assumption⟩ | contradiction

public theorem hex_non_diameter_constant : ∀ a b : Fin 6, a ≠ b → b ≠ a + 3 →
    chordC a b ≠ 0 := by decide

public theorem hexV_opposite (i : Fin 6) : hexV (i + 3) = -hexV i := by
  have hInt : ∀ i : Fin 6, hexVInt (i + 3) = -hexVInt i := by decide
  rw [hexVInt_cast, hexVInt_cast, hInt]
  simp

public theorem origin_in_open_diameter (i : Fin 6) :
    (0 : Plane) ∈ openSegment ℝ (hexV i) (hexV (i + 3)) := by
  have h := lineMap_mem_openSegment ℝ (hexV i) (hexV (i + 3))
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 from by norm_num)
  have hz : AffineMap.lineMap (hexV i) (hexV (i + 3)) (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module, hexV_opposite]
    module
  exact hz ▸ h

public theorem diameter_segment_cases (a : Fin 6) :
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 0) (hexV 3) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 1) (hexV 4) ∨
    segment ℝ (hexV a) (hexV (a + 3)) = segment ℝ (hexV 2) (hexV 5) := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (segment_symm ℝ _ _)
  · exact Or.inr (Or.inl (segment_symm ℝ _ _))
  · exact Or.inr (Or.inr (segment_symm ℝ _ _))

/-- When all three diagonals are stored, the reference hexagon frontier agrees
near its center with their three complete supporting lines. -/
public theorem hex_three_diameters_local {K : Set Plane} {f : Fin 6 → Fin 6} (hf : Function.Injective f)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))))
    (h₀ : HexStoredEdge f 0 3) (h₁ : HexStoredEdge f 1 4) (h₂ : HexStoredEdge f 2 5) :
    ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ, q ∈ frontier K ↔
      q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) ∨
      q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) := by
  let E := ⋃ i : {i : Fin 6 // f (i + 1) ≠ f i + 3}, segment ℝ (hexV (f i)) (hexV (f (i + 1)))
  have hE : IsClosed E := isClosed_iUnion_of_finite fun _ => planar_segment_isClosed _ _
  have hzE : (0 : Plane) ∉ E := by
    intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    have hne := hf.ne ((by decide : ∀ i : Fin 6, i ≠ i + 1) k)
    have hconst := point_on_chord_line hk
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hconst
    exact hex_non_diameter_constant _ _ hne k.property (Int.cast_eq_zero.mp hconst)
  have hnear (i : Fin 6) : ∃ δ > 0, ∀ q ∈ Metric.ball (0 : Plane) δ,
      q ∈ segment ℝ (hexV i) (hexV (i + 3)) ↔ q ∈ range (fun t : ℝ => t • (hexV (i + 3) - hexV i)) := by
    have hn : i ≠ i + 3 := (by decide : ∀ i : Fin 6, i ≠ i + 3) i
    simpa only [zero_add] using segment_agrees_with_line_near_interior (hexV_injective.ne hn)
      (origin_in_open_diameter i)
  obtain ⟨r₀, hr₀, hline₀⟩ := hnear 0
  obtain ⟨r₁, hr₁, hline₁⟩ := hnear 1
  obtain ⟨r₂, hr₂, hline₂⟩ := hnear 2
  have hN : Metric.ball (0 : Plane) r₀ ∩ Metric.ball 0 r₁ ∩ Metric.ball 0 r₂ ∩ Eᶜ ∈ 𝓝 (0 : Plane) :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds _ hr₀) (Metric.ball_mem_nhds _ hr₁))
        (Metric.ball_mem_nhds _ hr₂)) (hE.isOpen_compl.mem_nhds hzE)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  obtain ⟨⟨⟨hq₀, hq₁⟩, hq₂⟩, hqE⟩ := hball hq
  have e₀ := hline₀ q hq₀
  have e₁ := hline₁ q hq₁
  have e₂ := hline₂ q hq₂
  change q ∈ segment ℝ (hexV 0) (hexV 3) ↔ q ∈ range (fun t : ℝ => t • (hexV 3 - hexV 0)) at e₀
  change q ∈ segment ℝ (hexV 1) (hexV 4) ↔ q ∈ range (fun t : ℝ => t • (hexV 4 - hexV 1)) at e₁
  change q ∈ segment ℝ (hexV 2) (hexV 5) ↔ q ∈ range (fun t : ℝ => t • (hexV 5 - hexV 2)) at e₂
  rw [hfront, ← e₀, ← e₁, ← e₂]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hd : f (i + 1) = f i + 3 := by
      by_contra hn
      exact hqE (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
    rw [hd] at hi
    rcases diameter_segment_cases (f i) with ho | ho | ho
    · exact Or.inl (ho ▸ hi)
    · exact Or.inr (Or.inl (ho ▸ hi))
    · exact Or.inr (Or.inr (ho ▸ hi))
  · have hmem {a b : Fin 6} (he : HexStoredEdge f a b) (hp : q ∈ segment ℝ (hexV a) (hexV b)) :
        q ∈ ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
      rcases he with ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by rwa [ha, hb]⟩
      · exact mem_iUnion.mpr ⟨i, show q ∈ segment ℝ (hexV (f i)) (hexV (f (i + 1))) by
          rwa [ha, hb, segment_symm]⟩
    rintro (ho | ho | ho)
    · exact hmem h₀ ho
    · exact hmem h₁ ho
    · exact hmem h₂ ho

public theorem range_smul_neg (u : Plane) :
    range (fun t : ℝ => t • (-u)) = range (fun t : ℝ => t • u) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • u = t • (-u); rw [neg_smul, smul_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by change (-t) • (-u) = t • u; rw [neg_smul, smul_neg, neg_neg]⟩

/-- A disk with the vertices of the reference hexagon must use the cyclic
order. The three-diameter pattern is ruled out by the local obstruction. -/
public theorem hex_disk_cyclic (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases hex_disk_cyclic_or_three_diameters f disk hreg hfront with h | ⟨h₀, h₁, h₂⟩
  · exact h
  · exfalso
    obtain ⟨r, hr, hloc⟩ := hex_three_diameters_local f.injective hfront h₀ h₁ h₂
    let u : Plane := (2, 2)
    let v : Plane := (-4, 2)
    have hd : planeDet u v ≠ 0 := by norm_num [planeDet, u, v]
    have h30 : hexV 3 - hexV 0 = -u := by
      rw [show hexV 3 = (-1, -1) from rfl, show hexV 0 = (1, 1) from rfl]
      apply Prod.ext <;> norm_num [u]
    have h41 : hexV 4 - hexV 1 = v := by
      rw [show hexV 4 = (-2, 1) from rfl, show hexV 1 = (2, -1) from rfl]
      apply Prod.ext <;> norm_num [v]
    have h52 : hexV 5 - hexV 2 = u + v := by
      rw [show hexV 5 = (-1, 2) from rfl, show hexV 2 = (1, -2) from rfl]
      apply Prod.ext <;> norm_num [u, v]
    apply disk_frontier_not_three_lines disk hreg u v hd hr
    intro q hq
    rw [← range_smul_neg u, ← h30, ← h52, ← h41]
    exact hloc q hq

public theorem hex_frontier_cyclic_eq {f : Fin 6 → Fin 6}
    (hf : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    (⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) = frontier hexReg := by
  rw [hexReg_boundary, Polygon.boundary]
  simp only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment, hexV_rot]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have h := (hf _ _).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | h
    · exact mem_iUnion.mpr ⟨f i, by rwa [h]⟩
    · exact mem_iUnion.mpr ⟨f (i + 1), by rwa [h, segment_symm]⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, h | h⟩ := (hf i (i + 1)).mpr (Or.inl rfl)
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2]⟩
    · exact mem_iUnion.mpr ⟨j, by rwa [h.1, h.2, segment_symm]⟩

/-- A normalized hexagon disk with the stored polygon boundary is the
reference convex region. -/
public theorem hex_reference_region_of_frontier (f : Equiv.Perm (Fin 6)) {K : Set Plane}
    (disk : Nonempty (K ≃ₜ ↥(windowBox 1))) (hreg : closure (_root_.interior K) = K)
    (hcompact : IsCompact K)
    (hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (f i)) (hexV (f (i + 1)))) :
    K = hexReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    hexReg_closed hexReg_convex ⟨0, hexReg_zero_mem_interior⟩ hexReg_bounded hexReg_closure_interior
    (hfront.trans (hex_frontier_cyclic_eq (hex_disk_cyclic f disk hreg hfront)))

public theorem hexReg_eq_convexHull : hexReg = convexHull ℝ (range hexV) := by
  let C := convexHull ℝ (range hexV)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hvertices : range hexV ⊆ hexReg := by
    rintro _ ⟨i, rfl⟩
    exact hexV_mem i
  have hface : frontier hexReg ⊆ C := by
    intro p hp
    rw [hexReg_boundary, Polygon.boundary] at hp
    obtain ⟨i, hp⟩ := mem_iUnion.mp hp
    apply hC.segment_subset (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self (finRotate 6 i)))
    simpa only [Polygon.edgeSet, hexPoly, affineSegment_eq_segment] using hp
  have hextreme : hexReg.extremePoints ℝ ⊆ frontier hexReg := by
    intro p hp
    exact ⟨subset_closure (extremePoints_subset hp), fun hi =>
      disjoint_left.mp (disjoint_interior_extremePoints _) hi hp⟩
  have hK : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
  have hclosedC : IsClosed C := ((finite_range hexV).isCompact_convexHull ℝ).isClosed
  refine Subset.antisymm ?_ (convexHull_min hvertices hexReg_convex)
  rw [← closure_convexHull_extremePoints hK hexReg_convex]
  exact closure_minimal (convexHull_min (hextreme.trans hface) hC) hclosedC

/-- The region and full sides of a hexagon tile in any chart matching its
vertices are the image of the reference hexagon and its full sides. -/
public theorem normalized_hexagon (t : Tile) (hn : t.sideCount = 6)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range hexV) :
    t.region = F '' hexReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 6 at hn
  subst n
  change range p = F '' range hexV at hV
  change region = F '' hexReg ∧ range (p.edgeSet ℝ) = range (fun j => F '' hexPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 6) : ∃ j, F (hexV j) = p i := by
    have hi : p i ∈ F '' range hexV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hfinj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (hexV k)) hij).trans (hf j)))
  let perm := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hnorm (i : Fin 6) : F.symm (p i) = hexV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 6) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (hexV (f i)) (hexV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnorm i) (hnorm (i + 1))
  have hfront : frontier K = ⋃ i : Fin 6, segment ℝ (hexV (perm i)) (hexV (perm (i + 1))) := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 6 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hK := hex_reference_region_of_frontier perm hKdisk hKreg (hcompact.image e.symm.continuous) hfront
  have hcycle : ∀ a b : Fin 6, HexStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a :=
    hex_disk_cyclic perm hKdisk hKreg hfront
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 6) : hexPoly.edgeSet ℝ i = segment ℝ (hexV i) (hexV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_six, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have ho := (hcycle (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rcases ho with ho | ho
      · exact ⟨f i, by rw [hmap, hstandard, ho]⟩
      · exact ⟨f (i + 1), by rw [hmap, hstandard, ho, segment_symm]⟩
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hcycle j (j + 1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = hexPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with hi | hi
      · rw [hi.1, hi.2]
      · rw [hi.1, hi.2, segment_symm]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

public theorem regularGrid_six_tile_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 6 = 1}) :
    (T.tile i).region = hexSimilarity c s hs '' hexReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => hexSimilarity c s hs '' hexPoly.edgeSet ℝ j) :=
  normalized_hexagon (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (hex_vertices_image hs hv)

public theorem regularGrid_six_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  have hregion := (regularGrid_six_tile_chart h i hs₀ hv).1
  rw [hregion, hexReg_eq_convexHull, hex_vertices_image hs₀ hv]
  exact (hexSimilarity c s hs₀).toAffineMap.image_convexHull _

public theorem regularGrid_six_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 6) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_six_region_eq_convexHull h)

#print axioms hex_concurrent_chords_are_diameters
#print axioms hex_alternating_chords_cross
#print axioms hex_disk_alternating_requires_three_diameters
#print axioms hex_disk_cyclic_or_three_diameters
#print axioms hex_three_diameters_local
#print axioms hex_reference_region_of_frontier
#print axioms regularGrid_six_uniformTileBounds

end MO407222

end MO407222_HexOrder

/-! ## MO407222_RegularPeriods -/

section MO407222_RegularPeriods

/-! Common results for period lattices obtained from complex charts. -/

open Set OMA.S_mo_407222

namespace MO407222

@[expose] public def tileComplexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

public theorem image_tileComplexVertices (t : Tile) :
    Complex.equivRealProd '' tileComplexVertices t = range t.polygon := by
  rw [tileComplexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

@[expose] public def rootChartVertices (n : ℕ) (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ n = 1}

public theorem rootChartVertices_rotate (n : ℕ) (hn : n ≠ 0) (c s w : ℂ) (hw : w ^ n = 1) :
    rootChartVertices n c (s * w) = rootChartVertices n c s := by
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hw
    exact zero_ne_one hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ n = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ n = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ n = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

/-- Two chart edges with the same endpoints either have equal center and
initial vertex offset or are half-turned about the common edge midpoint. -/
public theorem complex_chart_edge_center {c d u v ζ : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hζ : ζ ≠ 1)
    (hseg : segment ℝ (Complex.equivRealProd (c + u)) (Complex.equivRealProd (c + u * ζ)) =
      segment ℝ (Complex.equivRealProd (d + v)) (Complex.equivRealProd (d + v * ζ))) :
    (d = c ∧ v = u) ∨ (d = c + u + u * ζ ∧ v = -u) := by
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * ζ) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (ζ - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr hζ)) hm
  rcases segment_endpoints (hn c u hu) (hn d v hv) hseg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v - u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inl ⟨by linear_combination he₁ - huv, huv⟩
  · have he₁ := Complex.equivRealProd.injective h₁
    have he₂ := Complex.equivRealProd.injective h₂
    have hm : (v + u) * (ζ - 1) = 0 := by linear_combination he₂ - he₁
    have huv : v = -u :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ))
    exact Or.inr ⟨by linear_combination he₁ - huv, huv⟩

/-- The subgroup of translations preserving a predicate on chart centers. -/
@[expose] public def centerTranslationGroup (P : ℂ → Prop) : AddSubgroup ℂ where
  carrier := { w | ∀ c, P (c + w) ↔ P c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

public theorem centerTranslationGroup_mem {P : ℂ → Prop} (w : ℂ)
    (hplus : ∀ c, P c → P (c + w)) (hminus : ∀ c, P c → P (c + -w)) :
    w ∈ centerTranslationGroup P := by
  intro c
  refine ⟨fun h => ?_, hplus c⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using hminus (c + w) h

/-- A bounded chart region and its lattice translates give all the periods
once the translates occur as tiles and their charts cover the plane. -/
public theorem period_lattice_of_complex_chart (T : PlaneTiling) (Lc : AddSubgroup ℂ)
    (R : ℂ → Set Plane) (c : ℂ)
    (hshift : ∀ d w : ℂ, R (d + w) = (fun p => Complex.equivRealProd w + p) '' R d)
    (hreal : ∀ w ∈ Lc, ∃ i, (T.tile i).region = R (c + w))
    (hcover : ∀ d : ℂ, ∀ p : Plane, ∃ w ∈ Lc, p ∈ R (d + w))
    (hbdd : Bornology.IsBounded (R 0)) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨z, hz, hpz⟩ := hcover c p
    obtain ⟨j', hj'⟩ := hreal z hz
    have hp' : p ∈ (T.tile j').region := hj'.symm ▸ hpz
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem hz hw)
    refine ⟨k, ?_⟩
    rw [hjj', hk, hj', ← add_assoc, hshift]
    rfl
  · obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨r, fun p => ?_⟩
    obtain ⟨w, hw, hp⟩ := hcover 0 p
    refine ⟨toPlane w, AddSubgroup.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [hshift] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hdist : dist q (0 : Plane) ≤ r := hr hq
    change dist (Complex.equivRealProd w + q) (Complex.equivRealProd w) ≤ r
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

end MO407222

end MO407222_RegularPeriods

/-! ## MO407222_HexPeriods -/

section MO407222_HexPeriods

/-! The period lattice of an arbitrary regular hexagonal tiling. -/

open Set OMA.S_mo_407222

namespace MO407222

open HexTile

public theorem hex_side_pow (k : Fin 6) :
    hexRoot ^ (k + 1 : Fin 6).val = hexRoot ^ k.val * hexRoot := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change hexRoot ^ 0 = hexRoot ^ 5 * hexRoot
    rw [← pow_succ, hexRoot_primitive.pow_eq_one, pow_zero]

public theorem hexChart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 6) :
    hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * hexRoot ^ k.val))
        (Complex.equivRealProd (c + (s * hexRoot ^ k.val) * hexRoot)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_six]
  change (hexSimilarity c s hs).toAffineMap '' segment ℝ (hexV k) (hexV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (hexSimilarity c s hs (hexV k)) (hexSimilarity c s hs (hexV (k + 1))) = _
  simp only [hexSimilarity_apply, hexV_toComplex, hex_side_pow, mul_assoc]

public theorem hex_across_chart {T : PlaneTiling} (h : T.regularGrid 6)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : tileComplexVertices (T.tile i) = rootChartVertices 6 c s)
    (k : Fin 6) :
    ∃ j : T.Cell, j ≠ i ∧ tileComplexVertices (T.tile j) =
        rootChartVertices 6 (c + s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot) s := by
  let F := hexSimilarity c s hs
  have hf := (regularGrid_six_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' hexPoly.edgeSet ℝ k := by
    have he : (F '' hexPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := hexSimilarity d t ht₀
  have hg := (regularGrid_six_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' hexPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' hexPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : hexSimilarity c s hs '' hexPoly.edgeSet ℝ k =
      hexSimilarity d t ht₀ '' hexPoly.edgeSet ℝ l := ha.symm.trans (hab.trans hl.symm)
  rw [hexChart_edge_segment, hexChart_edge_segment] at hseg
  let u := s * hexRoot ^ k.val
  let v := t * hexRoot ^ l.val
  have hroot₀ : hexRoot ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num [hexRoot] at hreal
  have hroot₁ : hexRoot ≠ 1 := by
    intro hone
    have hreal := congrArg Complex.re hone
    norm_num [hexRoot] at hreal
  have hpow (m : ℕ) : (hexRoot ^ m) ^ 6 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, hexRoot_primitive.pow_eq_one, one_pow]
  have hrotU : rootChartVertices 6 c u = rootChartVertices 6 c s :=
    rootChartVertices_rotate 6 (by decide) c s _ (hpow _)
  have hrotV : rootChartVertices 6 d v = rootChartVertices 6 d t :=
    rootChartVertices_rotate 6 (by decide) d t _ (hpow _)
  have hcenters := complex_chart_edge_center
    (mul_ne_zero hs (pow_ne_zero k.val hroot₀)) (mul_ne_zero ht₀ (pow_ne_zero l.val hroot₀)) hroot₁ hseg
  change (d = c ∧ v = u) ∨ (d = c + u + u * hexRoot ∧ v = -u) at hcenters
  change tileComplexVertices (T.tile j) = rootChartVertices 6 d t at hvj
  refine ⟨j, hji, ?_⟩
  change tileComplexVertices (T.tile j) = rootChartVertices 6 (c + u + u * hexRoot) s
  rcases hcenters with ⟨hdc, hvu⟩ | ⟨hdc, hvu⟩
  · have heq : tileComplexVertices (T.tile j) = tileComplexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, hvu, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_six_region_eq_convexHull h j, regularGrid_six_region_eq_convexHull h i,
      ← image_tileComplexVertices, ← image_tileComplexVertices, heq]
  · rw [hvj, ← hrotV, hvu, show -u = u * (-1) by ring,
      rootChartVertices_rotate 6 (by decide) _ _ _ (by norm_num), hdc]
    exact rootChartVertices_rotate 6 (by decide) _ _ _ (hpow _)

@[expose] public def HasHexAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, tileComplexVertices (T.tile i) = rootChartVertices 6 c s

@[expose] public noncomputable def hexSideOffset (s : ℂ) (k : Fin 6) : ℂ :=
  s * hexRoot ^ k.val + (s * hexRoot ^ k.val) * hexRoot

public theorem hex_center_step {T : PlaneTiling} (h : T.regularGrid 6)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasHexAt T s c) (k : Fin 6) :
    HasHexAt T s (c + hexSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := hex_across_chart h i hs hi k
  exact ⟨j, by simpa only [hexSideOffset, add_assoc] using hj⟩

public theorem hex_offsets (s : ℂ) :
    hexSideOffset s 0 = s * (1 + hexRoot) ∧ hexSideOffset s 3 = -(s * (1 + hexRoot)) ∧
      hexSideOffset s 5 = s * (2 - hexRoot) ∧ hexSideOffset s 2 = -(s * (2 - hexRoot)) := by
  have h₄ : hexRoot ^ 4 = -hexRoot := by rw [pow_succ, hexRoot_cube, neg_one_mul]
  have h₅ : hexRoot ^ 5 = 1 - hexRoot := by
    rw [pow_succ, h₄, neg_mul, ← pow_two, hexRoot_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * hexRoot ^ 0 + (s * hexRoot ^ 0) * hexRoot = _
    rw [pow_zero]
    ring
  · change s * hexRoot ^ 3 + (s * hexRoot ^ 3) * hexRoot = _
    rw [hexRoot_cube]
    ring
  · change s * hexRoot ^ 5 + (s * hexRoot ^ 5) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_primitive.pow_eq_one, h₅]
    ring
  · change s * hexRoot ^ 2 + (s * hexRoot ^ 2) * hexRoot = _
    rw [mul_assoc s, ← pow_succ, hexRoot_cube, hexRoot_sq]
    ring

public theorem hex_period_generators {T : PlaneTiling} (h : T.regularGrid 6) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + hexRoot) ∈ centerTranslationGroup (HasHexAt T s) ∧
      s * (2 - hexRoot) ∈ centerTranslationGroup (HasHexAt T s) := by
  obtain ⟨h₀, h₃, h₅, h₂⟩ := hex_offsets s
  have hgen (w : ℂ) (i j : Fin 6) (hi : hexSideOffset s i = w)
      (hj : hexSideOffset s j = -w) : w ∈ centerTranslationGroup (HasHexAt T s) :=
    centerTranslationGroup_mem w
      (fun _ hc => by simpa only [hi] using hex_center_step h hs hc i)
      (fun _ hc => by simpa only [hj] using hex_center_step h hs hc j)
  exact ⟨hgen _ 0 3 h₀ h₃, hgen _ 5 2 h₅ h₂⟩

public theorem hexChart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) :
    hexSimilarity (c + w) s hs '' hexReg =
      (fun p => Complex.equivRealProd w + p) '' (hexSimilarity c s hs '' hexReg) := by
  rw [image_image]
  have he (p : Plane) :
      hexSimilarity (c + w) s hs p = Complex.equivRealProd w + hexSimilarity c s hs p := by
    simp only [hexSimilarity_apply]
    change Complex.equivRealProd (c + w + s * hexToComplex p) =
      Complex.equivRealProd (w + (c + s * hexToComplex p))
    congr 1
    abel
  simp only [he]

/-- Every regular hexagonal tiling has a period lattice with bounded
covering radius. -/
public theorem regularGrid_six_period_lattice {T : PlaneTiling} (h : T.regularGrid 6) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hverts⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let L := AddSubgroup.zmultiples (s * (1 + hexRoot)) ⊔
    AddSubgroup.zmultiples (s * (2 - hexRoot))
  have hL : L ≤ centerTranslationGroup (HasHexAt T s) := by
    obtain ⟨ha, hb⟩ := hex_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  let R (d : ℂ) := hexSimilarity d s hs₀ '' hexReg
  apply period_lattice_of_complex_chart T L R c (fun d w => hexChart_translate d s hs₀ w)
  · intro w hw
    have hh := hL hw
    change ∀ d, HasHexAt T s (d + w) ↔ HasHexAt T s d at hh
    obtain ⟨j, hj⟩ := (hh c).mpr ⟨i, hverts⟩
    exact ⟨j, (regularGrid_six_tile_chart h j hs₀ hj).1⟩
  · intro d p
    obtain ⟨u, hu⟩ := hex_chart_covers d s hs₀ p
    refine ⟨s * hexToComplex (Tiling.hexShift u), ?_, hu⟩
    have he : s * hexToComplex (Tiling.hexShift u) =
        u.1 • (s * (1 + hexRoot)) + u.2 • (s * (2 - hexRoot)) := by
      rw [hex_shift_toComplex, ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2,
        ← Int.cast_smul_eq_zsmul ℂ u.1, ← Int.cast_smul_eq_zsmul ℂ u.2]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  · have hcompact : IsCompact hexReg := Metric.isCompact_of_isClosed_isBounded hexReg_closed hexReg_bounded
    exact (hcompact.image (hexSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded

/-- The spatial mean exists for every regular hexagonal grid and both sampling laws. -/
public theorem regularGrid_six_hasMean {T : PlaneTiling} (h : T.regularGrid 6)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_six_period_lattice h
  obtain ⟨U⟩ := regularGrid_six_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

#print axioms regularGrid_six_hasMean

end MO407222

end MO407222_HexPeriods

/-! ## MO407222_TriangleGrid -/

section MO407222_TriangleGrid

/-! Adjacent regions in a regular triangular tiling. -/

open Set OMA.S_mo_407222

namespace MO407222

public theorem normSq_planeDiff (x y : Plane) :
    Complex.normSq (Complex.equivRealProdLm.symm x - Complex.equivRealProdLm.symm y) =
      planeDistSq x y := normSq_cartesian_sub x y

public theorem normSq_sub_cubeRoots {u v : ℂ} (hu : u ^ 3 = 1) (hv : v ^ 3 = 1)
    (hne : u ≠ v) : Complex.normSq (u - v) = 3 := by
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  let w := u / v
  have hw : w ^ 3 = 1 := by simp [w, div_pow, hu, hv]
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hw₁ : w ≠ 1 := fun h => hne ((div_eq_iff hv₀).mp h |>.trans (one_mul _))
  have hsum : w ^ 2 + w + 1 = 0 := by
    have hm : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hw₁)
  have hconj : starRingEnd ℂ w = w ^ 2 := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw (by decide))]
    apply mul_left_cancel₀ hw₀
    rw [mul_inv_cancel₀ hw₀, ← pow_succ', hw]
  have hre : (w + starRingEnd ℂ w + 1).re = 0 := by
    rw [hconj, add_comm w, hsum, Complex.zero_re]
  simp only [Complex.add_re, Complex.conj_re, Complex.one_re] at hre
  have hnorm : Complex.normSq (w - 1) = 3 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq w,
      Complex.norm_eq_one_of_pow_eq_one hw (by decide)]
    simp only [map_one, mul_one]
    linarith
  rw [show u - v = (w - 1) * v by
    rw [sub_mul, one_mul, div_mul_cancel₀ u hv₀]]
  rw [Complex.normSq_mul, hnorm, Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hv (by decide)]
  norm_num

/-- Every edge-length squared is (3 r^2), with one common radius (r). -/
public theorem regularGrid_three_equidistant {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : T.Cell) (a b : Fin (T.tile i).sideCount), a ≠ b →
      planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) = d := by
  obtain ⟨_, r, hr, htiles⟩ := h
  refine ⟨3 * r ^ 2, by positivity, ?_⟩
  intro i a b hab
  obtain ⟨c, s, hs, hvs⟩ := htiles i
  obtain ⟨u, hu, hua⟩ := hvs ▸ mem_range_self a
  obtain ⟨v, hv, hvb⟩ := hvs ▸ mem_range_self b
  have huv : u ≠ v := by
    intro e
    have hvv := hua.symm.trans ((congrArg (fun z : ℂ => c + s * z) e).trans hvb)
    exact hab ((T.tile i).distinctCorners (Complex.equivRealProd.symm.injective hvv))
  change u ^ 3 = 1 at hu
  change v ^ 3 = 1 at hv
  change c + s * u = Complex.equivRealProdLm.symm ((T.tile i).polygon a) at hua
  change c + s * v = Complex.equivRealProdLm.symm ((T.tile i).polygon b) at hvb
  calc
    planeDistSq ((T.tile i).polygon a) ((T.tile i).polygon b) =
        Complex.normSq
          (Complex.equivRealProdLm.symm ((T.tile i).polygon a) -
            Complex.equivRealProdLm.symm ((T.tile i).polygon b)) := (normSq_planeDiff _ _).symm
    _ = Complex.normSq (s * (u - v)) := by
      rw [← hua, ← hvb]
      congr 1
      ring
    _ = 3 * r ^ 2 := by
      rw [Complex.normSq_mul, normSq_sub_cubeRoots hu hv huv, Complex.normSq_eq_norm_sq, hs, mul_comm]

/-- The two possible third vertices of an equilateral triangle with base `a,b`
are interchanged by the half-turn about the base midpoint. -/
public theorem tip_eq_or_eq_halfTurn {a b p q : Plane} (hab : a ≠ b)
    (hp₁ : planeDistSq p a = planeDistSq b a)
    (hp₂ : planeDistSq p b = planeDistSq b a)
    (hq₁ : planeDistSq q a = planeDistSq b a)
    (hq₂ : planeDistSq q b = planeDistSq b a) : q = p ∨ q = a + b - p := by
  let f := Complex.equivRealProdLm.symm
  have hd (x y : Plane) : Complex.normSq (f x - f y) = planeDistSq x y :=
    normSq_planeDiff x y
  let d := f b - f a
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr (f.injective.ne hab.symm)
  have hds : Complex.normSq d ≠ 0 := fun h => hd₀ (Complex.normSq_eq_zero.mp h)
  let x := (f p - f a) / d
  let y := (f q - f a) / d
  have hscale (z : Plane) : ((f z - f a) / d - 1) * d = f z - f b := by
    rw [sub_mul, div_mul_cancel₀ _ hd₀, one_mul]
    dsimp [d]
    abel
  have hn₁ (z : Plane) (hz : planeDistSq z a = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d) = 1 := by
    rw [Complex.normSq_div, hd, show Complex.normSq d = planeDistSq b a from hd b a, ← hz]
    exact div_self (hz.symm ▸ (show planeDistSq b a ≠ 0 from (hd b a) ▸ hds))
  have hn₂ (z : Plane) (hz : planeDistSq z b = planeDistSq b a) :
      Complex.normSq ((f z - f a) / d - 1) = 1 := by
    apply mul_right_cancel₀ hds
    rw [← Complex.normSq_mul, hscale, hd, one_mul, hz, ← hd b a]
  have hre (z : ℂ) (h₁ : Complex.normSq z = 1) (h₂ : Complex.normSq (z - 1) = 1) :
      z.re = 1 / 2 := by
    rw [Complex.normSq_sub, h₁] at h₂
    simp only [map_one, mul_one] at h₂
    linarith
  have hx := hre x (hn₁ p hp₁) (hn₂ p hp₂)
  have hy := hre y (hn₁ q hq₁) (hn₂ q hq₂)
  have him : y.im ^ 2 = x.im ^ 2 := by
    have hxn := hn₁ p hp₁
    have hyn := hn₁ q hq₁
    change Complex.normSq x = 1 at hxn
    change Complex.normSq y = 1 at hyn
    rw [Complex.normSq_apply, hx] at hxn
    rw [Complex.normSq_apply, hy] at hyn
    nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ him with hsame | hneg
  · left
    apply f.injective
    have he : y = x := Complex.ext (hy.trans hx.symm) hsame
    change (f q - f a) / d = (f p - f a) / d at he
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (f p - f a) / d * d at hm
    rw [div_mul_cancel₀ _ hd₀, div_mul_cancel₀ _ hd₀] at hm
    exact sub_left_inj.mp hm
  · right
    apply f.injective
    have he : y = 1 - x := Complex.ext (by simp only [Complex.sub_re, Complex.one_re, hx, hy]; norm_num)
      (by simp only [Complex.sub_im, Complex.one_im, zero_sub, hneg])
    have hm := congrArg (fun z : ℂ => z * d) he
    change (f q - f a) / d * d = (1 - (f p - f a) / d) * d at hm
    rw [div_mul_cancel₀ _ hd₀, sub_mul, one_mul, div_mul_cancel₀ _ hd₀] at hm
    rw [map_sub, map_add]
    dsimp [d] at hm
    linear_combination hm

public theorem triangle_edge_data (t : Tile) (ht : t.sideCount = 3)
    (a : Fin t.sideCount) :
    let b := finRotate t.sideCount a
    let c := finRotate t.sideCount b
    a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      range t.polygon = insert (t.polygon c) {t.polygon a, t.polygon b} := by
  obtain ⟨n, hn, p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at ht
  subst n
  let b := finRotate 3 a
  let c := finRotate 3 b
  have hne : ∀ i : Fin 3, i ≠ finRotate 3 i ∧
      finRotate 3 (finRotate 3 i) ≠ i ∧ finRotate 3 (finRotate 3 i) ≠ finRotate 3 i := by decide
  refine ⟨(hne a).1, (hne a).2.1, (hne a).2.2, ?_⟩
  have hidx : ∀ i j : Fin 3, j = i ∨ j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) := by
    decide
  change range p = insert (p c) {p a, p b}
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases hidx a j with h | h | h
    · exact Or.inr (Or.inl (congrArg p h))
    · exact Or.inr (Or.inr (congrArg p h))
    · exact Or.inl (congrArg p h)
  · rintro (rfl | rfl | rfl)
    exacts [⟨c, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩]

/-- Half-turn about the midpoint of two points of the Cartesian plane. -/
@[expose] public noncomputable def halfTurn (a b : Plane) : Plane ≃ᵃ[ℝ] Plane :=
  AffineEquiv.pointReflection ℝ ((1 / 2 : ℝ) • (a + b))

public theorem halfTurn_apply (a b x : Plane) : halfTurn a b x = a + b - x := by
  rw [halfTurn, AffineEquiv.pointReflection_apply]
  change (1 / 2 : ℝ) • (a + b) - x + (1 / 2 : ℝ) • (a + b) = _
  rw [sub_add_eq_add_sub, ← add_smul]
  norm_num

/-- The tile across a stored edge of an equilateral triangle has its reflected
vertex set and region. This follows from the common edge length and disjoint interiors. -/
public theorem regularGrid_three_across_edge {T : PlaneTiling} (h : T.regularGrid 3)
    (i : T.Cell) (a : Fin (T.tile i).sideCount) :
    let A := (T.tile i).polygon a
    let B := (T.tile i).polygon (finRotate _ a)
    ∃ j : T.Cell, j ≠ i ∧
      range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon ∧
      (T.tile j).region = halfTurn A B '' (T.tile i).region := by
  obtain ⟨j, x, hji, hedge⟩ := h.1 i a
  have hi := regularGrid_sideCount (by decide) h i
  have hj := regularGrid_sideCount (by decide) h j
  let b := finRotate (T.tile i).sideCount a
  let c := finRotate (T.tile i).sideCount b
  let y := finRotate (T.tile j).sideCount x
  let z := finRotate (T.tile j).sideCount y
  let A := (T.tile i).polygon a
  let B := (T.tile i).polygon b
  let P := (T.tile i).polygon c
  let X := (T.tile j).polygon x
  let Y := (T.tile j).polygon y
  let Q := (T.tile j).polygon z
  obtain ⟨hab, hca, hcb, hv₁⟩ := triangle_edge_data (T.tile i) hi a
  obtain ⟨hxy, hzx, hzy, hv₂⟩ := triangle_edge_data (T.tile j) hj x
  change range (T.tile i).polygon = insert P {A, B} at hv₁
  change range (T.tile j).polygon = insert Q {X, Y} at hv₂
  have hAB : A ≠ B := (T.tile i).distinctCorners.ne hab
  have hXY : X ≠ Y := (T.tile j).distinctCorners.ne hxy
  have hsegment : segment ℝ A B = segment ℝ X Y := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hedge
  have hpair : ({X, Y} : Set Plane) = {A, B} := by
    rw [← extremePoints_segment_pair hXY, ← extremePoints_segment_pair hAB, hsegment]
  obtain ⟨d, _, hdist⟩ := regularGrid_three_equidistant h
  have hbase : planeDistSq B A = d := hdist i b a hab.symm
  have hdistQ (U : Plane) (hU : U ∈ ({A, B} : Set Plane)) : planeDistSq Q U = d := by
    rw [← hpair, mem_insert_iff, mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact hdist j z x hzx
    · exact hdist j z y hzy
  have htip := tip_eq_or_eq_halfTurn hAB
    ((hdist i c a hca).trans hbase.symm) ((hdist i c b hcb).trans hbase.symm)
    ((hdistQ A (by simp)).trans hbase.symm) ((hdistQ B (by simp)).trans hbase.symm)
  have htip' : Q = A + B - P := by
    rcases htip with hsame | hturn
    · exfalso
      apply hji
      apply region_injective T
      change (T.tile j).region = (T.tile i).region
      change Q = P at hsame
      rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i,
        hv₂, hv₁, hpair, hsame]
    · exact hturn
  have hreflect : range (T.tile j).polygon = halfTurn A B '' range (T.tile i).polygon := by
    rw [hv₂, hv₁, hpair, image_insert_eq, image_pair]
    have hA : halfTurn A B A = B := by rw [halfTurn_apply]; abel
    have hB : halfTurn A B B = A := by rw [halfTurn_apply]; abel
    rw [hA, hB, halfTurn_apply, htip', pair_comm]
  refine ⟨j, hji, hreflect, ?_⟩
  rw [regularGrid_three_region_eq_convexHull h j, regularGrid_three_region_eq_convexHull h i]
  change convexHull ℝ (range (T.tile j).polygon) =
    (halfTurn A B).toAffineMap '' convexHull ℝ (range (T.tile i).polygon)
  exact (congrArg (convexHull ℝ) hreflect).trans
    ((halfTurn A B).toAffineMap.image_convexHull _).symm

public theorem triangle_edge_indices (t : Tile) (hn : t.sideCount = 3)
    {a b : Fin t.sideCount} (hab : a ≠ b) :
    finRotate t.sideCount a = b ∨ finRotate t.sideCount b = a := by
  obtain ⟨n, hn', p, hd, hg, region, disk, reg, front⟩ := t
  change n = 3 at hn
  subst n
  exact (by decide : ∀ a b : Fin 3, a ≠ b → finRotate 3 a = b ∨ finRotate 3 b = a) a b hab

@[expose] public def HasVertexSet (T : PlaneTiling) (S : Set Plane) : Prop :=
  ∃ i, range (T.tile i).polygon = S

public theorem hasVertexSet_halfTurn {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HasVertexSet T (halfTurn a b '' S) := by
  obtain ⟨i, hi⟩ := hS
  rw [← hi] at ha hb ⊢
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hne : a' ≠ b' := fun e => hab (congrArg (T.tile i).polygon e)
  rcases triangle_edge_indices (T.tile i) (regularGrid_sideCount (by decide) h i) hne with
    he | he
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i a'
    simp only [he] at hj
    exact ⟨j, hj⟩
  · obtain ⟨j, _, hj, _⟩ := regularGrid_three_across_edge h i b'
    simp only [he] at hj
    have hsym (x y : Plane) : (halfTurn x y : Plane → Plane) = halfTurn y x := by
      funext p
      simp only [halfTurn_apply, add_comm x y]
    exact ⟨j, (congrArg (fun f : Plane → Plane => f '' range (T.tile i).polygon)
      (hsym _ _)) ▸ hj⟩

@[expose] public def translateVertices (v : Plane) (S : Set Plane) : Set Plane :=
  (fun p => v + p) '' S

@[simp] public theorem translateVertices_zero (S : Set Plane) :
    translateVertices 0 S = S := by
  simp [translateVertices]

public theorem translateVertices_add (v w : Plane) (S : Set Plane) :
    translateVertices (v + w) S = translateVertices v (translateVertices w S) := by
  simp only [translateVertices, image_image, add_assoc]

public theorem hasVertexSet_sub_of_three {T : PlaneTiling} (h : T.regularGrid 3) {S : Set Plane}
    (hS : HasVertexSet T S) {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : HasVertexSet T (translateVertices (b - c) S) := by
  let f := halfTurn a b
  have hfirst := hasVertexSet_halfTurn h hS ha hb hab
  have hsecond := hasVertexSet_halfTurn h hfirst (mem_image_of_mem f ha) (mem_image_of_mem f hc)
    (f.injective.ne hac)
  have himage : halfTurn (f a) (f c) '' (f '' S) = translateVertices (b - c) S := by
    rw [image_image, translateVertices]
    have heq (p : Plane) : halfTurn (f a) (f c) (f p) = b - c + p := by
      simp only [f, halfTurn_apply]
      abel
    simp only [heq]
  exact himage ▸ hsecond

/-- Translations preserving the realizability of every translate of a vertex set. -/
@[expose] public def vertexSetTranslationGroup (T : PlaneTiling) (S : Set Plane) : AddSubgroup Plane where
  carrier := { w | ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
    HasVertexSet T (translateVertices q S) }
  zero_mem' := by simp
  add_mem' {v w} hv hw q := by
    rw [add_assoc]
    exact (hv (w + q)).trans (hw q)
  neg_mem' {v} hv q := by
    have hh := (hv (-v + q)).symm
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hh

public theorem sub_mem_vertexSetTranslationGroup {T : PlaneTiling} (h : T.regularGrid 3)
    {S : Set Plane} {a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) : b - c ∈ vertexSetTranslationGroup T S := by
  have hstep (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((b - c) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hb) (mem_image_of_mem (q + ·) hc)
      (fun e => hab (add_left_cancel e)) (fun e => hac (add_left_cancel e))
    rw [show q + b - (q + c) = b - c by abel] at hh
    rwa [translateVertices_add]
  have hback (q : Plane) (hq : HasVertexSet T (translateVertices q S)) :
      HasVertexSet T (translateVertices ((c - b) + q) S) := by
    have hh := hasVertexSet_sub_of_three h hq
      (mem_image_of_mem (q + ·) ha) (mem_image_of_mem (q + ·) hc) (mem_image_of_mem (q + ·) hb)
      (fun e => hac (add_left_cancel e)) (fun e => hab (add_left_cancel e))
    rw [show q + c - (q + b) = c - b by abel] at hh
    rwa [translateVertices_add]
  intro q
  refine ⟨fun hq => ?_, hstep q⟩
  have hh := hback ((b - c) + q) hq
  rwa [show (c - b) + ((b - c) + q) = q by abel] at hh

public theorem triangle_coordinates {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) : ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a) := by
  let B : AffineBasis (Fin 3) ℝ Plane :=
    ⟨![a, b, c], hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  let s := B.coord 1 x
  let t := B.coord 2 x
  have hsum := B.sum_coord_apply_eq_one x
  have hrep := B.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_three] at hsum hrep
  change B.coord 0 x + s + t = 1 at hsum
  change B.coord 0 x • a + s • b + t • c = x at hrep
  have ha : a = B.coord 0 x • a + (s • a + t • a) := by
    rw [← add_smul, ← add_smul, ← add_assoc, hsum, one_smul]
  have ha' : a - (s • a + t • a) = B.coord 0 x • a := sub_eq_of_eq_add ha
  refine ⟨s, t, ?_⟩
  calc
    x = B.coord 0 x • a + s • b + t • c := hrep.symm
    _ = (a - (s • a + t • a)) + s • b + t • c := by rw [ha']
    _ = a + s • (b - a) + t • (c - a) := by rw [smul_sub, smul_sub]; abel

public theorem combination_mem_triangle (a b c : Plane) (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r + s + t = 1) :
    r • a + s • b + t • c ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  refine mem_convexHull_of_exists_fintype ![r, s, t] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]
    exact h
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]

public theorem mem_triangle_mesh {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (x : Plane) :
    ∃ m n : ℤ, let v := m • (b - a) + n • (c - a)
      x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
      x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c}) := by
  obtain ⟨s, t, hx⟩ := triangle_coordinates hind x
  let v := ⌊s⌋ • (b - a) + ⌊t⌋ • (c - a)
  let α := Int.fract s
  let β := Int.fract t
  have hα : 0 ≤ α := Int.fract_nonneg s
  have hβ : 0 ≤ β := Int.fract_nonneg t
  have hα' : α ≤ 1 := (Int.fract_lt_one s).le
  have hβ' : β ≤ 1 := (Int.fract_lt_one t).le
  have hx' : x = (v + a) + α • (b - a) + β • (c - a) := by
    conv_lhs => rw [hx]
    change a + s • (b - a) + t • (c - a) =
      (⌊s⌋ • (b - a) + ⌊t⌋ • (c - a) + a) +
        (s - (⌊s⌋ : ℝ)) • (b - a) + (t - (⌊t⌋ : ℝ)) • (c - a)
    rw [← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a), ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    module
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  change x ∈ convexHull ℝ (translateVertices v {a, b, c}) ∨
    x ∈ convexHull ℝ (translateVertices v {b + c - a, b, c})
  simp only [translateVertices, image_insert_eq, image_singleton]
  by_cases h : α + β ≤ 1
  · left
    have hcomb : x = (1 - α - β) • (v + a) + α • (v + b) + β • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + a) (v + b) (v + c) (1 - α - β) α β
      (by linarith) hα hβ (by ring)
  · right
    have hcomb : x = (α + β - 1) • (v + (b + c - a)) +
        (1 - β) • (v + b) + (1 - α) • (v + c) := by
      conv_lhs => rw [hx']
      module
    rw [hcomb]
    exact combination_mem_triangle (v + (b + c - a)) (v + b) (v + c) (α + β - 1) (1 - β) (1 - α)
      (by linarith) (by linarith) (by linarith) (by ring)

/-- Every tiling in the statement's triangular family has a relatively dense
group of periods, generated by two sides of any reference tile. -/
public theorem regularGrid_three_period_lattice {T : PlaneTiling} (h : T.regularGrid 3) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  let ia : Fin (T.tile i).sideCount := ⟨0, by have := (T.tile i).atLeastThree; omega⟩
  let ib := finRotate _ ia
  let ic := finRotate _ ib
  let a := (T.tile i).polygon ia
  let b := (T.tile i).polygon ib
  let c := (T.tile i).polygon ic
  let d := b + c - a
  let S₀ : Set Plane := {a, b, c}
  let S₁ : Set Plane := {d, b, c}
  let L := AddSubgroup.zmultiples (b - a) ⊔ AddSubgroup.zmultiples (c - a)
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact (T.tile i).genuineCorners ia
  obtain ⟨hab', hca', hcb', hvers⟩ :=
    triangle_edge_data (T.tile i) (regularGrid_sideCount (by decide) h i) ia
  have hab : a ≠ b := (T.tile i).distinctCorners.ne hab'
  have hca : c ≠ a := (T.tile i).distinctCorners.ne hca'
  have hcb : c ≠ b := (T.tile i).distinctCorners.ne hcb'
  have hS₀ : HasVertexSet T S₀ := by
    refine ⟨i, ?_⟩
    change range (T.tile i).polygon = insert c {a, b} at hvers
    rw [hvers]
    ext p
    simp only [S₀, mem_insert_iff, mem_singleton_iff]
    tauto
  have hS₁ : HasVertexSet T S₁ := by
    have ht := hasVertexSet_halfTurn h hS₀
      (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) hcb.symm
    have hturn : halfTurn b c '' S₀ = S₁ := by
      simp only [S₀, S₁, image_insert_eq, image_singleton, halfTurn_apply, d]
      rw [show b + c - b = c by abel, show b + c - c = b by abel, pair_comm]
    exact hturn ▸ ht
  have hdc : d - c = b - a := by dsimp [d]; abel
  have hdb : d - b = c - a := by dsimp [d]; abel
  have hbd : b ≠ d := fun e => hca (sub_eq_zero.mp (hdb.symm.trans (sub_eq_zero.mpr e.symm)))
  have hcd : c ≠ d := fun e => hab (sub_eq_zero.mp (hdc.symm.trans (sub_eq_zero.mpr e.symm))).symm
  have hL₀ : L ≤ vertexSetTranslationGroup T S₀ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₀ by simp [S₀]) (show b ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb hca
    · exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₀ by simp [S₀]) (show c ∈ S₀ by simp [S₀]) (show a ∈ S₀ by simp [S₀]) hcb.symm hab.symm
  have hL₁ : L ≤ vertexSetTranslationGroup T S₁ := by
    refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · rw [← hdc]
      exact sub_mem_vertexSetTranslationGroup h
        (show b ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show c ∈ S₁ by simp [S₁]) hbd hcb.symm
    · rw [← hdb]
      exact sub_mem_vertexSetTranslationGroup h
        (show c ∈ S₁ by simp [S₁]) (show d ∈ S₁ by simp [S₁]) (show b ∈ S₁ by simp [S₁]) hcd hcb
  have hreal {S : Set Plane} (hS : HasVertexSet T S) (hL : L ≤ vertexSetTranslationGroup T S)
      {w : Plane} (hw : w ∈ L) : HasVertexSet T (translateVertices w S) := by
    have hp := hL hw
    change ∀ q, HasVertexSet T (translateVertices (w + q) S) ↔
      HasVertexSet T (translateVertices q S) at hp
    simpa only [add_zero, translateVertices_zero] using hp 0 |>.mpr (by simpa only [translateVertices_zero])
  have hmem (m n : ℤ) : m • (b - a) + n • (c - a) ∈ L :=
    AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)
  refine ⟨L, ?_, ‖b - a‖ + ‖c - a‖, ?_⟩
  · intro v hv j
    have hne : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hne
    obtain ⟨m, n, htri⟩ := mem_triangle_mesh hind p
    let w := m • (b - a) + n • (c - a)
    change p ∈ convexHull ℝ (translateVertices w S₀) ∨
      p ∈ convexHull ℝ (translateVertices w S₁) at htri
    have hcase : ∃ S : Set Plane, HasVertexSet T S ∧ L ≤ vertexSetTranslationGroup T S ∧
        p ∈ convexHull ℝ (translateVertices w S) := by
      rcases htri with h₀ | h₁
      · exact ⟨S₀, hS₀, hL₀, h₀⟩
      · exact ⟨S₁, hS₁, hL₁, h₁⟩
    obtain ⟨S, hS, hL, hpS⟩ := hcase
    obtain ⟨j', hj'⟩ := hreal hS hL (hmem m n)
    have hp' : p ∈ (T.tile j').region := by
      rwa [regularGrid_three_region_eq_convexHull h j', hj']
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal hS hL (L.add_mem hv (hmem m n))
    refine ⟨k, ?_⟩
    rw [hjj', regularGrid_three_region_eq_convexHull h k, regularGrid_three_region_eq_convexHull h j',
      hk, hj', translateVertices_add]
    exact ((AffineEquiv.constVAdd ℝ Plane v).toAffineMap.image_convexHull _).symm
  · intro p
    obtain ⟨s, t, hp⟩ := triangle_coordinates hind (a + p)
    have hp' : p = s • (b - a) + t • (c - a) := by
      rw [add_assoc a] at hp
      exact add_left_cancel hp
    refine ⟨⌊s⌋ • (b - a) + ⌊t⌋ • (c - a), hmem _ _, ?_⟩
    have hfrac (x : ℝ) (u : Plane) : ‖Int.fract x • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg u) (Int.fract_lt_one x).le
    rw [dist_eq_norm, hp', ← Int.cast_smul_eq_zsmul ℝ ⌊s⌋ (b - a),
      ← Int.cast_smul_eq_zsmul ℝ ⌊t⌋ (c - a)]
    have heq : s • (b - a) + t • (c - a) -
          ((⌊s⌋ : ℝ) • (b - a) + (⌊t⌋ : ℝ) • (c - a)) =
        Int.fract s • (b - a) + Int.fract t • (c - a) := by
      unfold Int.fract
      module
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hfrac s _) (hfrac t _))

/-- The spatial mean in the original statement exists for every regular
triangular grid and both sampling laws. -/
public theorem regularGrid_three_hasMean {T : PlaneTiling} (h : T.regularGrid 3)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_three_period_lattice h
  obtain ⟨U⟩ := regularGrid_three_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

#print axioms regularGrid_three_equidistant
#print axioms regularGrid_three_across_edge
#print axioms regularGrid_three_hasMean

end MO407222

end MO407222_TriangleGrid

/-! ## MO407222_Square -/

section MO407222_Square

/-! The square grid, in the orientation forced by `regularGrid 4`:
`{z : ℂ | z^4 = 1}` is the diamond `(±1,0), (0,±1)`, so the tiles are
L1-balls and the lattice is `{(a,b) : a + b` even`}. -/

open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Square

/-! ## The tile -/

@[expose] public noncomputable def sqV : Fin 4 → Plane := ![(1,0),(0,1),(-1,0),(0,-1)]

@[expose] public noncomputable def sqPoly : Polygon Plane 4 := ⟨sqV⟩

public lemma sqV_injective : Function.Injective sqV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sqV] <;> try norm_num at h

public lemma finRotate_four : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide

public lemma collinear_det_zero {a b c : Plane} (h : Collinear ℝ ({a,b,c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

public lemma sqV_genuine : ∀ i : Fin 4, ¬ Collinear ℝ
    ({sqV i, sqV (finRotate 4 i), sqV (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [sqV] at this; try norm_num at this)

/-! ## The region -/

/-- `|x| + |y| ≤ 1` written with `u = x+y`, `v = x-y`, where it is a square. -/
@[expose] public def sqReg : Set Plane := {p | |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1}

@[expose] public def sqOpen : Set Plane := {p | |p.1 + p.2| < 1 ∧ |p.1 - p.2| < 1}

public theorem sqReg_convex : Convex ℝ sqReg := by
  have h1 := MO407222.HexTile.convex_band 1 1 (-1) 1
  have h2 := MO407222.HexTile.convex_band 1 (-1) (-1) 1
  have h : sqReg = ({p : Plane | -1 ≤ 1*p.1 + 1*p.2 ∧ 1*p.1 + 1*p.2 ≤ 1} ∩
      {p : Plane | -1 ≤ 1*p.1 + (-1)*p.2 ∧ 1*p.1 + (-1)*p.2 ≤ 1}) := by
    ext p
    simp only [sqReg, mem_inter_iff, Set.mem_ofPred_eq, abs_le, one_mul, neg_one_mul]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [h]
  exact h1.inter h2

public theorem sqReg_closed : IsClosed sqReg := by
  have hcont : Continuous fun p : Plane => (|p.1+p.2|, |p.1-p.2|) := by fun_prop
  have h : sqReg = (fun p : Plane => (|p.1+p.2|, |p.1-p.2|)) ⁻¹' Set.Iic ((1:ℝ),(1:ℝ)) := by
    ext p
    simp only [sqReg, Set.mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

public theorem sqReg_bounded : Bornology.IsBounded sqReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset ?_
  intro p hp
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  have hx : |p.1| ≤ 1 := by
    have e : 2*p.1 = (p.1+p.2) + (p.1-p.2) := by ring
    have h : |2*p.1| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) + (p.1-p.2)| ≤ |p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have h2' : |2*p.1| = 2*|p.1| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  have hy : |p.2| ≤ 1 := by
    have e : 2*p.2 = (p.1+p.2) - (p.1-p.2) := by ring
    have h : |2*p.2| ≤ 2 := by
      rw [e]
      calc |(p.1+p.2) - (p.1-p.2)| = |(p.1+p.2) + -(p.1-p.2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1+p.2| + |-(p.1-p.2)| := abs_add_le _ _
        _ = |p.1+p.2| + |p.1-p.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith
    have h2' : |2*p.2| = 2*|p.2| := by rw [abs_mul]; norm_num
    rw [h2'] at h; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- A point of the interior of a slab `|L| ≤ c` cannot satisfy `|L| = c`. -/
public lemma push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Plane}
    (hS : S ⊆ {q : Plane | |m*q.1 + n*q.2| ≤ c}) {p : Plane} (hint : p ∈ _root_.interior S)
    {v : Plane} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Plane := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

public theorem sqReg_interior : _root_.interior sqReg = sqOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ sqReg := interior_subset hp
    simp only [sqReg, Set.mem_ofPred_eq] at hpR
    obtain ⟨h1, h2⟩ := hpR
    refine ⟨?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 1) (m := 1) (n := 1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 1) (m := 1) (n := -1) (by norm_num) (S := sqReg) ?_ hp
        (v := (1/2, -1/2)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 1 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 1 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h2 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [sqOpen, Set.mem_ofPred_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    set δ : ℝ := min (1 - |p.1+p.2|) (1 - |p.1-p.2|) with hδdef
    have hδ1 : 0 < 1 - |p.1+p.2| := by linarith
    have hδ2 : 0 < 1 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]; exact lt_min hδ1 hδ2
    have hδA : δ ≤ 1 - |p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 1 - |p.1-p.2| := by simp only [hδdef]; exact min_le_right _ _
    have hsub : Metric.ball p (δ/3) ⊆ sqReg := by
      intro q hq
      simp only [sqReg, Set.mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      constructor
      · have e : q.1 + q.2 = (p.1+p.2) + ((q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + ((q.1-p.1) + (q.2-p.2))|
            ≤ |p.1+p.2| + |(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_add_le (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 1 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have h : |(q.1-p.1) - (q.2-p.2)| ≤ |q.1-p.1| + |q.2-p.2| := by
                calc |(q.1-p.1) - (q.2-p.2)| = |(q.1-p.1) + -(q.2-p.2)| := by rw [sub_eq_add_neg]
                  _ ≤ |q.1-p.1| + |-(q.2-p.2)| := abs_add_le _ _
                  _ = |q.1-p.1| + |q.2-p.2| := by rw [abs_neg]
              linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 1 := by linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

public theorem sqReg_frontier : frontier sqReg = sqReg \ sqOpen := by
  rw [frontier, sqReg_closed.closure_eq, sqReg_interior]

public theorem sqReg_zero_mem_interior : (0 : Plane) ∈ _root_.interior sqReg := by
  rw [sqReg_interior]
  simp only [sqOpen, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero]
  norm_num

public theorem sqReg_closure_interior : closure (_root_.interior sqReg) = sqReg := by
  rw [sqReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, sqReg_zero_mem_interior⟩, sqReg_closed.closure_eq]

public theorem sqReg_closedDisk : Nonempty (sqReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := sqReg) (t := (windowBox 1 : Set Plane))
    sqReg_convex ⟨0, sqReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr sqReg_bounded)
    MO407222.HexTile.windowBox_convex MO407222.HexTile.windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr MO407222.HexTile.windowBox_bounded)
  have himg : e '' sqReg = (windowBox 1 : Set Plane) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [sqReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥sqReg, e (x : Plane) ∈ (windowBox 1 : Set Plane) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Plane) ∈ sqReg := by
    intro y
    have hy : (y : Plane) ∈ e '' sqReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

/-! ## The polygon boundary -/

public lemma mem_segment_iff (a b p : Plane) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

public lemma sqV_mem (i : Fin 4) : sqV i ∈ sqReg := by
  fin_cases i <;> norm_num [sqV, sqReg]

public lemma edge_subset_frontier (i : Fin 4) :
    segment ℝ (sqV i) (sqV (i + 1)) ⊆ sqReg \ sqOpen := by
  intro p hp
  refine ⟨sqReg_convex.segment_subset (sqV_mem i) (sqV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  intro hopen
  simp only [sqOpen, Set.mem_ofPred_eq] at hopen
  fin_cases i
  · have hx : p.1 = 1 - t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = 1 - t := by rw [← hpt]; simp [sqV]
    have h := hopen.2
    rw [show p.1 - p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have hy : p.2 = -t := by rw [← hpt]; simp [sqV]
    have h := hopen.1
    rw [show p.1 + p.2 = -1 by rw [hx, hy]; ring] at h
    norm_num at h
  · have hx : p.1 = t := by rw [← hpt]; simp [sqV]
    have hy : p.2 = -1 + t := by rw [← hpt]; simp [sqV]; ring
    have h := hopen.2
    rw [show p.1 - p.2 = 1 by rw [hx, hy]; ring] at h
    norm_num at h

public lemma frontier_subset_edges :
    sqReg \ sqOpen ⊆ ⋃ i : Fin 4, segment ℝ (sqV i) (sqV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [sqReg, Set.mem_ofPred_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  simp only [sqOpen, Set.mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  have hcases : |p.1 + p.2| = 1 ∨ |p.1 - p.2| = 1 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2⟩
  rcases hcases with hc | hc
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hc with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [sqV]
      all_goals linarith

public theorem sqReg_boundary : frontier sqReg = sqPoly.boundary ℝ := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, sqPoly, finRotate_four,
      affineSegment_eq_segment] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

/-- The square (diamond) tile of the `regularGrid 4` tiling. -/
@[expose] public noncomputable def sqTile : Tile where
  sideCount := 4
  atLeastThree := by norm_num
  polygon := sqPoly
  distinctCorners := sqV_injective
  genuineCorners := sqV_genuine
  region := sqReg
  closedDisk := sqReg_closedDisk
  regularRegion := sqReg_closure_interior
  boundaryEq := sqReg_boundary


/-! ## The tiling -/

/-- Centre of the diamond with index `(m,n)`: `(m+n, m-n)`. -/
@[expose] public noncomputable def sqCenter (i : ℤ × ℤ) : Plane := ((i.1 + i.2 : ℤ), (i.1 - i.2 : ℤ))

/-- The diamond with index `i`. -/
@[expose] public noncomputable def sqRegAt (i : ℤ × ℤ) : Set Plane :=
  shiftHomeo (sqCenter i) '' sqReg

@[expose] public noncomputable def sqTileAt (i : ℤ × ℤ) : Tile := sqTile.translate (sqCenter i)

public lemma sqRegAt_eq_region (i : ℤ × ℤ) : (sqTileAt i).region = sqRegAt i := rfl

public lemma sqRegAt_interior (i : ℤ × ℤ) :
    _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen := by
  rw [sqRegAt, ← (shiftHomeo (sqCenter i)).image_interior, sqReg_interior]

/-- `|a| + |b| = max |a+b| |a-b|`. -/
public lemma abs_add_abs_eq_max (a b : ℝ) : |a| + |b| = max |a+b| |a-b| := by
  have h1 : |a+b| ≤ |a| + |b| := abs_add_le _ _
  have h2 : |a-b| ≤ |a| + |b| := by
    calc |a-b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = |a| + |b| := by rw [abs_neg]
  refine le_antisymm ?_ (max_le h1 h2)
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · have hab : a + b < 0 := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_neg hab, abs_of_neg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _
  · have hsub : a - b < 0 := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_neg hsub, abs_of_neg ha, abs_of_nonneg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hsub : (0:ℝ) < a - b := by linarith
    have he : |a-b| = |a| + |b| := by
      rw [abs_of_pos hsub, abs_of_nonneg ha, abs_of_neg hb]; ring
    calc |a| + |b| = |a-b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_right _ _
  · have hab : (0:ℝ) ≤ a + b := by linarith
    have he : |a+b| = |a| + |b| := by
      rw [abs_of_nonneg hab, abs_of_nonneg ha, abs_of_nonneg hb]
    calc |a| + |b| = |a+b| := he.symm
      _ ≤ max |a+b| |a-b| := le_max_left _ _

/-- Some even integer is within `1` of any real. -/
public lemma exists_even_near (u : ℝ) : ∃ m : ℤ, |u - 2*(m:ℝ)| ≤ 1 := by
  refine ⟨⌊(u+1)/2⌋, ?_⟩
  have h1 : ((⌊(u+1)/2⌋ : ℤ) : ℝ) ≤ (u+1)/2 := Int.floor_le _
  have h2 : (u+1)/2 < ((⌊(u+1)/2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]; constructor <;> linarith

public lemma sqTiling_covers : (⋃ i : ℤ × ℤ, sqRegAt i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_even_near (p.1 + p.2)
  obtain ⟨n, hn⟩ := exists_even_near (p.1 - p.2)
  refine ⟨(m,n), ?_⟩
  have hmem : p - sqCenter (m,n) ∈ sqReg := by
    simp only [sqReg, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter (m,n)).1 + (p - sqCenter (m,n)).2 = (p.1+p.2) - 2*(m:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    have e2 : (p - sqCenter (m,n)).1 - (p - sqCenter (m,n)).2 = (p.1-p.2) - 2*(n:ℝ) := by
      simp only [sqCenter, Prod.fst_sub, Prod.snd_sub]
      push_cast; ring
    rw [e1, e2]; exact ⟨hm, hn⟩
  exact ⟨p - sqCenter (m,n), hmem, by simp [shiftHomeo_apply]⟩

/-- Two distinct diamonds have disjoint interiors. -/
public lemma sqTiling_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (_root_.interior (sqRegAt i)) (_root_.interior (sqRegAt j)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [sqRegAt_interior] at hp hq
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hpb⟩ := hq
  simp only [shiftHomeo_apply] at hpa hpb
  simp only [sqOpen, Set.mem_ofPred_eq] at ha hb
  have hab : sqCenter i + a = sqCenter j + b := by rw [hpa, hpb]
  have hc1 : a.1 - b.1 = ((j.1:ℝ) + (j.2:ℝ)) - ((i.1:ℝ) + (i.2:ℝ)) := by
    have h := congrArg Prod.fst hab
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hc2 : a.2 - b.2 = ((j.1:ℝ) - (j.2:ℝ)) - ((i.1:ℝ) - (i.2:ℝ)) := by
    have h := congrArg Prod.snd hab
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have key : ∀ k : ℤ, |2*(k:ℝ)| < 2 → k = 0 := by
    intro k hk
    have h2 : |2*(k:ℝ)| = 2*|(k:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at hk
    have h1 : |(k:ℝ)| < 1 := by linarith
    have h1' : (k:ℝ) < 1 := (abs_lt.1 h1).2
    have h2' : (-1:ℝ) < (k:ℝ) := (abs_lt.1 h1).1
    have h3 : k < 1 := by exact_mod_cast h1'
    have h4 : (-1:ℤ) < k := by exact_mod_cast h2'
    omega
  have e1 : 2*((j.1 - i.1 : ℤ) : ℝ) = (a.1 + a.2) - (b.1 + b.2) := by push_cast; linarith
  have e2 : 2*((j.2 - i.2 : ℤ) : ℝ) = (a.1 - a.2) - (b.1 - b.2) := by push_cast; linarith
  have h1 : j.1 - i.1 = 0 := by
    apply key
    rw [e1]
    calc |(a.1+a.2) - (b.1+b.2)| ≤ |a.1+a.2| + |b.1+b.2| := by
          calc |(a.1+a.2) - (b.1+b.2)| = |(a.1+a.2) + -(b.1+b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1+a.2| + |-(b.1+b.2)| := abs_add_le _ _
            _ = |a.1+a.2| + |b.1+b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.1, hb.1]
  have h2 : j.2 - i.2 = 0 := by
    apply key
    rw [e2]
    calc |(a.1-a.2) - (b.1-b.2)| ≤ |a.1-a.2| + |b.1-b.2| := by
          calc |(a.1-a.2) - (b.1-b.2)| = |(a.1-a.2) + -(b.1-b.2)| := by rw [sub_eq_add_neg]
            _ ≤ |a.1-a.2| + |-(b.1-b.2)| := abs_add_le _ _
            _ = |a.1-a.2| + |b.1-b.2| := by rw [abs_neg]
      _ < 2 := by linarith [ha.2, hb.2]
  exact hne (Prod.ext (by omega) (by omega))

public lemma sqTiling_finiteWindows (r : ℕ) :
    {i : ℤ × ℤ | ((sqRegAt i ∩ windowBox r).Nonempty)}.Finite := by
  have hfin : (((Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1) ×ˢ
      Finset.Icc (-((r:ℤ)+1)) ((r:ℤ)+1)) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨i1,i2⟩ ⟨p, hp1, hp2⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp1
  obtain ⟨q, hq, hqp⟩ := hp1
  simp only [sqReg, Set.mem_ofPred_eq] at hq
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  have hqx : |q.1| ≤ 1 := by
    have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
    have := abs_add_le (q.1+q.2) (q.1-q.2)
    have h : |2*q.1| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hqy : |q.2| ≤ 1 := by
    have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
    have h : |2*q.2| ≤ 2 := by
      rw [e]
      calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
        _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
        _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
        _ ≤ 2 := by linarith [hq.1, hq.2]
    have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
    rw [h2] at h; linarith
  have hp1r : |p.1| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
  have hp2r : |p.2| ≤ (r:ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
  have hq1 : q.1 = p.1 - ((i1:ℝ) + (i2:ℝ)) := by
    have h := congrArg Prod.fst hqp
    simp only [Prod.fst_add, sqCenter] at h
    push_cast at h; linarith
  have hq2 : q.2 = p.2 - ((i1:ℝ) - (i2:ℝ)) := by
    have h := congrArg Prod.snd hqp
    simp only [Prod.snd_add, sqCenter] at h
    push_cast at h; linarith
  have hb1 : |((i1:ℝ) + (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) + (i2:ℝ) = p.1 - q.1 := by rw [hq1]; ring
    rw [e]
    calc |p.1 - q.1| ≤ |p.1| + |q.1| := by
          calc |p.1 - q.1| = |p.1 + -q.1| := by rw [sub_eq_add_neg]
            _ ≤ |p.1| + |-q.1| := abs_add_le _ _
            _ = |p.1| + |q.1| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hb2 : |((i1:ℝ) - (i2:ℝ))| ≤ (r:ℝ) + 1 := by
    have e : (i1:ℝ) - (i2:ℝ) = p.2 - q.2 := by rw [hq2]; ring
    rw [e]
    calc |p.2 - q.2| ≤ |p.2| + |q.2| := by
          calc |p.2 - q.2| = |p.2 + -q.2| := by rw [sub_eq_add_neg]
            _ ≤ |p.2| + |-q.2| := abs_add_le _ _
            _ = |p.2| + |q.2| := by rw [abs_neg]
      _ ≤ (r:ℝ) + 1 := by linarith
  have hi1 : |i1| ≤ (r:ℤ) + 1 := by
    have : 2*(i1:ℝ) = ((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i1:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) + ((i1:ℝ)-(i2:ℝ))|
          ≤ |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i1:ℝ)| = 2*|(i1:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i1:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  have hi2 : |i2| ≤ (r:ℤ) + 1 := by
    have : 2*(i2:ℝ) = ((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ)) := by ring
    have h : |2*(i2:ℝ)| ≤ 2*((r:ℝ)+1) := by
      rw [this]
      calc |((i1:ℝ)+(i2:ℝ)) - ((i1:ℝ)-(i2:ℝ))|
          = |((i1:ℝ)+(i2:ℝ)) + -((i1:ℝ)-(i2:ℝ))| := by rw [sub_eq_add_neg]
        _ ≤ |((i1:ℝ)+(i2:ℝ))| + |-((i1:ℝ)-(i2:ℝ))| := abs_add_le _ _
        _ = |((i1:ℝ)+(i2:ℝ))| + |((i1:ℝ)-(i2:ℝ))| := by rw [abs_neg]
        _ ≤ 2*((r:ℝ)+1) := by linarith
    have h2 : |2*(i2:ℝ)| = 2*|(i2:ℝ)| := by rw [abs_mul]; norm_num
    rw [h2] at h
    have h3 : |(i2:ℝ)| ≤ ((r:ℤ)+1 : ℝ) := by
      have hcast : ((r:ℤ)+1 : ℝ) = (r:ℝ)+1 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h3
  rw [abs_le] at hi1 hi2
  exact ⟨⟨hi1.1, hi1.2⟩, ⟨hi2.1, hi2.2⟩⟩

/-- The diamond tiling. -/
@[expose] public noncomputable def sqTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile := sqTileAt
  disjointInteriors := by
    intro i j hne
    have h : (sqTileAt i).region = sqRegAt i := rfl
    have h' : (sqTileAt j).region = sqRegAt j := rfl
    rw [h, h']
    exact sqTiling_disjoint i j hne
  covers := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_covers
  finiteWindows := by
    have h : ∀ i, (sqTileAt i).region = sqRegAt i := fun i => rfl
    simp only [h]
    exact sqTiling_finiteWindows

/-- Uniform inner and outer radii. -/
@[expose] public noncomputable def sqBounds : UniformTileBounds sqTiling where
  innerRadius := 1/2
  outerRadius := 1
  inner_pos := by norm_num
  outer_pos := by norm_num
  center := sqCenter
  inner_subset := by
    intro i p hp
    rw [Metric.mem_ball] at hp
    have hd : max |p.1 - (sqCenter i).1| |p.2 - (sqCenter i).2| < 1/2 := by
      simpa [Prod.dist_eq, Real.dist_eq] using hp
    have hd1 : |p.1 - (sqCenter i).1| < 1/2 := lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : |p.2 - (sqCenter i).2| < 1/2 := lt_of_le_of_lt (le_max_right _ _) hd
    change p ∈ _root_.interior (sqRegAt i)
    rw [show _root_.interior (sqRegAt i) = shiftHomeo (sqCenter i) '' sqOpen from sqRegAt_interior i]
    refine ⟨p - sqCenter i, ?_, by simp [shiftHomeo_apply]⟩
    simp only [sqOpen, Set.mem_ofPred_eq]
    have e1 : (p - sqCenter i).1 + (p - sqCenter i).2 = (p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    have e2 : (p - sqCenter i).1 - (p - sqCenter i).2 = (p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rw [e1]; calc |(p.1 - (sqCenter i).1) + (p.2 - (sqCenter i).2)|
          ≤ |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := abs_add_le _ _
        _ < 1 := by linarith
    · rw [e2]; calc |(p.1 - (sqCenter i).1) - (p.2 - (sqCenter i).2)|
          = |(p.1 - (sqCenter i).1) + -(p.2 - (sqCenter i).2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1 - (sqCenter i).1| + |-(p.2 - (sqCenter i).2)| := abs_add_le _ _
        _ = |p.1 - (sqCenter i).1| + |p.2 - (sqCenter i).2| := by rw [abs_neg]
        _ < 1 := by linarith
  subset_outer := by
    intro i p hp
    change p ∈ sqRegAt i at hp
    simp only [sqRegAt, mem_image, shiftHomeo_apply] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [sqReg, Set.mem_ofPred_eq] at hq
    have hqx : |q.1| ≤ 1 := by
      have e : 2*q.1 = (q.1+q.2) + (q.1-q.2) := by ring
      have h : |2*q.1| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) + (q.1-q.2)| ≤ |q.1+q.2| + |q.1-q.2| := abs_add_le _ _
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.1| = 2*|q.1| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    have hqy : |q.2| ≤ 1 := by
      have e : 2*q.2 = (q.1+q.2) - (q.1-q.2) := by ring
      have h : |2*q.2| ≤ 2 := by
        rw [e]
        calc |(q.1+q.2) - (q.1-q.2)| = |(q.1+q.2) + -(q.1-q.2)| := by rw [sub_eq_add_neg]
          _ ≤ |q.1+q.2| + |-(q.1-q.2)| := abs_add_le _ _
          _ = |q.1+q.2| + |q.1-q.2| := by rw [abs_neg]
          _ ≤ 2 := by linarith [hq.1, hq.2]
      have h2 : |2*q.2| = 2*|q.2| := by rw [abs_mul]; norm_num
      rw [h2] at h; linarith
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show (sqCenter i).1 + q.1 - (sqCenter i).1 = q.1 by ring,
        show (sqCenter i).2 + q.2 - (sqCenter i).2 = q.2 by ring]
    rw [max_le_iff]
    exact ⟨by linarith, by linarith⟩

end MO407222.Square

end MO407222_Square

/-! ## MO407222_SquareGrid -/

section MO407222_SquareGrid

/-! Identifying the tiles of an arbitrary regular square grid. -/

open Set OMA.S_mo_407222
open scoped Topology

namespace MO407222

open Square

@[expose] public def HasStoredEdge (f : Fin 4 → Fin 4) (a b : Fin 4) : Prop :=
  ∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)

public instance (f : Fin 4 → Fin 4) (a b : Fin 4) : Decidable (HasStoredEdge f a b) :=
  inferInstanceAs (Decidable (∃ i : Fin 4, (f i = a ∧ f (i + 1) = b) ∨ (f i = b ∧ f (i + 1) = a)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
public theorem square_order_cases : ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) ∨
      (HasStoredEdge f 0 2 ∧ HasStoredEdge f 1 3) := by
  decide

set_option maxRecDepth 4096 in
public theorem square_vertex_pair_cases : ∀ a b : Fin 4, a ≠ b →
    (a + 1 = b ∨ b + 1 = a) ∨
      (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) := by
  decide

@[expose] public noncomputable def storedEdges (f : Fin 4 → Fin 4) : Set Plane :=
  ⋃ i : Fin 4, segment ℝ (sqV (f i)) (sqV (f (i + 1)))

public theorem segment_subset_storedEdges {f : Fin 4 → Fin 4} {a b : Fin 4}
    (h : HasStoredEdge f a b) : segment ℝ (sqV a) (sqV b) ⊆ storedEdges f := by
  obtain ⟨i, hi⟩ := h
  intro p hp
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [h₁, h₂] using hp
  · simpa only [h₁, h₂, segment_symm ℝ (sqV b) (sqV a)] using hp

public theorem storedEdges_cyclic {f : Fin 4 → Fin 4}
    (h : ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a) :
    storedEdges f = frontier sqReg := by
  rw [sqReg_frontier]
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have he := (h (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases he with he | he
    · rw [← he] at hi
      exact edge_subset_frontier _ hi
    · rw [segment_symm, ← he] at hi
      exact edge_subset_frontier _ hi
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (frontier_subset_edges hp)
    exact segment_subset_storedEdges ((h i (i + 1)).mpr (Or.inl rfl)) hi

public theorem near_zero_coord {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    |p.1| < 1 / 3 ∧ |p.2| < 1 / 3 := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  exact hp

public theorem segment_horizontal {p : Plane} :
    p ∈ segment ℝ (sqV 0) (sqV 2) → p.2 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

public theorem segment_vertical {p : Plane} :
    p ∈ segment ℝ (sqV 1) (sqV 3) → p.1 = 0 := by
  rw [Square.mem_segment_iff]
  rintro ⟨t, _, rfl⟩
  simp [sqV]

public theorem storedEdges_at_crossing {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hh : HasStoredEdge f 0 2) (hv : HasStoredEdge f 1 3) {p : Plane}
    (hp : p ∈ Metric.ball (0 : Plane) (1 / 3)) :
    p ∈ storedEdges f ↔ p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨hx, hy⟩ := near_zero_coord hp
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hne : f i ≠ f (i + 1) := hf.ne ((by decide : ∀ j : Fin 4, j ≠ j + 1) i)
    have hn : p ∈ sqOpen := by
      refine ⟨(abs_add_le _ _).trans_lt (by linarith), ?_⟩
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)
    rcases square_vertex_pair_cases _ _ hne with (he | he) | ((⟨ha,hb⟩ | ⟨ha,hb⟩) | (⟨ha,hb⟩ | ⟨ha,hb⟩))
    · rw [← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · rw [segment_symm, ← he] at hi
      exact ((edge_subset_frontier _ hi).2 hn).elim
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb] using hi))
    · exact Or.inr (segment_horizontal (by simpa only [ha, hb, segment_symm ℝ (sqV 2) (sqV 0)] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb] using hi))
    · exact Or.inl (segment_vertical (by simpa only [ha, hb, segment_symm ℝ (sqV 3) (sqV 1)] using hi))
  · rintro (hx₀ | hy₀)
    · apply segment_subset_storedEdges hv
      rw [Square.mem_segment_iff]
      have hy' := abs_lt.mp hy
      refine ⟨(1 - p.2) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simpa [sqV] using hx₀.symm
      · simp [sqV]
        ring
    · apply segment_subset_storedEdges hh
      rw [Square.mem_segment_iff]
      have hx' := abs_lt.mp hx
      refine ⟨(1 - p.1) / 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · simp [sqV]
        ring
      · simpa [sqV] using hy₀.symm

public theorem square_cyclic_of_disk {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hfront : frontier K = storedEdges f) :
    ∀ a b : Fin 4, HasStoredEdge f a b ↔ a + 1 = b ∨ b + 1 = a := by
  rcases square_order_cases f hf with h | ⟨hh, hv⟩
  · exact h
  · exfalso
    apply disk_frontier_not_axes disk hreg (r := 1 / 3) (by norm_num)
    intro p hp
    rw [hfront]
    exact storedEdges_at_crossing hf hh hv hp

public theorem square_region_identified {K : Set Plane} (disk : Nonempty (K ≃ₜ ↥(windowBox 1)))
    (hreg : closure (_root_.interior K) = K) (hcompact : IsCompact K)
    (hfront : frontier K = frontier sqReg) : K = sqReg := by
  have hne : K.Nonempty := by
    obtain ⟨e⟩ := disk
    have hz : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Prod.le_def]
    exact ⟨(e.symm ⟨0, hz⟩ : K), (e.symm ⟨0, hz⟩).property⟩
  exact eq_of_frontier_eq_of_convex hcompact.isClosed hreg hcompact.isBounded hne
    sqReg_closed sqReg_convex ⟨0, sqReg_zero_mem_interior⟩ sqReg_bounded sqReg_closure_interior
    hfront

public theorem sqV_complex (i : Fin 4) :
    Complex.equivRealProd.symm (sqV i) = Complex.I ^ i.val := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [sqV, Complex.I_sq, Complex.I_pow_three]

public theorem fourthRoots_eq : {z : ℂ | z ^ 4 = 1} =
    range (fun i : Fin 4 => Complex.equivRealProd.symm (sqV i)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj, hje⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hz
    exact ⟨⟨j, hj⟩, (sqV_complex ⟨j, hj⟩).trans hje⟩
  · rintro ⟨i, rfl⟩
    change (Complex.equivRealProd.symm (sqV i)) ^ 4 = 1
    rw [sqV_complex, ← pow_mul, mul_comm i.val, pow_mul, Complex.I_pow_four, one_pow]

/-- The affine map of the reference diamond into the plane of a regular square. -/
@[expose] public noncomputable def squareSimilarity (c s : ℂ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  cartesianSimilarity c s hs

public theorem squareSimilarity_apply (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    squareSimilarity c s hs p = Complex.equivRealProd (c + s * Complex.equivRealProd.symm p) := rfl

public theorem square_vertices_image {t : Tile} {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm (t.polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    range t.polygon = squareSimilarity c s hs '' range sqV := by
  rw [fourthRoots_eq] at hv
  have hh := congrArg (fun C : Set ℂ => Complex.equivRealProd '' C) hv
  rw [← range_comp', image_image, ← range_comp'] at hh
  rw [← range_comp']
  simpa only [Equiv.apply_symm_apply, squareSimilarity_apply] using hh

public theorem normalized_square (t : Tile) (hn : t.sideCount = 4)
    (hcompact : IsCompact t.region) (F : Plane ≃ᵃ[ℝ] Plane)
    (hV : range t.polygon = F '' range sqV) :
    t.region = F '' sqReg ∧
      range (t.polygon.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j) := by
  obtain ⟨n, hn', p, hp, hg, region, disk, hreg, hboundary⟩ := t
  change n = 4 at hn
  subst n
  change range p = F '' range sqV at hV
  change region = F '' sqReg ∧
    range (p.edgeSet ℝ) = range (fun j => F '' sqPoly.edgeSet ℝ j)
  let e := F.toContinuousAffineEquiv.toHomeomorph
  let K := e.symm '' region
  have hf (i : Fin 4) : ∃ j, F (sqV j) = p i := by
    have hi : p i ∈ F '' range sqV := hV ▸ mem_range_self i
    obtain ⟨p', ⟨j, rfl⟩, h⟩ := hi
    exact ⟨j, h⟩
  choose f hf using hf
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hp ((hf i).symm.trans ((congrArg (fun k => F (sqV k)) hij).trans (hf j)))
  have hnormalized (i : Fin 4) : F.symm (p i) = sqV (f i) := by
    rw [← hf i, F.symm_apply_apply]
  have hmap (i : Fin 4) :
      e.symm '' p.edgeSet ℝ i = segment ℝ (sqV (f i)) (sqV (f (i + 1))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
    change F.symm.toAffineMap '' segment ℝ (p i) (p (i + 1)) = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) (hnormalized i) (hnormalized (i + 1))
  have hfront : frontier K = storedEdges f := by
    rw [← e.symm.image_frontier, hboundary, Polygon.boundary, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext hmap)
  have hKdisk : Nonempty (K ≃ₜ ↥(windowBox 1)) := by
    obtain ⟨E⟩ := disk
    exact ⟨(e.symm.image region).symm.trans E⟩
  have hKreg : closure (_root_.interior K) = K := by
    rw [← e.symm.image_interior, ← e.symm.image_closure, hreg]
  have hc := square_cyclic_of_disk hKdisk hKreg hf_inj hfront
  have hK := square_region_identified hKdisk hKreg (hcompact.image e.symm.continuous)
    (hfront.trans (storedEdges_cyclic hc))
  have hcancel (U : Set Plane) : e '' (e.symm '' U) = U := by
    rw [image_image]
    simp
  have hstandard (i : Fin 4) :
      sqPoly.edgeSet ℝ i = segment ℝ (sqV i) (sqV (i + 1)) := by
    rw [Polygon.edgeSet, finRotate_four, affineSegment_eq_segment]
    rfl
  refine ⟨(hcancel region).symm.trans (congrArg (fun X : Set Plane => e '' X) hK), ?_⟩
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    have he := (hc (f i) (f (i + 1))).mp ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hm := hmap i
    obtain ⟨j, hj⟩ : ∃ j, e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rcases he with he | he
      · refine ⟨f i, ?_⟩
        rwa [hstandard, he]
      · refine ⟨f (i + 1), ?_⟩
        rw [hstandard, he, segment_symm]
        exact hm
    exact ⟨j, (congrArg (fun X : Set Plane => e '' X) hj.symm).trans (hcancel _)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hc j (j+1)).mpr (Or.inl rfl)
    have hm : e.symm '' p.edgeSet ℝ i = sqPoly.edgeSet ℝ j := by
      rw [hmap, hstandard]
      rcases hi with h₁ | h₂
      · simp only [h₁.1, h₁.2]
      · simp only [h₂.1, h₂.2, segment_symm ℝ (sqV (j + 1)) (sqV j)]
    exact ⟨i, (hcancel _).symm.trans (congrArg (fun X : Set Plane => e '' X) hm)⟩

/-- Any square-grid tile, normalized by a complex similarity matching its
vertex set, has the reference square's region and its four complete sides. -/
public theorem regularGrid_four_tile_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0)
    (hv : range (fun j => Complex.equivRealProd.symm ((T.tile i).polygon j)) =
      (fun z : ℂ => c + s * z) '' {z : ℂ | z ^ 4 = 1}) :
    (T.tile i).region = squareSimilarity c s hs '' sqReg ∧
      range ((T.tile i).polygon.edgeSet ℝ) =
        range (fun j => squareSimilarity c s hs '' sqPoly.edgeSet ℝ j) :=
  normalized_square (T.tile i) (regularGrid_sideCount (by decide) h i) (region_isCompact T i) _
    (square_vertices_image hs hv)

public theorem sqReg_eq_convexHull : sqReg = convexHull ℝ (range sqV) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ sqReg_convex)
  · intro p hp
    let C := convexHull ℝ (range sqV)
    have h0 : (0 : Plane) ∈ C := by
      apply (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_range_self (0 : Fin 4)))
        (subset_convexHull ℝ _ (mem_range_self (2 : Fin 4)))
      rw [Square.mem_segment_iff, show sqV 0 = (1, 0) from rfl, show sqV 2 = (-1, 0) from rfl]
      refine ⟨1 / 2, by norm_num, Prod.ext ?_ ?_⟩ <;> norm_num
    let a : Fin 4 := if 0 ≤ p.1 then 0 else 2
    let b : Fin 4 := if 0 ≤ p.2 then 1 else 3
    have ha : |p.1| • sqV a = (p.1, 0) := by
      by_cases h : 0 ≤ p.1
      · simp [a, h, sqV, abs_of_nonneg h]
      · simp [a, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hb : |p.2| • sqV b = (0, p.2) := by
      by_cases h : 0 ≤ p.2
      · simp [b, h, sqV, abs_of_nonneg h]
      · simp [b, h, sqV, abs_of_neg (lt_of_not_ge h)]
    have hw : 0 ≤ 1 - |p.1| - |p.2| := by
      change |p.1 + p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1 at hp
      have h := max_le hp.1 hp.2
      rw [← abs_add_abs_eq_max] at h
      linarith
    have hm : p ∈ convexHull ℝ C := by
      refine mem_convexHull_of_exists_fintype ![|p.1|, |p.2|, 1 - |p.1| - |p.2|]
        ![sqV a, sqV b, (0 : Plane)] ?_ ?_ ?_ ?_
      · intro i
        fin_cases i
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact hw
      · rw [Fin.sum_univ_three]
        change |p.1| + |p.2| + (1 - |p.1| - |p.2|) = 1
        ring
      · intro i
        fin_cases i
        · exact subset_convexHull ℝ _ (mem_range_self a)
        · exact subset_convexHull ℝ _ (mem_range_self b)
        · exact h0
      · rw [Fin.sum_univ_three]
        change |p.1| • sqV a + |p.2| • sqV b + (1 - |p.1| - |p.2|) • (0 : Plane) = p
        rw [ha, hb, smul_zero, add_zero]
        simp
    rwa [(convex_convexHull ℝ (range sqV)).convexHull_eq] at hm
  · rintro _ ⟨i, rfl⟩
    exact sqV_mem i

/-- Every tile of a regular square grid is the convex hull of its vertices. -/
public theorem regularGrid_four_region_eq_convexHull {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) : (T.tile i).region = convexHull ℝ (range (T.tile i).polygon) := by
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hv⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact hr.ne' hs.symm
  let F := squareSimilarity c s hs₀
  have hreg : (T.tile i).region = F '' sqReg := (regularGrid_four_tile_chart h i hs₀ hv).1
  rw [hreg, sqReg_eq_convexHull, square_vertices_image hs₀ hv]
  exact F.toAffineMap.image_convexHull _

public theorem regularGrid_four_uniformTileBounds {T : PlaneTiling} (h : T.regularGrid 4) :
    Nonempty (UniformTileBounds T) :=
  regularGrid_uniformTileBounds_of_convexHull (by decide) h (regularGrid_four_region_eq_convexHull h)

@[expose] public def complexVertices (t : Tile) : Set ℂ :=
  range (fun j => Complex.equivRealProd.symm (t.polygon j))

public theorem image_complexVertices (t : Tile) :
    Complex.equivRealProd '' complexVertices t = range t.polygon := by
  rw [complexVertices, ← range_comp']
  simp only [Equiv.apply_symm_apply]

@[expose] public def squareVertices (c s : ℂ) : Set ℂ :=
  (fun z => c + s * z) '' {z : ℂ | z ^ 4 = 1}

public theorem squareVertices_rotate (c s w : ℂ) (hw : w ^ 4 = 1) :
    squareVertices c (s * w) = squareVertices c s := by
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨w * p, ?_, by ring⟩
    change (w * p) ^ 4 = 1
    rw [mul_pow, hp, hw, one_mul]
  · rintro ⟨p, hp, rfl⟩
    change p ^ 4 = 1 at hp
    refine ⟨p / w, ?_, ?_⟩
    · change (p / w) ^ 4 = 1
      rw [div_pow, hp, hw, div_one]
    · change c + (s * w) * (p / w) = c + s * p
      have he : w * (p / w) = p := (mul_comm _ _).trans (div_mul_cancel₀ _ hw₀)
      rw [mul_assoc, he]

public theorem square_side_pow (k : Fin 4) : Complex.I ^ (k + 1 : Fin 4).val = Complex.I ^ k.val * Complex.I := by
  fin_cases k
  · exact pow_succ _ _
  · exact pow_succ _ _
  · exact pow_succ _ _
  · change Complex.I ^ 0 = Complex.I ^ 3 * Complex.I
    rw [← pow_succ, Complex.I_pow_four, pow_zero]

public theorem chart_edge_segment (c s : ℂ) (hs : s ≠ 0) (k : Fin 4) :
    squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
      segment ℝ (Complex.equivRealProd (c + s * Complex.I ^ k.val))
        (Complex.equivRealProd (c + (s * Complex.I ^ k.val) * Complex.I)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_four]
  change (squareSimilarity c s hs).toAffineMap '' segment ℝ (sqV k) (sqV (k + 1)) = _
  rw [image_segment]
  change segment ℝ (squareSimilarity c s hs (sqV k)) (squareSimilarity c s hs (sqV (k + 1))) = _
  simp only [squareSimilarity_apply, sqV_complex, square_side_pow, mul_assoc]

public theorem I_ne_one : Complex.I ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

/-- In the chart of a square-grid tile, the neighbor across a side has the same
reference square translated by the sum of the two complex vertex offsets. -/
public theorem square_across_chart {T : PlaneTiling} (h : T.regularGrid 4)
    (i : T.Cell) {c s : ℂ} (hs : s ≠ 0) (hi : complexVertices (T.tile i) = squareVertices c s)
    (k : Fin 4) :
    ∃ j : T.Cell, j ≠ i ∧
      complexVertices (T.tile j) =
        squareVertices (c + s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I) s := by
  let F := squareSimilarity c s hs
  have hf := (regularGrid_four_tile_chart h i hs hi).2
  obtain ⟨a, ha⟩ : ∃ a, (T.tile i).polygon.edgeSet ℝ a = F '' sqPoly.edgeSet ℝ k := by
    have he : (F '' sqPoly.edgeSet ℝ k) ∈ range ((T.tile i).polygon.edgeSet ℝ) :=
      hf.symm ▸ mem_range_self k
    exact he
  obtain ⟨j, b, hji, hab⟩ := h.1 i a
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨d, t, ht, hvj⟩ := htiles j
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at ht
    exact hr.ne' ht.symm
  let G := squareSimilarity d t ht₀
  have hg := (regularGrid_four_tile_chart h j ht₀ hvj).2
  obtain ⟨l, hl⟩ : ∃ l, G '' sqPoly.edgeSet ℝ l = (T.tile j).polygon.edgeSet ℝ b := by
    have he : (T.tile j).polygon.edgeSet ℝ b ∈ range (fun l => G '' sqPoly.edgeSet ℝ l) :=
      hg ▸ mem_range_self b
    exact he
  have hseg : F '' sqPoly.edgeSet ℝ k = G '' sqPoly.edgeSet ℝ l :=
    ha.symm.trans (hab.trans hl.symm)
  change squareSimilarity c s hs '' sqPoly.edgeSet ℝ k =
    squareSimilarity d t ht₀ '' sqPoly.edgeSet ℝ l at hseg
  rw [chart_edge_segment, chart_edge_segment] at hseg
  let u := s * Complex.I ^ k.val
  let v := t * Complex.I ^ l.val
  have hu : u ≠ 0 := mul_ne_zero hs (pow_ne_zero _ Complex.I_ne_zero)
  have hv : v ≠ 0 := mul_ne_zero ht₀ (pow_ne_zero _ Complex.I_ne_zero)
  have hn (x y : ℂ) (hy : y ≠ 0) :
      Complex.equivRealProd (x + y) ≠ Complex.equivRealProd (x + y * Complex.I) := by
    intro he
    have h₁ := Complex.equivRealProd.injective he
    have hm : y * (Complex.I - 1) = 0 := by linear_combination -h₁
    exact (mul_ne_zero hy (sub_ne_zero.mpr I_ne_one)) hm
  have hends := segment_endpoints (hn c u hu) (hn d v hv) hseg
  have hpow (m : ℕ) : (Complex.I ^ m) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm m, pow_mul, Complex.I_pow_four, one_pow]
  have hrotU : squareVertices c u = squareVertices c s := squareVertices_rotate c s _ (hpow _)
  have hrotV : squareVertices d v = squareVertices d t := squareVertices_rotate d t _ (hpow _)
  change complexVertices (T.tile j) = squareVertices d t at hvj
  refine ⟨j, hji, ?_⟩
  change complexVertices (T.tile j) = squareVertices (c + u + u * Complex.I) s
  rcases hends with hSame | hFlip
  · have h₁ := Complex.equivRealProd.injective hSame.1
    have h₂ := Complex.equivRealProd.injective hSame.2
    have hmul : (v - u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = u := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c := by linear_combination h₁ - huv
    have heq : complexVertices (T.tile j) = complexVertices (T.tile i) := by
      rw [hvj, ← hrotV, hdc, huv, hrotU, hi]
    exfalso
    apply hji
    apply region_injective T
    change (T.tile j).region = (T.tile i).region
    rw [regularGrid_four_region_eq_convexHull h j, regularGrid_four_region_eq_convexHull h i,
      ← image_complexVertices, ← image_complexVertices, heq]
  · have h₁ := Complex.equivRealProd.injective hFlip.1
    have h₂ := Complex.equivRealProd.injective hFlip.2
    have hmul : (v + u) * (Complex.I - 1) = 0 := by linear_combination h₂ - h₁
    have huv : v = -u := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr I_ne_one))
    have hdc : d = c + u + u * Complex.I := by linear_combination h₁ - huv
    rw [hvj, ← hrotV, huv, show -u = u * (-1) by ring,
      squareVertices_rotate _ _ _ (by norm_num), hdc]
    exact squareVertices_rotate _ _ _ (hpow _)

@[expose] public def HasSquareAt (T : PlaneTiling) (s c : ℂ) : Prop :=
  ∃ i, complexVertices (T.tile i) = squareVertices c s

@[expose] public noncomputable def squareSideOffset (s : ℂ) (k : Fin 4) : ℂ :=
  s * Complex.I ^ k.val + (s * Complex.I ^ k.val) * Complex.I

public theorem square_center_step {T : PlaneTiling} (h : T.regularGrid 4)
    {s c : ℂ} (hs : s ≠ 0) (hc : HasSquareAt T s c) (k : Fin 4) :
    HasSquareAt T s (c + squareSideOffset s k) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, _, hj⟩ := square_across_chart h i hs hi k
  exact ⟨j, by simpa only [squareSideOffset, add_assoc] using hj⟩

public theorem square_offsets (s : ℂ) :
    squareSideOffset s 0 = s * (1 + Complex.I) ∧
    squareSideOffset s 2 = -(s * (1 + Complex.I)) ∧
    squareSideOffset s 3 = s * (1 - Complex.I) ∧
    squareSideOffset s 1 = -(s * (1 - Complex.I)) := by
  have hI : Complex.I * Complex.I = -1 := by simpa only [pow_two] using Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s * Complex.I ^ 0 + (s * Complex.I ^ 0) * Complex.I = _
    rw [pow_zero, mul_one]
    ring
  · change s * Complex.I ^ 2 + (s * Complex.I ^ 2) * Complex.I = _
    rw [Complex.I_sq]
    ring
  · change s * Complex.I ^ 3 + (s * Complex.I ^ 3) * Complex.I = _
    rw [Complex.I_pow_three, mul_assoc s (-Complex.I), neg_mul, hI]
    ring
  · change s * Complex.I ^ 1 + (s * Complex.I ^ 1) * Complex.I = _
    rw [pow_one, mul_assoc s Complex.I, hI]
    ring

@[expose] public def squareCenterTranslationGroup (T : PlaneTiling) (s : ℂ) : AddSubgroup ℂ where
  carrier := { w | ∀ c, HasSquareAt T s (c + w) ↔ HasSquareAt T s c }
  zero_mem' := by simp
  add_mem' {v w} hv hw c := by
    rw [← add_assoc]
    exact (hw (c + v)).trans (hv c)
  neg_mem' {v} hv c := by
    have h := (hv (c + -v)).symm
    simpa only [add_assoc, neg_add_cancel, add_zero] using h

public theorem square_period_generators {T : PlaneTiling} (h : T.regularGrid 4) {s : ℂ} (hs : s ≠ 0) :
    s * (1 + Complex.I) ∈ squareCenterTranslationGroup T s ∧
      s * (1 - Complex.I) ∈ squareCenterTranslationGroup T s := by
  obtain ⟨h₀, h₂, h₃, h₁⟩ := square_offsets s
  have hgen (w : ℂ) (i j : Fin 4) (hi : squareSideOffset s i = w)
      (hj : squareSideOffset s j = -w) : w ∈ squareCenterTranslationGroup T s := by
    intro c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hstep := square_center_step h hs hc j
      rwa [hj, add_assoc, add_neg_cancel, add_zero] at hstep
    · simpa only [hi] using square_center_step h hs hc i
  exact ⟨hgen _ 0 2 h₀ h₂, hgen _ 3 1 h₃ h₁⟩

public theorem square_center_as_combination (s : ℂ) (i : ℤ × ℤ) :
    s * Complex.equivRealProd.symm (sqCenter i) =
      i.1 • (s * (1 + Complex.I)) + i.2 • (s * (1 - Complex.I)) := by
  have hcenter : Complex.equivRealProd.symm (sqCenter i) =
      (i.1 : ℂ) * (1 + Complex.I) + (i.2 : ℂ) * (1 - Complex.I) := by
    rw [Complex.equivRealProd_symm_apply]
    simp only [sqCenter]
    push_cast
    ring
  rw [hcenter, ← Int.cast_smul_eq_zsmul ℂ i.1, ← Int.cast_smul_eq_zsmul ℂ i.2]
  simp only [smul_eq_mul]
  ring

public theorem square_chart_translate (c s : ℂ) (hs : s ≠ 0) (w : ℂ) (X : Set Plane) :
    squareSimilarity (c + w) s hs '' X =
      (fun p => Complex.equivRealProd w + p) '' (squareSimilarity c s hs '' X) := by
  rw [image_image]
  have he (p : Plane) :
      squareSimilarity (c + w) s hs p = Complex.equivRealProd w + squareSimilarity c s hs p := by
    simp only [squareSimilarity_apply]
    change Complex.equivRealProd (c + w + s * Complex.equivRealProd.symm p) =
      Complex.equivRealProd (w + (c + s * Complex.equivRealProd.symm p))
    congr 1
    abel
  simp only [he]

public theorem square_chart_covers (c s : ℂ) (hs : s ≠ 0) (p : Plane) :
    ∃ i : ℤ × ℤ, p ∈ squareSimilarity (c + s * Complex.equivRealProd.symm (sqCenter i)) s hs '' sqReg := by
  obtain ⟨q, rfl⟩ := (squareSimilarity c s hs).surjective p
  obtain ⟨i, a, ha, hq⟩ := mem_iUnion.mp
    (show q ∈ ⋃ i, sqRegAt i from sqTiling_covers.symm ▸ mem_univ q)
  refine ⟨i, a, ha, ?_⟩
  rw [← hq, shiftHomeo_apply, squareSimilarity_apply, squareSimilarity_apply]
  change Complex.equivRealProd (c + s * Complex.equivRealProd.symm (sqCenter i) +
      s * Complex.equivRealProd.symm a) =
    Complex.equivRealProd (c + s * (Complex.equivRealProd.symm (sqCenter i) + Complex.equivRealProd.symm a))
  congr 1
  ring

/-- Every tiling in the problem's square family has a period lattice with
bounded covering radius. -/
public theorem regularGrid_four_period_lattice {T : PlaneTiling} (h : T.regularGrid 4) :
    ∃ L : AddSubgroup Plane, (∀ v ∈ L, IsPeriod T v) ∧
      ∃ R : ℝ, ∀ p : Plane, ∃ v ∈ L, dist p v ≤ R := by
  obtain ⟨i, _⟩ := mem_iUnion.mp (show (0 : Plane) ∈ ⋃ i, (T.tile i).region from
    T.covers.symm ▸ mem_univ _)
  obtain ⟨r, hr, htiles⟩ := h.2
  obtain ⟨c, s, hs, hvertices⟩ := htiles i
  have hs₀ : s ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hs
    exact hr.ne' hs.symm
  let Lc := AddSubgroup.zmultiples (s * (1 + Complex.I)) ⊔
    AddSubgroup.zmultiples (s * (1 - Complex.I))
  let toPlane := Complex.equivRealProdAddHom.toAddMonoidHom
  let L := Lc.map toPlane
  have hL : Lc ≤ squareCenterTranslationGroup T s := by
    obtain ⟨ha, hb⟩ := square_period_generators h hs₀
    exact sup_le (AddSubgroup.zmultiples_le.mpr ha) (AddSubgroup.zmultiples_le.mpr hb)
  have hcenter (u : ℤ × ℤ) : s * Complex.equivRealProd.symm (sqCenter u) ∈ Lc := by
    rw [square_center_as_combination]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.1, rfl⟩)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨u.2, rfl⟩)
  have hreal (w : ℂ) (hw : w ∈ Lc) : HasSquareAt T s (c + w) := by
    have hh := hL hw
    change ∀ d, HasSquareAt T s (d + w) ↔ HasSquareAt T s d at hh
    exact (hh c).mpr ⟨i, hvertices⟩
  refine ⟨L, ?_, ?_⟩
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    have hint : (_root_.interior (T.tile j).region).Nonempty := by
      rw [← closure_nonempty_iff, (T.tile j).regularRegion]
      exact tile_region_nonempty _
    obtain ⟨p, hp⟩ := hint
    obtain ⟨u, hu⟩ := square_chart_covers c s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    obtain ⟨j', hj'⟩ := hreal z (hcenter u)
    have hreg := (regularGrid_four_tile_chart h j' hs₀ hj').1
    have hp' : p ∈ (T.tile j').region := hreg.symm ▸ hu
    have hjj' := tile_eq_of_mem_interior_mem hp hp'
    obtain ⟨k, hk⟩ := hreal (z + w) (Lc.add_mem (hcenter u) hw)
    have hreg' := (regularGrid_four_tile_chart h k hs₀ hk).1
    refine ⟨k, ?_⟩
    rw [hjj', hreg', hreg, ← add_assoc, square_chart_translate]
    rfl
  · have hsquare : IsCompact sqReg := Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded
    have hbdd : Bornology.IsBounded (squareSimilarity 0 s hs₀ '' sqReg) :=
      (hsquare.image (squareSimilarity 0 s hs₀).continuous_of_finiteDimensional).isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Plane)
    refine ⟨R, fun p => ?_⟩
    obtain ⟨u, hu⟩ := square_chart_covers 0 s hs₀ p
    let z := s * Complex.equivRealProd.symm (sqCenter u)
    refine ⟨toPlane z, AddSubgroup.mem_map.mpr ⟨z, hcenter u, rfl⟩, ?_⟩
    change p ∈ squareSimilarity (0 + z) s hs₀ '' sqReg at hu
    rw [square_chart_translate] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    have hdist : dist q (0 : Plane) ≤ R := hR hq
    change dist (Complex.equivRealProd z + q) (Complex.equivRealProd z) ≤ R
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hdist

/-- The spatial mean exists for every regular square grid and both sampling laws. -/
public theorem regularGrid_four_hasMean {T : PlaneTiling} (h : T.regularGrid 4)
    (k : ℕ) (hk : 0 < k) (s : Sampling) : HasMean T s k (spatialAnswer T s k) := by
  obtain ⟨L, hper, hcov⟩ := regularGrid_four_period_lattice h
  obtain ⟨U⟩ := regularGrid_four_uniformTileBounds h
  exact hasMean_spatialAnswer_of_lattice T L hper hcov U k hk s

#print axioms regularGrid_four_tile_chart
#print axioms regularGrid_four_uniformTileBounds
#print axioms regularGrid_four_hasMean

end MO407222

end MO407222_SquareGrid

/-! ## MO407222_MainReduction -/

section MO407222_MainReduction

/-! Reduction of the original statement to the Penrose spatial limits. -/

open OMA.S_mo_407222

namespace MO407222

/-- All three regular families are covered. The original spatial clause is
equivalent to convergence for the Penrose family alone. -/
public theorem requested_spatial_mean_iff_penrose :
    (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k)) ↔
    (∀ T : PlaneTiling, IsPenroseP2 T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      ∃ m, HasMean T s k m) := by
  constructor
  · intro h T hT k hk s
    exact ⟨_, h T (Or.inr (Or.inr (Or.inr hT))) k hk s⟩
  · intro h T hT k hk s
    rcases hT with h₄ | h₃ | h₆ | hP
    · exact regularGrid_four_hasMean h₄ k hk s
    · exact regularGrid_three_hasMean h₃ k hk s
    · exact regularGrid_six_hasMean h₆ k hk s
    · obtain ⟨_, hm⟩ := h T hP k hk s
      exact hasMean_spatialAnswer_of_hasMean T s k hm

/-- The complete original conclusion follows from the Penrose spatial limits. -/
public theorem main_from_penrose_mean
    (penrose : ∀ T : PlaneTiling, IsPenroseP2 T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      ∃ m, HasMean T s k m) :
    (∀ (T : PlaneTiling) (cells : Finset T.Cell), cells.Nonempty → ∀ k : ℕ, 0 < k →
      ∀ s : Sampling, meanOverColors s (T.onCells cells) k =
        edgeAverage (T.onCells cells) k (meanInGraph s)) ∧
    (∀ (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell),
      rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r) ∧
    (∀ T : PlaneTiling, RequestedTiling T → ∀ k : ℕ, 0 < k → ∀ s : Sampling,
      HasMean T s k (spatialAnswer T s k)) ∧
    ¬ DeterminedByCorners .cluster ∧ ¬ DeterminedByCorners .cell := by
  exact main_from_spatial_convergence fun T hT k hk s =>
    ⟨_, requested_spatial_mean_iff_penrose.mpr penrose T hT k hk s⟩

#print axioms requested_spatial_mean_iff_penrose
#print axioms main_from_penrose_mean

end MO407222

end MO407222_MainReduction

/-! ## MO407222_PenroseGeometry -/

section MO407222_PenroseGeometry

/-! The kite and dart coordinates forced by the problem's metric conditions. -/

open Set OMA.S_mo_407222

namespace MO407222

/-- The diagonal joining the long-side and short-side tips in unit short-side
coordinates. -/
@[expose] public noncomputable def penroseAxis (kite : Bool) : ℝ :=
  if kite then Real.goldenRatio else 1

@[expose] public noncomputable def penroseWingX : ℝ := Real.goldenRatio ^ 2 / 2

@[expose] public noncomputable def penroseWingY : ℝ :=
  Real.sqrt (Real.goldenRatio ^ 2 - penroseWingX ^ 2)

public theorem penroseAxis_pos (kite : Bool) : 0 < penroseAxis kite := by
  cases kite
  · exact zero_lt_one
  · exact Real.goldenRatio_pos

public theorem penroseWingY_pos : 0 < penroseWingY := by
  have hφ := Real.goldenRatio_pos
  have h₁ : 0 < Real.goldenRatio - penroseWingX := by
    unfold penroseWingX
    nlinarith [mul_pos hφ (sub_pos.mpr Real.goldenRatio_lt_two)]
  have h₂ : 0 < Real.goldenRatio + penroseWingX := by unfold penroseWingX; positivity
  exact Real.sqrt_pos.2 (by nlinarith [mul_pos h₁ h₂])

public theorem penroseWingY_sq :
    penroseWingY ^ 2 = Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
  have h : 0 < Real.goldenRatio ^ 2 - penroseWingX ^ 2 := by
    by_contra! hn
    have hz : penroseWingY = 0 := Real.sqrt_eq_zero_of_nonpos hn
    exact (ne_of_gt penroseWingY_pos) hz
  exact Real.sq_sqrt h.le

/-- The reference order starts at the long-side tip and passes through one
wing, the short-side tip, and the other wing. -/
@[expose] public noncomputable def penroseVertex (kite reflected : Bool) : Fin 4 → Plane :=
  ![0, (penroseWingX, if reflected then -penroseWingY else penroseWingY),
    (penroseAxis kite, 0), (penroseWingX, if reflected then penroseWingY else -penroseWingY)]

@[simp] public theorem penroseVertex_zero (kite reflected : Bool) : penroseVertex kite reflected 0 = 0 := rfl

@[simp] public theorem penroseVertex_one (kite reflected : Bool) : penroseVertex kite reflected 1 =
    (penroseWingX, if reflected then -penroseWingY else penroseWingY) := rfl

@[simp] public theorem penroseVertex_two (kite reflected : Bool) : penroseVertex kite reflected 2 =
    (penroseAxis kite, 0) := rfl

@[simp] public theorem penroseVertex_three (kite reflected : Bool) : penroseVertex kite reflected 3 =
    (penroseWingX, if reflected then penroseWingY else -penroseWingY) := rfl

public theorem axis_width_eq (kite : Bool) :
    penroseAxis kite * Real.goldenRatio ^ 2 =
      Real.goldenRatio ^ 2 + penroseAxis kite ^ 2 - 1 := by
  cases kite
  · simp [penroseAxis]
  · simp only [penroseAxis, if_true]
    linear_combination (Real.goldenRatio - 1) * Real.goldenRatio_sq

public theorem penrose_wing_coordinates (kite : Bool) {z : ℂ}
    (h₁ : Complex.normSq z = Real.goldenRatio ^ 2)
    (h₂ : Complex.normSq (z - (penroseAxis kite : ℂ)) = 1) :
    z.re = penroseWingX ∧ z.im ^ 2 = penroseWingY ^ 2 := by
  have h₁' := h₁
  rw [Complex.normSq_apply] at h₁'
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at h₂
  have hre : z.re = penroseWingX := by
    apply mul_left_cancel₀ (penroseAxis_pos kite).ne'
    unfold penroseWingX
    nlinarith only [h₁', h₂, axis_width_eq kite]
  refine ⟨hre, ?_⟩
  rw [penroseWingY_sq]
  rw [hre] at h₁'
  nlinarith only [h₁']

public theorem penrose_four_point_chart (kite : Bool) {short : ℝ} (hshort : 0 < short)
    {A B C D : Plane} (hne : B ≠ D)
    (hab : planeDistSq A B = (Real.goldenRatio * short) ^ 2)
    (hbc : planeDistSq B C = short ^ 2) (hcd : planeDistSq C D = short ^ 2)
    (hda : planeDistSq D A = (Real.goldenRatio * short) ^ 2)
    (hac : planeDistSq A C = (penroseAxis kite * short) ^ 2) :
    ∃ (reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 0) = A ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 1) = B ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 2) = C ∧
      cartesianSimilarity center scale hs₀ (penroseVertex kite reflected 3) = D := by
  let z := Complex.equivRealProd.symm
  let a := z A
  let s := (z C - a) / (penroseAxis kite : ℂ)
  have haxis : (penroseAxis kite : ℂ) ≠ 0 := by exact_mod_cast (penroseAxis_pos kite).ne'
  have hcomm (p q : Plane) : planeDistSq p q = planeDistSq q p := by
    unfold planeDistSq
    ring
  have hCA : Complex.normSq (z C - a) = (penroseAxis kite * short) ^ 2 := by
    change Complex.normSq (Complex.equivRealProd.symm C - Complex.equivRealProd.symm A) = _
    rw [normSq_cartesian_sub, hcomm C A, hac]
  have hss : Complex.normSq s = short ^ 2 := by
    rw [show s = (z C - a) / (penroseAxis kite : ℂ) from rfl, Complex.normSq_div,
      hCA, Complex.normSq_ofReal, mul_pow, pow_two (penroseAxis kite), mul_comm]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (penroseAxis_pos kite).ne' (penroseAxis_pos kite).ne')
  have hs : ‖s‖ = short :=
    (sq_eq_sq₀ (norm_nonneg _) hshort.le).mp ((Complex.normSq_eq_norm_sq s).symm.trans hss)
  have hs₀ : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact hshort.ne' hs.symm
  let Z (p : Plane) := (z p - a) / s
  have hA : Z A = 0 := by simp [Z, a]
  have hC : Z C = (penroseAxis kite : ℂ) := by
    change (z C - a) / s = _
    rw [div_eq_iff hs₀, mul_comm, show s = (z C - a) / (penroseAxis kite : ℂ) from rfl,
      div_mul_cancel₀ _ haxis]
  have hnorm (p q : Plane) : Complex.normSq (Z p - Z q) = planeDistSq p q / short ^ 2 := by
    change Complex.normSq ((z p - a) / s - (z q - a) / s) = _
    rw [← sub_div, sub_sub_sub_cancel_right, Complex.normSq_div, normSq_cartesian_sub, hss]
  have hlong (p : Plane) (hp : planeDistSq p A = (Real.goldenRatio * short) ^ 2) :
      Complex.normSq (Z p) = Real.goldenRatio ^ 2 := by
    have h := hnorm p A
    rw [hA, sub_zero, hp, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hshort.ne')] at h
    exact h
  have hclose (p : Plane) (hp : planeDistSq p C = short ^ 2) :
      Complex.normSq (Z p - (penroseAxis kite : ℂ)) = 1 := by
    rw [← hC, hnorm, hp, div_self (pow_ne_zero _ hshort.ne')]
  obtain ⟨hBr, hBi⟩ := penrose_wing_coordinates kite
    (hlong B ((hcomm B A).trans hab)) (hclose B hbc)
  obtain ⟨hDr, hDi⟩ := penrose_wing_coordinates kite
    (hlong D hda) (hclose D ((hcomm D C).trans hcd))
  have hreconstruct (p : Plane) :
      cartesianSimilarity a s hs₀ (Complex.equivRealProd (Z p)) = p := by
    rw [cartesianSimilarity_apply, Equiv.symm_apply_apply]
    change Complex.equivRealProd (a + s * ((z p - a) / s)) = p
    rw [mul_comm s, div_mul_cancel₀ _ hs₀, add_sub_cancel]
    exact Equiv.apply_symm_apply _ _
  have hBD : Z B ≠ Z D := fun h => hne ((hreconstruct B).symm.trans
    ((congrArg (fun w : ℂ => cartesianSimilarity a s hs₀ (Complex.equivRealProd w)) h).trans
      (hreconstruct D)))
  have hDBim : (Z D).im = -(Z B).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hDi.trans hBi.symm) with h | h
    · exact (hBD (Complex.ext (hBr.trans hDr.symm) h.symm)).elim
    · exact h
  have hAx (reflected : Bool) :
      cartesianSimilarity a s hs₀ (penroseVertex kite reflected 0) = A ∧
        cartesianSimilarity a s hs₀ (penroseVertex kite reflected 2) = C := by
    constructor
    · change cartesianSimilarity a s hs₀ ((0, 0) : Plane) = A
      simpa only [hA, Complex.equivRealProd_apply, Complex.zero_re, Complex.zero_im]
        using hreconstruct A
    · simpa only [penroseVertex_two, hC, Complex.equivRealProd_apply, Complex.ofReal_re, Complex.ofReal_im]
        using hreconstruct C
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBi with h | h
  · refine ⟨false, a, s, hs₀, hs, (hAx false).1, ?_, (hAx false).2, ?_⟩
    · simpa only [penroseVertex_one, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hBr, h]
        using hreconstruct B
    · simpa only [penroseVertex_three, Bool.false_eq_true, if_false, Complex.equivRealProd_apply, hDr, hDBim, h]
        using hreconstruct D
  · refine ⟨true, a, s, hs₀, hs, (hAx true).1, ?_, (hAx true).2, ?_⟩
    · simpa only [penroseVertex_one, if_true, Complex.equivRealProd_apply, hBr, h] using hreconstruct B
    · simpa only [penroseVertex_three, if_true, Complex.equivRealProd_apply, hDr, hDBim, h, neg_neg]
        using hreconstruct D

/-- The prescribed marking in the reference order. -/
@[expose] public def penroseVertexMark (kite : Bool) : Fin 4 → Bool := ![kite, !kite, kite, !kite]

/-- The length and marking assumptions of a Penrose tile give a chart of
scale equal to the common short-side length, preserving its stored cycle. -/
public theorem markedPenroseTile_chart (t : Tile) {short : ℝ} (hshort : 0 < short)
    {mark : Plane → Bool} (h : IsMarkedPenroseTile t short mark) :
    ∃ (kite reflected : Bool) (center scale : ℂ) (hs₀ : scale ≠ 0), ‖scale‖ = short ∧
      ∃ e : Fin 4 ≃ Fin t.sideCount,
        (∀ i, finRotate t.sideCount (e i) = e (i + 1)) ∧
        (∀ i, t.polygon (e i) = cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i)) ∧
        (∀ i, mark (t.polygon (e i)) = penroseVertexMark kite i) := by
  obtain ⟨n, hn, p, hp, hg, region, hdisk, hreg, hbd⟩ := t
  obtain ⟨hsize, h⟩ := h
  change n = 4 at hsize
  subst n
  obtain ⟨start, kite, hab, hbc, hcd, hda, hac, ha, hb, hc, hd⟩ := h
  let next := finRotate 4
  have hneIdx : ∀ i : Fin 4, finRotate 4 i ≠ finRotate 4 (finRotate 4 (finRotate 4 i)) := by
    decide
  have hne : p (next start) ≠ p (next (next (next start))) := hp.ne (hneIdx start)
  have hdiag : planeDistSq (p start) (p (next (next start))) = (penroseAxis kite * short) ^ 2 := by
    cases kite
    · simpa only [penroseAxis, Bool.false_eq_true, if_false, one_mul] using hac
    · exact hac
  obtain ⟨reflected, center, scale, hs₀, hs, hA, hB, hC, hD⟩ :=
    penrose_four_point_chart kite hshort hne hab hbc hcd hda hdiag
  let e : Fin 4 ≃ Fin 4 :=
    ⟨(start + ·), (· - start), fun i => by
      change (start + i) - start = i
      rw [add_comm start, add_sub_cancel_right],
      fun i => by
        change start + (i - start) = i
        rw [add_comm start, sub_add_cancel]⟩
  have hcycle (i : Fin 4) : next (e i) = e (i + 1) := by
    change finRotate 4 (start + i) = start + (i + 1)
    rw [finRotate_apply, add_assoc]
  have h0 : e 0 = start := add_zero _
  have h1 : e 1 = next start := (hcycle 0).symm.trans (congrArg next h0)
  have h2 : e 2 = next (next start) := (hcycle 1).symm.trans (congrArg next h1)
  have h3 : e 3 = next (next (next start)) := (hcycle 2).symm.trans (congrArg next h2)
  refine ⟨kite, reflected, center, scale, hs₀, hs, e, hcycle, ?_, ?_⟩
  · have align (i : Fin 4) : p (e i) =
        cartesianSimilarity center scale hs₀ (penroseVertex kite reflected i) := by
      fin_cases i
      · change p (e 0) = _
        rw [h0]
        exact hA.symm
      · change p (e 1) = _
        rw [h1]
        exact hB.symm
      · change p (e 2) = _
        rw [h2]
        exact hC.symm
      · change p (e 3) = _
        rw [h3]
        exact hD.symm
    exact align
  · have marks (i : Fin 4) : mark (p (e i)) = penroseVertexMark kite i := by
      fin_cases i
      · change mark (p (e 0)) = kite
        rwa [h0]
      · change mark (p (e 1)) = !kite
        rwa [h1]
      · change mark (p (e 2)) = kite
        rwa [h2]
      · change mark (p (e 3)) = !kite
        rwa [h3]
    exact marks

@[expose] public noncomputable def penrosePolygon (kite reflected : Bool) : Polygon Plane 4 :=
  ⟨penroseVertex kite reflected⟩

/-- Boundary transport for a marked Penrose tile in its reference chart. -/
public theorem markedPenroseTile_chart_frontier (t : Tile) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin t.sideCount)
    (hcycle : ∀ i, finRotate t.sideCount (e i) = e (i + 1))
    (hvertex : ∀ i, t.polygon (e i) = F (penroseVertex kite reflected i)) :
    frontier (F.toContinuousAffineEquiv.toHomeomorph.symm '' t.region) =
      (penrosePolygon kite reflected).boundary ℝ := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  change frontier (E.symm '' t.region) = _
  rw [← E.symm.image_frontier, t.boundaryEq, Polygon.boundary, Polygon.boundary, image_iUnion,
    ← e.surjective.iUnion_comp (fun i => E.symm '' t.polygon.edgeSet ℝ i)]
  apply iUnion_congr
  intro i
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment, hcycle]
  change F.symm.toAffineMap '' segment ℝ (t.polygon (e i)) (t.polygon (e (i + 1))) = _
  rw [image_segment]
  change segment ℝ (F.symm (t.polygon (e i))) (F.symm (t.polygon (e (i + 1)))) =
    segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (finRotate 4 i))
  rw [hvertex i, hvertex (i + 1), F.symm_apply_apply, F.symm_apply_apply, finRotate_apply]

public theorem penroseVertex_adjacent_ne (kite reflected : Bool) (i : Fin 4) :
    penroseVertex kite reflected i ≠ penroseVertex kite reflected (i + 1) := by
  have h := penroseWingY_pos
  fin_cases i
  · change penroseVertex kite reflected 0 ≠ penroseVertex kite reflected 1
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 1 ≠ penroseVertex kite reflected 2
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 2 ≠ penroseVertex kite reflected 3
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith
  · change penroseVertex kite reflected 3 ≠ penroseVertex kite reflected 0
    intro h'
    have hy := congrArg Prod.snd h'
    cases reflected <;> simp at hy <;> linarith

public theorem penrose_reference_bounds :
    ∃ δ > 0, ∃ R > 0, ∀ kite reflected, ∀ K : Set Plane, IsCompact K →
      (_root_.interior K).Nonempty → frontier K = (penrosePolygon kite reflected).boundary ℝ →
      (∃ p : Plane, Metric.ball p δ ⊆ _root_.interior K) ∧ K ⊆ Metric.closedBall 0 R := by
  let vertices : Bool × Bool × Fin 4 → Plane := fun i => penroseVertex i.1 i.2.1 i.2.2
  let lines : Bool × Bool × Fin 4 → Plane →ᵃ[ℝ] ℝ := fun i =>
    segmentLine (vertices i) (vertices (i.1, i.2.1, i.2.2 + 1))
  obtain ⟨δ, hδ, hinscribed⟩ := uniform_innerRadius_of_finite_frontiers lines
    (fun i => dense_off_segmentLine (penroseVertex_adjacent_ne i.1 i.2.1 i.2.2))
  obtain ⟨R, hR, hvertices⟩ :=
    ((finite_range vertices).isCompact.isBounded).subset_closedBall_lt 0 (0 : Plane)
  refine ⟨δ, hδ, R, hR, ?_⟩
  intro kite reflected K hK hInt hbd
  have heach {p : Plane} (hp : p ∈ frontier K) :
      ∃ i : Fin 4, p ∈ segment ℝ (penroseVertex kite reflected i) (penroseVertex kite reflected (i + 1)) := by
    rw [hbd, Polygon.boundary, mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    simpa only [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply, penrosePolygon] using hi
  constructor
  · apply hinscribed K hK.isClosed hInt
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact mem_iUnion.mpr ⟨(kite, reflected, i), segmentLine_eq_zero_of_mem hi⟩
  · apply subset_closedBall_of_frontier_subset hK 0 hR
    intro p hp
    obtain ⟨i, hi⟩ := heach hp
    exact (convex_closedBall (0 : Plane) R).segment_subset
      (hvertices (mem_range_self (kite, reflected, i)))
      (hvertices (mem_range_self (kite, reflected, i + 1))) hi

/-- The kite and dart tilings in the problem have common positive inner and
outer radii in the metric used by the observation windows. -/
public theorem penrose_uniformTileBounds {T : PlaneTiling} (h : IsPenroseP2 T) :
    Nonempty (UniformTileBounds T) := by
  classical
  obtain ⟨_, short, mark, hshort, htiles⟩ := h
  choose kite reflected c s hs₀ hnorm reindex hcycle hvertex _ using
    (fun i => markedPenroseTile_chart (T.tile i) hshort (htiles i))
  let F (i : T.Cell) := cartesianSimilarity (c i) (s i) (hs₀ i)
  let E (i : T.Cell) := (F i).toContinuousAffineEquiv.toHomeomorph
  let K (i : T.Cell) := (E i).symm '' (T.tile i).region
  have hcompact (i : T.Cell) : IsCompact (K i) :=
    (region_isCompact T i).image (E i).symm.continuous
  have hint (i : T.Cell) : (_root_.interior (K i)).Nonempty := by
    rw [← (E i).symm.image_interior, image_nonempty, ← closure_nonempty_iff, (T.tile i).regularRegion]
    exact tile_region_nonempty _
  have hbd (i : T.Cell) : frontier (K i) = (penrosePolygon (kite i) (reflected i)).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) (kite i) (reflected i) (F i)
      (reindex i) (hcycle i) (hvertex i)
  obtain ⟨δ, hδ, R, hR, hb⟩ := penrose_reference_bounds
  have hex (i : T.Cell) : ∃ p : Plane, Metric.ball p δ ⊆ _root_.interior (K i) :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).1
  have houter (i : T.Cell) : K i ⊆ Metric.closedBall 0 R :=
    (hb (kite i) (reflected i) (K i) (hcompact i) (hint i) (hbd i)).2
  choose p hball using hex
  have hcenter (i : T.Cell) : p i ∈ K i :=
    interior_subset (hball i (Metric.mem_ball_self hδ))
  have himage (i : T.Cell) : (T.tile i).region = E i '' K i := by
    symm
    change E i '' ((E i).symm '' (T.tile i).region) = _
    rw [image_image]
    simp
  have hmetric (i : T.Cell) (x y : Plane) :
      dist (E i x) (E i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (E i x) (E i y) := by
    change dist (F i x) (F i y) ≤ 2 * short * dist x y ∧
      short * dist x y ≤ 2 * dist (F i x) (F i y)
    simpa only [hnorm i] using cartesianSimilarity_dist (c i) (s i) (hs₀ i) x y
  refine ⟨{
    innerRadius := short * δ / 2
    outerRadius := 4 * short * R
    inner_pos := by positivity
    outer_pos := by positivity
    center := fun i => E i (p i)
    inner_subset := ?_
    subset_outer := ?_ }⟩
  · intro i x hx
    obtain ⟨q, rfl⟩ := (E i).surjective x
    rw [himage, ← (E i).image_interior]
    refine ⟨q, hball i ?_, rfl⟩
    rw [Metric.mem_ball] at hx ⊢
    have hh := (hmetric i q (p i)).2
    exact (mul_lt_mul_iff_right₀ hshort).mp (by linarith)
  · intro i x hx
    rw [himage] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hdist : dist q (p i) ≤ 2 * R := by
      have hq' := houter i hq
      have hp' := houter i (hcenter i)
      rw [Metric.mem_closedBall] at hq' hp'
      linarith [dist_triangle q 0 (p i), dist_comm (0 : Plane) (p i)]
    apply (hmetric i q (p i)).1.trans
    calc
      2 * short * dist q (p i) ≤ (2 * short) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 4 * short * R := by ring

#print axioms markedPenroseTile_chart
#print axioms markedPenroseTile_chart_frontier
#print axioms penrose_uniformTileBounds

end MO407222

end MO407222_PenroseGeometry

/-! ## MO407222_PenroseRegions -/

section MO407222_PenroseRegions

/-! Exact regions of the normalized kite and dart. -/

open Set OMA.S_mo_407222

namespace MO407222

open Square

@[expose] public noncomputable def horizontalShear (m : ℝ) : Plane ≃ₜ Plane where
  toFun p := (p.1 + m * |p.2|, p.2)
  invFun p := (p.1 - m * |p.2|, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[expose] public def linearShear (m : ℝ) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ ℝ ℝ + m • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

public theorem shear_image_hull (m : ℝ) {S : Set Plane}
    (h : (∀ p ∈ S, 0 ≤ p.2) ∨ (∀ p ∈ S, p.2 ≤ 0)) :
    horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
  have step (m' : ℝ) (he : EqOn (horizontalShear m) (linearShear m') (convexHull ℝ S)) :
      horizontalShear m '' convexHull ℝ S = convexHull ℝ (horizontalShear m '' S) := by
    rw [he.image_eq, (linearShear m').image_convexHull, (he.mono (subset_convexHull ℝ S)).image_eq]
  rcases h with h | h
  · apply step m
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Ici (0 : ℝ) :=
      convexHull_min h ((convex_Ici _).linear_preimage _)
    intro p hp
    have h2 : 0 ≤ p.2 := by simpa using hs hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + m * p.2, p.2)
    rw [abs_of_nonneg h2]
  · apply step (-m)
    have hs : convexHull ℝ S ⊆ LinearMap.snd ℝ ℝ ℝ ⁻¹' Iic (0 : ℝ) :=
      convexHull_min h ((convex_Iic _).linear_preimage _)
    intro p hp
    have h2 : p.2 ≤ 0 := by simpa using hs hp
    change (p.1 + m * |p.2|, p.2) = (p.1 + -m * p.2, p.2)
    rw [abs_of_nonpos h2, mul_neg, neg_mul]

@[expose] public noncomputable def wingShearAmount (kite : Bool) : ℝ :=
  (penroseAxis kite / 2 - penroseWingX) / penroseWingY

@[expose] public noncomputable def diamondHeight (reflected : Bool) : ℝ :=
  if reflected then -penroseWingY else penroseWingY

public theorem diamondHeight_ne_zero (reflected : Bool) : diamondHeight reflected ≠ 0 := by
  cases reflected
  · exact penroseWingY_pos.ne'
  · exact neg_ne_zero.mpr penroseWingY_pos.ne'

@[expose] public noncomputable def diamondChart (kite reflected : Bool) : Plane ≃ᵃ[ℝ] Plane :=
  ((LinearEquiv.prodCongr
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (-(penroseAxis kite / 2)) (by
        exact neg_ne_zero.mpr (div_pos (penroseAxis_pos kite) (by norm_num)).ne')))
      (Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 (diamondHeight reflected) (diamondHeight_ne_zero reflected)))).toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ Plane (penroseAxis kite / 2, 0))

public theorem diamondChart_apply (kite reflected : Bool) (p : Plane) :
    diamondChart kite reflected p =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1, diamondHeight reflected * p.2) := by
  change (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * p.1,
    0 + diamondHeight reflected * p.2) = _
  rw [zero_add]

public theorem shear_penroseVertex (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) (penroseVertex kite reflected i) =
      diamondChart kite reflected (sqV i) := by
  have hy := penroseWingY_pos
  have hterm : wingShearAmount kite * penroseWingY = penroseAxis kite / 2 - penroseWingX := by
    unfold wingShearAmount
    exact div_mul_cancel₀ _ hy.ne'
  rw [diamondChart_apply]
  fin_cases i
  · change ((0 : ℝ) + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 1, diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · change (penroseWingX + wingShearAmount kite * |diamondHeight reflected|, diamondHeight reflected) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * 1)
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [hAbs, hterm]
    apply Prod.ext <;> simp
  · change (penroseAxis kite + wingShearAmount kite * |(0 : ℝ)|, (0 : ℝ)) =
      (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * (-1), diamondHeight reflected * 0)
    apply Prod.ext <;> simp
  · have h : (if reflected then penroseWingY else -penroseWingY) = -diamondHeight reflected := by
      cases reflected <;> simp [diamondHeight]
    change (penroseWingX + wingShearAmount kite * |if reflected then penroseWingY else -penroseWingY|,
      if reflected then penroseWingY else -penroseWingY) =
        (penroseAxis kite / 2 + (-(penroseAxis kite / 2)) * 0, diamondHeight reflected * (-1))
    have hAbs : |diamondHeight reflected| = penroseWingY := by
      cases reflected <;> simp [diamondHeight, abs_of_pos hy]
    rw [h, abs_neg, hAbs, hterm]
    apply Prod.ext <;> simp

public theorem shear_penrose_edge (kite reflected : Bool) (i : Fin 4) :
    horizontalShear (wingShearAmount kite) '' (penrosePolygon kite reflected).edgeSet ℝ i =
      diamondChart kite reflected '' sqPoly.edgeSet ℝ i := by
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    (diamondChart kite reflected).toAffineMap '' segment ℝ (sqV i) (sqV (finRotate 4 i))
  rw [image_segment]
  change horizontalShear (wingShearAmount kite) '' segment ℝ (penroseVertex kite reflected i)
      (penroseVertex kite reflected (finRotate 4 i)) =
    segment ℝ (diamondChart kite reflected (sqV i)) (diamondChart kite reflected (sqV (finRotate 4 i)))
  rw [← shear_penroseVertex, ← shear_penroseVertex, ← convexHull_pair, ← convexHull_pair]
  have h :
      (0 ≤ (penroseVertex kite reflected i).2 ∧ 0 ≤ (penroseVertex kite reflected (finRotate 4 i)).2) ∨
      ((penroseVertex kite reflected i).2 ≤ 0 ∧ (penroseVertex kite reflected (finRotate 4 i)).2 ≤ 0) := by
    have hy := penroseWingY_pos.le
    have rot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
    have rot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
    have rot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
    have rot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
    fin_cases i <;> cases reflected <;> simp [rot₀, rot₁, rot₂, rot₃, hy]
  rw [shear_image_hull]
  · rw [image_pair]
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by rintro p (rfl | rfl); exacts [h₁, h₂])
    · exact Or.inr (by rintro p (rfl | rfl); exacts [h₁, h₂])

public theorem shear_region_eq_diamond {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    horizontalShear (wingShearAmount kite) '' K = diamondChart kite reflected '' sqReg := by
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let P := E '' sqReg
  change H '' K = P
  have hQreg : closure (_root_.interior (H '' K)) = H '' K := by
    rw [← H.image_interior, ← H.image_closure, hreg]
  have hPreg : closure (_root_.interior P) = P := by
    rw [← E.image_interior, ← E.image_closure, sqReg_closure_interior]
  have hPint : (_root_.interior P).Nonempty := by
    rw [← E.image_interior, image_nonempty]
    exact ⟨0, sqReg_zero_mem_interior⟩
  have hPc : IsCompact P :=
    (Metric.isCompact_of_isClosed_isBounded sqReg_closed sqReg_bounded).image E.continuous
  have hPconv : Convex ℝ P := sqReg_convex.affine_image F.toAffineMap
  have hboundaries : frontier (H '' K) = frontier P := by
    rw [← H.image_frontier, ← E.image_frontier, hfront, sqReg_boundary, Polygon.boundary,
      Polygon.boundary, image_iUnion, image_iUnion]
    exact congrArg (fun g : Fin 4 → Set Plane => ⋃ i, g i) (funext (shear_penrose_edge kite reflected))
  exact eq_of_frontier_eq_of_convex (hK.image H.continuous).isClosed hQreg
    (hK.image H.continuous).isBounded (hne.image H) hPc.isClosed hPconv hPint hPc.isBounded
    hPreg hboundaries

public theorem diamond_half_mem {p : Plane} {s : ℝ} (hs : s ^ 2 = 1)
    (hp : p ∈ sqReg) (hside : 0 ≤ s * p.2) :
    p ∈ convexHull ℝ ({(1, 0), (0, s), (-1, 0)} : Set Plane) := by
  let y := s * p.2
  have hsAbs : |s| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs, hs, one_pow])
  have hy : y = |p.2| := by
    change s * p.2 = |p.2|
    rw [← abs_of_nonneg hside, abs_mul, hsAbs, one_mul]
  have hxy : |p.1| + y ≤ 1 := by
    rw [hy, abs_add_abs_eq_max]
    exact max_le hp.1 hp.2
  let a := (1 - y + p.1) / 2
  let b := (1 - y - p.1) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [neg_abs_le p.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [le_abs_self p.1]
  refine mem_convexHull_of_exists_fintype ![a, y, b] ![(1, 0), (0, s), (-1, 0)] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ha
    · exact hside
    · exact hb
  · rw [Fin.sum_univ_three]
    change a + y + b = 1
    dsimp [a, b]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change a • ((1, 0) : Plane) + y • (0, s) + b • (-1, 0) = p
    apply Prod.ext
    · change a * 1 + y * 0 + b * (-1) = p.1
      dsimp [a, b]
      ring
    · change a * 0 + y * s + b * 0 = p.2
      dsimp [y]
      linear_combination p.2 * hs

public theorem sqReg_eq_two_triangles :
    sqReg = convexHull ℝ ({sqV 0, sqV 1, sqV 2} : Set Plane) ∪
      convexHull ℝ ({sqV 0, sqV 3, sqV 2} : Set Plane) := by
  apply Subset.antisymm
  · intro p hp
    rcases le_total 0 p.2 with h | h
    · exact Or.inl (diamond_half_mem (s := 1) (by norm_num) hp (by simpa only [one_mul] using h))
    · exact Or.inr (diamond_half_mem (s := -1) (by norm_num) hp (by linarith))
  · apply union_subset <;> apply convexHull_min _ sqReg_convex <;>
      rintro _ (rfl | rfl | rfl) <;> apply sqV_mem

/-- A reference tile is the union of the triangles on the two sides of its
symmetry diagonal. -/
@[expose] public noncomputable def penroseRegion (kite reflected : Bool) : Set Plane :=
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 1,
    penroseVertex kite reflected 2} : Set Plane) ∪
  convexHull ℝ ({penroseVertex kite reflected 0, penroseVertex kite reflected 3,
    penroseVertex kite reflected 2} : Set Plane)

public theorem shear_reference_region (kite reflected : Bool) :
    horizontalShear (wingShearAmount kite) '' penroseRegion kite reflected =
      diamondChart kite reflected '' sqReg := by
  let V := penroseVertex kite reflected
  let H := horizontalShear (wingShearAmount kite)
  let F := diamondChart kite reflected
  have hhalf (j : Fin 4) :
      H '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
        F '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane) := by
    have hsign : (∀ p ∈ ({V 0, V j, V 2} : Set Plane), 0 ≤ p.2) ∨
        (∀ p ∈ ({V 0, V j, V 2} : Set Plane), p.2 ≤ 0) := by
      rcases le_total 0 (V j).2 with hj | hj
      · left
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
      · right
        rintro _ (rfl | rfl | rfl)
        · exact le_refl _
        · exact hj
        · exact le_refl _
    change horizontalShear (wingShearAmount kite) '' convexHull ℝ ({V 0, V j, V 2} : Set Plane) =
      F.toAffineMap '' convexHull ℝ ({sqV 0, sqV j, sqV 2} : Set Plane)
    rw [shear_image_hull _ hsign, F.toAffineMap.image_convexHull,
      image_insert_eq, image_pair, image_insert_eq, image_pair]
    exact congrArg (convexHull ℝ) (by
      change ({H (V 0), H (V j), H (V 2)} : Set Plane) = {F (sqV 0), F (sqV j), F (sqV 2)}
      simp only [H, V, F, shear_penroseVertex])
  change H '' (convexHull ℝ ({V 0, V 1, V 2} : Set Plane) ∪
    convexHull ℝ ({V 0, V 3, V 2} : Set Plane)) = F '' sqReg
  rw [sqReg_eq_two_triangles, image_union, image_union, hhalf 1, hhalf 3]

public theorem penroseRegion_closedDisk (kite reflected : Bool) :
    Nonempty (penroseRegion kite reflected ≃ₜ ↥(windowBox 1)) := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  obtain ⟨D⟩ := sqReg_closedDisk
  exact ⟨(H.image _).trans ((Homeomorph.setCongr he).trans ((E.image _).symm.trans D))⟩

public theorem penroseRegion_regularClosed (kite reflected : Bool) :
    closure (_root_.interior (penroseRegion kite reflected)) = penroseRegion kite reflected := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_closure, H.image_interior, he, ← E.image_interior, ← E.image_closure, sqReg_closure_interior]

public theorem penroseRegion_boundary (kite reflected : Bool) :
    frontier (penroseRegion kite reflected) = (penrosePolygon kite reflected).boundary ℝ := by
  let H := horizontalShear (wingShearAmount kite)
  let E := (diamondChart kite reflected).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion kite reflected = E '' sqReg := shear_reference_region kite reflected
  apply H.injective.image_injective
  rw [H.image_frontier, he, ← E.image_frontier, sqReg_boundary, Polygon.boundary, Polygon.boundary,
    image_iUnion, image_iUnion]
  exact iUnion_congr fun i => (shear_penrose_edge kite reflected i).symm

public theorem penroseDart_midAxis_interior (r : Bool) :
    AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ) ∈
      _root_.interior (penroseRegion false r) := by
  let H := horizontalShear (wingShearAmount false)
  let E := (diamondChart false r).toContinuousAffineEquiv.toHomeomorph
  have he : H '' penroseRegion false r = E '' sqReg := shear_reference_region false r
  have hp : E 0 ∈ _root_.interior (E '' sqReg) := by
    rw [← E.image_interior]
    exact mem_image_of_mem E sqReg_zero_mem_interior
  have hm : H (AffineMap.lineMap (penroseVertex false r 0) (penroseVertex false r 2) (1 / 2 : ℝ)) = E 0 := by
    rw [AffineMap.lineMap_apply_module, penroseVertex_zero, penroseVertex_two, smul_zero, zero_add]
    change H ((1 / 2 : ℝ) • ((1, 0) : Plane)) = diamondChart false r 0
    rw [diamondChart_apply]
    apply Prod.ext <;> simp [H, horizontalShear, penroseAxis]
  rw [← hm, ← he, ← H.image_interior] at hp
  obtain ⟨p, hp, heq⟩ := hp
  rwa [H.injective heq] at hp

public theorem penroseVertex_injective (kite reflected : Bool) :
    Function.Injective (penroseVertex kite reflected) := by
  intro i j h
  have he := congrArg (horizontalShear (wingShearAmount kite)) h
  rw [shear_penroseVertex, shear_penroseVertex] at he
  exact sqV_injective ((diamondChart kite reflected).injective he)

public theorem collinear_triple_det_zero {a b c : Plane} (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (show a ∈ ({a,b,c} : Set Plane) by simp)).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  change (s*v.1+a.1-a.1)*(t*v.2+a.2-a.2) - (s*v.2+a.2-a.2)*(t*v.1+a.1-a.1) = 0
  ring

public theorem penroseVertex_genuineCorners (kite reflected : Bool) (i : Fin 4) :
    ¬ Collinear ℝ ({penroseVertex kite reflected i, penroseVertex kite reflected (finRotate 4 i),
      penroseVertex kite reflected (finRotate 4 (finRotate 4 i))} : Set Plane) := by
  intro hc
  have h := collinear_triple_det_zero hc
  have hx : 0 < penroseWingX := by unfold penroseWingX; positivity
  have hy : 0 < penroseWingY := penroseWingY_pos
  have ha : 0 < penroseAxis kite := penroseAxis_pos kite
  have hdiff : penroseAxis kite - penroseWingX ≠ 0 := by
    cases kite
    · have hh : 1 < penroseWingX := by unfold penroseWingX; linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
      exact (sub_neg.mpr hh).ne
    · have hh : penroseWingX < Real.goldenRatio := by
        unfold penroseWingX
        nlinarith [mul_pos Real.goldenRatio_pos (sub_pos.mpr Real.goldenRatio_lt_two)]
      exact (sub_pos.mpr hh).ne'
  have hrot₀ : finRotate 4 (0 : Fin 4) = 1 := by decide
  have hrot₁ : finRotate 4 (1 : Fin 4) = 2 := by decide
  have hrot₂ : finRotate 4 (2 : Fin 4) = 3 := by decide
  have hrot₃ : finRotate 4 (3 : Fin 4) = 0 := by decide
  fin_cases i <;> cases reflected <;>
    simp [hrot₀, hrot₁, hrot₂, hrot₃] at h <;>
    rcases h with h | h <;> first | exact hdiff h | linarith only [h, hx, hy, ha]

/-- Any compact regular closed region with the reference polygon frontier is
exactly the two-triangle kite or dart region. -/
public theorem penroseRegion_eq_of_frontier {K : Set Plane} (kite reflected : Bool)
    (hK : IsCompact K) (hne : K.Nonempty) (hreg : closure (_root_.interior K) = K)
    (hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ) :
    K = penroseRegion kite reflected :=
  (horizontalShear (wingShearAmount kite)).injective.image_injective
    ((shear_region_eq_diamond kite reflected hK hne hreg hfront).trans
      (shear_reference_region kite reflected).symm)

/-- Exact region identification for any chart matching the stored Penrose
cycle and vertices. -/
public theorem markedPenroseTile_chart_region (T : PlaneTiling) (i : T.Cell) (kite reflected : Bool)
    (F : Plane ≃ᵃ[ℝ] Plane) (e : Fin 4 ≃ Fin (T.tile i).sideCount)
    (hcycle : ∀ j, finRotate (T.tile i).sideCount (e j) = e (j + 1))
    (hvertex : ∀ j, (T.tile i).polygon (e j) = F (penroseVertex kite reflected j)) :
    (T.tile i).region = F '' penroseRegion kite reflected := by
  let E := F.toContinuousAffineEquiv.toHomeomorph
  let K := E.symm '' (T.tile i).region
  have hK : IsCompact K := (region_isCompact T i).image E.symm.continuous
  have hne : K.Nonempty := (tile_region_nonempty (T.tile i)).image E.symm
  have hreg : closure (_root_.interior K) = K := by
    rw [← E.symm.image_interior, ← E.symm.image_closure, (T.tile i).regularRegion]
  have hfront : frontier K = (penrosePolygon kite reflected).boundary ℝ :=
    markedPenroseTile_chart_frontier (T.tile i) kite reflected F e hcycle hvertex
  have hident := penroseRegion_eq_of_frontier kite reflected hK hne hreg hfront
  change (T.tile i).region = E '' penroseRegion kite reflected
  rw [← hident]
  change (T.tile i).region = E '' (E.symm '' (T.tile i).region)
  rw [image_image]
  simp

#print axioms markedPenroseTile_chart_region

end MO407222

end MO407222_PenroseRegions

/-! ## MO407222_PenroseAdjacency -/

section MO407222_PenroseAdjacency

/-! Local geometry at the reflex vertex of a dart.

The reference dart has short side one, reflex vertex `(1,0)`, and short edges
pointing at angles `±72°`.  We show that the point obtained by walking from the
reflex vertex in the direction opposite to one short edge stays inside the tile.
This is the geometric input for "a dart's short edge is glued to a kite": two
darts sharing a short edge with both reflex vertices at the same endpoint would
both contain that point. -/

open Set OMA.S_mo_407222

namespace MO407222

public theorem penroseWingX_gt_one : 1 < penroseWingX := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

public theorem penroseWingX_lt_three_halves : penroseWingX < 3 / 2 := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.goldenRatio_lt_two]

/-- `2 * wingX - 1 = φ`, the golden ratio again. -/
public theorem two_penroseWingX_sub_one : 2 * penroseWingX - 1 = Real.goldenRatio := by
  unfold penroseWingX
  nlinarith [Real.goldenRatio_sq]

/-- The point `(1,0) + t • (-(wingX-1), -wingY)` lies in the reference dart for
`0 < t < 1/2`.  It sits in the triangle with vertices `(0,0)`, `(1,0)`,
`(wingX,-wingY)`, just beyond the reflex vertex along the extension of the short
edge to `(wingX,wingY)`. -/
public theorem dart_reflex_point_mem_region {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) ∈ penroseRegion false false := by
  have hw1 : 1 < penroseWingX := penroseWingX_gt_one
  have hφ : 2 * penroseWingX - 1 = Real.goldenRatio := two_penroseWingX_sub_one
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  set α : ℝ := 2 * t * (penroseWingX - 1) with hαdef
  set β : ℝ := 1 - t * (2 * penroseWingX - 1) with hβdef
  have hα : 0 ≤ α := by rw [hαdef]; positivity
  have hβ : 0 ≤ β := by rw [hβdef]; nlinarith
  have hsum : α + β + t = 1 := by rw [hαdef, hβdef]; ring
  have hmem : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) ∈
      convexHull ℝ ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) := by
    have h := (convex_convexHull ℝ
      ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane)).sum_mem
      (t := Finset.univ) (w := ![α, β, t]) (z := ![0, (1, 0), (penroseWingX, -penroseWingY)])
      (by
        intro i _
        fin_cases i <;> simp [hα, hβ, ht0.le])
      (by simp [Fin.sum_univ_three, hsum])
      (by
        intro i _
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    convert h using 1
    simp [Fin.sum_univ_three]
  have hEq : α • (0 : Plane) + β • (1, 0) + t • (penroseWingX, -penroseWingY) =
      ((1 : ℝ) - t * (penroseWingX - 1), -t * penroseWingY) := by
    rw [hαdef, hβdef]
    apply Prod.ext
    · simp
      ring
    · simp
  have hset : ({(0 : Plane), (1, 0), (penroseWingX, -penroseWingY)} : Set Plane) =
      ({penroseVertex false false 0, penroseVertex false false 3,
        penroseVertex false false 2} : Set Plane) := by
    ext x
    simp [penroseVertex, penroseAxis]
    tauto
  rw [penroseRegion, ← hset]
  exact Or.inr (hEq ▸ hmem)

#print axioms dart_reflex_point_mem_region

end MO407222

end MO407222_PenroseAdjacency
