/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.VertexPancyclicSplit
import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleTheorem

/-! # Vertex-pancyclicity of bounded-composition layers

Every vertex of a positive proper bounded-composition layer of dimension at
least three lies on a cycle of every length from three to the number of
vertices.

The proof is one strong induction on the total capacity, covering three bins
and four or more bins together.  Given a vertex `v`, split at a bin `i` with
`v_i ≥ 1`, so that `v` lies in the upper half `x_i ≥ 1`: short cycles through
`v` come from the induction hypothesis on the upper half, and every longer
cycle contains the whole upper half.  If some bin has capacity at least two,
split there, after passing to the complement `x ↦ a - x` when `v` is zero in
that bin.  If every capacity is one, split at any bin where `v` is one.

The lower half, and the spanning paths of the upper half, need no induction:
they are read off the pancyclicity theorem and Theorems 1.2 and 1.3.

`vertexPancyclic_four`, at the end of the file, is the printed proof of
Theorem 1.4 with four or more bins.  Its induction stays in dimension at least
four, so it needs neither the three-bin classification nor its finite check:
the upper half's spanning paths come from Theorem 1.2 and the lower half's
paths from a Hamilton cycle given by Theorem 1.1.  The paper treats three bins
by a theorem of Gordon, Orlovich and Werner, which is not formalized; with
three bins `vertexPancyclic` is the formal route.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The induction hypothesis: vertex-pancyclicity at smaller total capacity. -/
def VertexPancyclicBelow (total : Nat) : Prop :=
  ∀ smaller : Nat, smaller < total →
    ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = smaller →
      layer.PositiveCapacities → layer.ProperRank → 3 ≤ layer.dimension →
      layer.VertexPancyclic

/-- Pancyclicity is known at every total capacity. -/
theorem pancyclicBelow_all (total : Nat) : PancyclicBelow total :=
  fun _ _ layer _ hpositive hproper hdimension =>
    pancyclic layer hpositive hproper hdimension

/-- A proper layer with one zero-capacity bin and at least three positive
ones is vertex-pancyclic once the layer with that bin deleted is. -/
theorem zeroCoordinate_vertexPancyclic {total n : Nat}
    (ih : VertexPancyclicBelow total) (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (hn : 3 ≤ n)
    (pivot : Fin (n + 1)) (hzero : layer.capacity pivot = 0)
    (haway : ∀ index : Fin n, 0 < layer.capacity (pivot.succAbove index))
    (hproper : layer.ProperRank) (htotal : layer.totalCapacity < total) :
    layer.VertexPancyclic := by
  have hreducedTotal :=
    deleteCoordinateLayer_totalCapacity layer hdimension pivot hzero
  have hreducedDimension :=
    deleteCoordinateLayer_dimension layer hdimension pivot
  exact (deleteZeroCoordinateGraphIso layer hdimension pivot hzero).symm.vertexPancyclic
    (ih _ (by rw [hreducedTotal]; exact htotal) _ rfl
      (deleteCoordinateLayer_positiveCapacities layer hdimension pivot haway)
      (deleteCoordinateLayer_properRank layer hdimension pivot hzero hproper)
      (by omega))

/-- The half `x_i = 0` of a positive layer of dimension at least three has
paths on every admissible number of vertices. -/
theorem lowerLayer_hasAllPathLengths (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : 3 ≤ layer.dimension)
    (c : LayerCut layer) (hcut : c.cut = 0) :
    c.lowerLayer.HasAllPathLengths := by
  by_cases hthree : layer.dimension = 3
  · exact lowerLayer_hasAllPathLengths_planar layer hthree c hcut
  · obtain ⟨n, hn⟩ : ∃ n, layer.dimension = n + 1 :=
      ⟨layer.dimension - 1, by omega⟩
    obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (n + 1), pivot.1 = c.coordinate :=
      ⟨⟨c.coordinate, by have := c.coordinate_lt_dimension; omega⟩, rfl⟩
    by_cases hempty : c.lowerLayer.vertices = []
    · intro count hone hcount
      rw [hempty] at hcount
      simp at hcount
      omega
    · obtain ⟨witness, hwitness⟩ := List.exists_mem_of_ne_nil _ hempty
      by_cases hsingleton : c.lowerLayer.IsSingleton
      · exact hasAllPathLengths_of_isSingleton _ hsingleton
      · have hlowerProper :=
          properRank_of_not_isSingleton_of_isVertex c.lowerLayer witness
            hwitness hsingleton
        have hzero : c.lowerLayer.capacity pivot = 0 := by
          rw [hpivot, c.lowerLayer_capacity_self, hcut]
        have haway : ∀ index : Fin n,
            0 < c.lowerLayer.capacity (pivot.succAbove index) := by
          intro index
          rw [c.lowerLayer_capacity_of_ne _ (by
            intro hequal
            exact Fin.succAbove_ne pivot index
              (Fin.ext (hequal.trans hpivot.symm)))]
          exact hpositive ⟨(pivot.succAbove index).1, by
            have := (pivot.succAbove index).isLt
            omega⟩
        obtain ⟨hpancyclic, hlength, _⟩ :=
          zeroCoordinate_reduction
            (pancyclicBelow_all (c.lowerLayer.totalCapacity + 1)) c.lowerLayer
            (c.lowerLayer_dimension.trans hn) (by omega) pivot hzero haway
            hlowerProper (Nat.lt_succ_self _)
        exact hasAllPathLengths_of_pancyclic _ hpancyclic hlength

/-- **Split at a bin of capacity at least two** that `v` occupies. -/
theorem cyclesThrough_of_big_bin {total : Nat} (ih : VertexPancyclicBelow total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (i : Nat) (hi : i < layer.dimension) (hcapacity : 2 ≤ layer.capacity i)
    (v : Vertex) (hv : layer.IsVertex v) (hvi : 1 ≤ layer.coordinate v i) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  have hcapacityTotal : layer.capacity i ≤ layer.totalCapacity :=
    getD_le_sum layer.capacities i
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, by omega⟩, rfl, rfl⟩
  apply cyclesThrough_of_split layer hpositive hdimension hproper.1 c hcut v hv
    (by rw [hcoordinate]; exact hvi)
  · intro htwo
    have hupperRank : c.upperLayer.rank = layer.rank - 1 := by
      change layer.rank - c.cut - 1 = layer.rank - 1
      omega
    have hupperTotal := c.upperLayer_totalCapacity
    rw [hcoordinate, hcut] at hupperTotal
    have hupperProper : c.upperLayer.ProperRank := by
      refine ⟨by omega, ?_⟩
      have := hproper.2
      omega
    have hupperDimension := c.upperLayer_dimension
    have hupperPositive :=
      upperLayer_positiveCapacities_of_cut_not_boundary layer c hpositive
        (by rw [hcoordinate, hcut]; omega)
    have hupperVertex : c.upperLayer.VertexPancyclic :=
      ih _ (by rw [← htotal]; exact c.upperLayer_totalCapacity_lt) _ rfl
        hupperPositive hupperProper (by omega)
    refine ⟨hupperVertex (c.translateUpper v)
      (c.upperLayer_isVertex_translateUpper v
        ⟨hv, by rw [hcoordinate, hcut]; omega⟩), ?_⟩
    intro p q hp hq hpq hpZero hqZero
    by_cases hthree : layer.dimension = 3
    · exact hasSpanningPath_of_distinct_zero c.upperLayer hupperPositive
        hupperProper (hupperDimension.trans hthree) i (by omega) q p hq hp
        (Ne.symm hpq)
        (by rw [← hcoordinate]; exact hqZero)
        (by rw [← hcoordinate]; exact hpZero)
    · exact corollary_1_3 _ hupperPositive hupperProper (by omega) q p hq hp
        (Ne.symm hpq)
  · exact lowerLayer_hasAllPathLengths layer hpositive hdimension c hcut

/-- **Split at a bin of capacity one** that `v` occupies, when every
capacity is one and there are at least four bins. -/
theorem cyclesThrough_of_unit_bins {total : Nat}
    (ih : VertexPancyclicBelow total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension)
    (hones : ∀ j, j < layer.dimension → layer.capacity j ≤ 1)
    (i : Nat) (hi : i < layer.dimension)
    (v : Vertex) (hv : layer.IsVertex v) (hvi : 1 ≤ layer.coordinate v i) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  obtain ⟨n, hn⟩ : ∃ n, layer.dimension = n + 1 :=
    ⟨layer.dimension - 1, by omega⟩
  have hcapacityPositive : 0 < layer.capacity i := hpositive ⟨i, hi⟩
  have hone : layer.capacity i = 1 := by
    have := hones i hi
    omega
  have hcapacityTotal : layer.capacity i ≤ layer.totalCapacity :=
    getD_le_sum layer.capacities i
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, hcapacityPositive⟩, rfl, rfl⟩
  obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (n + 1), pivot.1 = c.coordinate :=
    ⟨⟨c.coordinate, by have := c.coordinate_lt_dimension; omega⟩, rfl⟩
  apply cyclesThrough_of_split layer hpositive (by omega) hproper.1 c hcut v hv
    (by rw [hcoordinate]; exact hvi)
  · intro htwo
    have hupperRank : c.upperLayer.rank = layer.rank - 1 := by
      change layer.rank - c.cut - 1 = layer.rank - 1
      omega
    have hupperTotal := c.upperLayer_totalCapacity
    rw [hcoordinate, hcut] at hupperTotal
    have hupperProper : c.upperLayer.ProperRank := by
      refine ⟨by omega, ?_⟩
      have := hproper.2
      omega
    have hupperDimension := c.upperLayer_dimension
    have hupperLt : c.upperLayer.totalCapacity < total := by
      rw [← htotal]
      exact c.upperLayer_totalCapacity_lt
    have hzero : c.upperLayer.capacity pivot = 0 := by
      rw [hpivot, c.upperLayer_capacity_self, hcoordinate, hcut]
      omega
    have haway : ∀ index : Fin n,
        0 < c.upperLayer.capacity (pivot.succAbove index) := by
      intro index
      rw [c.upperLayer_capacity_of_ne _ (by
        intro hequal
        exact Fin.succAbove_ne pivot index
          (Fin.ext (hequal.trans hpivot.symm)))]
      exact hpositive ⟨(pivot.succAbove index).1, by
        have := (pivot.succAbove index).isLt
        omega⟩
    have hupperVertex : c.upperLayer.VertexPancyclic :=
      zeroCoordinate_vertexPancyclic ih c.upperLayer
        (hupperDimension.trans hn) (by omega) pivot hzero haway
        hupperProper hupperLt
    obtain ⟨_, _, hconnected⟩ :=
      zeroCoordinate_reduction
        (pancyclicBelow_all (c.upperLayer.totalCapacity + 1)) c.upperLayer
        (hupperDimension.trans hn) (by omega) pivot hzero haway
        hupperProper (Nat.lt_succ_self _)
    have hupperConnected : c.upperLayer.HamiltonConnected := by
      apply hconnected
      by_cases hfive : 4 ≤ n
      · exact Or.inl hfive
      · right
        have hsum : layer.totalCapacity ≤ layer.dimension :=
          sum_le_length_of_getD_le_one layer.capacities hones
        have := hproper.2
        rw [hupperRank, hupperTotal]
        omega
    refine ⟨hupperVertex (c.translateUpper v)
      (c.upperLayer_isVertex_translateUpper v
        ⟨hv, by rw [hcoordinate, hcut]; omega⟩), ?_⟩
    intro p q hp hq hpq _ _
    exact hupperConnected q p hq hp (Ne.symm hpq)
  · exact lowerLayer_hasAllPathLengths layer hpositive (by omega) c hcut

/-- **Rank one.**  The upper half of the split at a bin that `v` occupies is
the single word `v`. -/
theorem cyclesThrough_of_rank_one (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : 3 ≤ layer.dimension)
    (hrank : layer.rank = 1) (i : Nat) (hi : i < layer.dimension)
    (v : Vertex) (hv : layer.IsVertex v) (hvi : 1 ≤ layer.coordinate v i) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, hpositive ⟨i, hi⟩⟩, rfl, rfl⟩
  apply cyclesThrough_of_split layer hpositive hdimension (by omega) c hcut v hv
    (by rw [hcoordinate]; exact hvi)
  · intro htwo
    omega
  · exact lowerLayer_hasAllPathLengths layer hpositive hdimension c hcut

/-- The triangle `Γ((1,1,1),2)`: every vertex is on the three-cycle. -/
theorem vertexPancyclic_ones_two :
    ({ capacities := [1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).VertexPancyclic := by
  intro v hv k hthree hk
  have hlength :
      ({ capacities := [1, 1, 1], rank := 2 } :
        BoundedCompositionLayer).vertices.length = 3 := by
    decide
  have hall : ∀ w ∈ ({ capacities := [1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).vertices,
      w ∈ [[0, 1, 1], [1, 0, 1], [1, 1, 0]] := by
    decide
  rw [hlength] at hk
  have hk' : k = 3 := by omega
  subst hk'
  refine ⟨[[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0, 1, 1], [1, 1, 0], rfl,
    by decide, hall v hv, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [IsVertex]
    decide
  · simp only [ListConsecutive, and_true]
    constructor <;>
      (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
  · simp only [Adjacent, IsVertex, UnitTransfer]
    decide

/-- One step of the induction on the total capacity. -/
theorem vertexPancyclic_step {total : Nat} (ih : VertexPancyclicBelow total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.VertexPancyclic := by
  intro v hv
  have hvLength := layer.isVertex_length v hv
  by_cases hbig : ∃ i, i < layer.dimension ∧ 2 ≤ layer.capacity i
  · obtain ⟨i, hi, hcapacity⟩ := hbig
    by_cases hvi : 1 ≤ layer.coordinate v i
    · exact cyclesThrough_of_big_bin ih layer htotal hpositive hproper
        hdimension i hi hcapacity v hv hvi
    · have hrankLe : layer.rank ≤ layer.totalCapacity := hproper.2.le
      have hcomplement :=
        cyclesThrough_of_big_bin ih layer.globalComplement htotal
          (globalComplement_positiveCapacities layer hpositive)
          (globalComplement_properRank layer hproper) hdimension i hi
          hcapacity (layer.complementWord v)
          (isVertex_complementWord_anyDim layer v hv)
          (by
            rw [coordinate_complementWord_anyDim layer v i hvLength]
            omega)
      intro k hthree hk
      have hcycle :=
        (complementGraphIso layer hrankLe).symm.hasCycleOfLengthThrough
          (hcomplement k hthree (by
            rw [← (complementGraphIso layer hrankLe).vertices_length]
            exact hk))
      have hback : (complementGraphIso layer hrankLe).symm.map
          (layer.complementWord v) = v :=
        (complementGraphIso layer hrankLe).left_inv v hv
      rwa [hback] at hcycle
  · have hones : ∀ j, j < layer.dimension → layer.capacity j ≤ 1 := by
      intro j hj
      by_contra hnot
      exact hbig ⟨j, hj, by omega⟩
    have hsum := ((layer.isVertex_iff_forall₂ v).mp hv).2
    obtain ⟨i, hvi⟩ := exists_pos_getD_of_sum_pos v (by
      have := hproper.1
      omega)
    have hi : i < layer.dimension := by
      have := lt_length_of_getD_pos v i hvi
      omega
    by_cases hfour : 4 ≤ layer.dimension
    · exact cyclesThrough_of_unit_bins ih layer htotal hpositive hproper hfour
        hones i hi v hv hvi
    · have hthree : layer.dimension = 3 := by omega
      by_cases hone : layer.rank = 1
      · exact cyclesThrough_of_rank_one layer hpositive hdimension hone i hi
          v hv hvi
      · rcases List.length_eq_three.mp hthree with ⟨a, b, c, hcapacities⟩
        have ha := hpositive ⟨0, by omega⟩
        have hb := hpositive ⟨1, by omega⟩
        have hc := hpositive ⟨2, by omega⟩
        have ha' := hones 0 (by omega)
        have hb' := hones 1 (by omega)
        have hc' := hones 2 (by omega)
        have hrankPositive := hproper.1
        have hrankTotal := hproper.2
        simp only [capacity, totalCapacity, hcapacities,
          List.getD_cons_zero, List.getD_cons_succ, List.sum_cons,
          List.sum_nil] at ha hb hc ha' hb' hc' hrankTotal
        have haOne : a = 1 := by omega
        have hbOne : b = 1 := by omega
        have hcOne : c = 1 := by omega
        have hrankTwo : layer.rank = 2 := by omega
        have hlayer : layer = { capacities := [1, 1, 1], rank := 2 } := by
          cases layer
          simp_all
        subst hlayer
        exact vertexPancyclic_ones_two v hv

/-- **Theorem VP (vertex-pancyclicity).**  In a positive proper
bounded-composition layer of dimension at least three, every vertex lies on
a cycle of every length from three to the number of vertices. -/
theorem vertexPancyclic (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.VertexPancyclic := by
  have hmain : ∀ total : Nat, ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = total →
      layer.PositiveCapacities → layer.ProperRank → 3 ≤ layer.dimension →
      layer.VertexPancyclic := by
    intro total
    induction total using Nat.strong_induction_on with
    | _ total ih =>
        intro layer htotal hpositive hproper hdimension
        exact vertexPancyclic_step ih layer htotal hpositive hproper hdimension
  exact hmain layer.totalCapacity layer rfl hpositive hproper hdimension

/-! Non-vacuity: the hypotheses hold at `Γ((1,1,1,1),2)`, the octahedron, so
each of its six vertices lies on cycles of lengths three through six. -/

example :
    ({ capacities := [1, 1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).VertexPancyclic := by
  apply vertexPancyclic
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide

example :
    ({ capacities := [1, 1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).HasCycleOfLengthThrough [1, 0, 0, 1] 5 := by
  have hlength :
      ({ capacities := [1, 1, 1, 1], rank := 2 } :
        BoundedCompositionLayer).vertices.length = 6 := by
    decide
  refine vertexPancyclic _ ?_ ?_ ?_ [1, 0, 0, 1] ?_ 5 (by omega)
    (by rw [hlength]; omega)
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide
  · simp only [IsVertex]
    decide

/-- A cycle written out: the triangle `Γ((1,1,1),2)` through `(1,0,1)`. -/
example :
    ({ capacities := [1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).HasCycleOfLengthThrough [1, 0, 1] 3 := by
  refine ⟨[[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0, 1, 1], [1, 1, 0], rfl,
    by decide, by decide, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [IsVertex]
    decide
  · simp only [ListConsecutive, and_true]
    constructor <;>
      (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
  · simp only [Adjacent, IsVertex, UnitTransfer]
    decide

/-! ## Four or more bins, without the three-bin classification

The printed proof of Theorem 1.4 with four or more bins.  It is the split of
`vertexPancyclic_step`, with three changes: the induction stays in dimension
at least four, the spanning paths of the upper half come from Theorem 1.2
alone, and the lower half needs only a Hamilton cycle, from Theorem 1.1, whose
prefixes are paths on every number of vertices.  The one upper half with three
bins is a triangle, `Γ((1,1,1),1)` or `Γ((1,1,1),2)`. -/

/-- The induction hypothesis in dimension at least four. -/
def VertexPancyclicBelowFour (total : Nat) : Prop :=
  ∀ smaller : Nat, smaller < total →
    ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = smaller →
      layer.PositiveCapacities → layer.ProperRank → 4 ≤ layer.dimension →
      layer.VertexPancyclic

/-- Theorem 1.1 in the form used here: Lemma 3.1 with three bins, and
Theorem 1.2 with a closing edge with more. -/
theorem hasHamiltonCycle_of_three_le (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.HasHamiltonCycle := by
  by_cases hthree : layer.dimension = 3
  · exact short_threeBin_cycle layer hpositive hproper hthree
  · exact hasHamiltonCycle_of_hamiltonConnected layer hpositive hproper hdimension
      (corollary_1_3_short layer hpositive hproper (by omega))

/-- The half `x_i = 0` of a positive layer of dimension at least four has
paths on every admissible number of vertices: it is empty, a single vertex,
or a layer with at least three positive bins and a Hamilton cycle. -/
theorem lowerLayer_hasAllPathLengths_four (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hfour : 4 ≤ layer.dimension)
    (c : LayerCut layer) (hcut : c.cut = 0) :
    c.lowerLayer.HasAllPathLengths := by
  obtain ⟨n, hn⟩ : ∃ n, layer.dimension = n + 1 :=
    ⟨layer.dimension - 1, by omega⟩
  obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (n + 1), pivot.1 = c.coordinate :=
    ⟨⟨c.coordinate, by have := c.coordinate_lt_dimension; omega⟩, rfl⟩
  by_cases hempty : c.lowerLayer.vertices = []
  · intro count hone hcount
    rw [hempty] at hcount
    simp at hcount
    omega
  · obtain ⟨witness, hwitness⟩ := List.exists_mem_of_ne_nil _ hempty
    by_cases hsingleton : c.lowerLayer.IsSingleton
    · exact hasAllPathLengths_of_isSingleton _ hsingleton
    · have hlowerProper :=
        properRank_of_not_isSingleton_of_isVertex c.lowerLayer witness
          hwitness hsingleton
      have hzero : c.lowerLayer.capacity pivot = 0 := by
        rw [hpivot, c.lowerLayer_capacity_self, hcut]
      have haway : ∀ index : Fin n,
          0 < c.lowerLayer.capacity (pivot.succAbove index) := by
        intro index
        rw [c.lowerLayer_capacity_of_ne _ (by
          intro hequal
          exact Fin.succAbove_ne pivot index
            (Fin.ext (hequal.trans hpivot.symm)))]
        exact hpositive ⟨(pivot.succAbove index).1, by
          have := (pivot.succAbove index).isLt
          omega⟩
      have hlowerDimension : c.lowerLayer.dimension = n + 1 :=
        c.lowerLayer_dimension.trans hn
      have iso := deleteZeroCoordinateGraphIso c.lowerLayer hlowerDimension pivot hzero
      obtain ⟨start, finish, order, _, horder, _⟩ :=
        hasHamiltonCycle_of_three_le _
          (deleteCoordinateLayer_positiveCapacities _ hlowerDimension pivot haway)
          (deleteCoordinateLayer_properRank _ hlowerDimension pivot hzero hlowerProper)
          (by rw [deleteCoordinateLayer_dimension]; omega)
      obtain ⟨path, hpath⟩ := iso.symm.hasSpanningPath start finish ⟨order, horder⟩
      have hperm : path.Perm c.lowerLayer.vertices :=
        (List.perm_ext_iff_of_nodup hpath.2.2.2.2.1 c.lowerLayer.vertices_nodup).2
          hpath.2.2.2.2.2.2
      exact c.lowerLayer.hasAllPathLengths_of_order path hpath.2.2.2.2.1
        (fun w hw => (hpath.2.2.2.2.2.2 w).1 hw) hperm.length_eq.ge
        hpath.2.2.2.2.2.1

/-- The triangle `Γ((1,1,1),1)`: every vertex is on the three-cycle. -/
theorem vertexPancyclic_ones_one :
    ({ capacities := [1, 1, 1], rank := 1 } :
      BoundedCompositionLayer).VertexPancyclic := by
  intro v hv k hthree hk
  have hlength :
      ({ capacities := [1, 1, 1], rank := 1 } :
        BoundedCompositionLayer).vertices.length = 3 := by
    decide
  have hall : ∀ w ∈ ({ capacities := [1, 1, 1], rank := 1 } :
      BoundedCompositionLayer).vertices,
      w ∈ [[0, 0, 1], [0, 1, 0], [1, 0, 0]] := by
    decide
  rw [hlength] at hk
  have hk' : k = 3 := by omega
  subst hk'
  refine ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [0, 0, 1], [1, 0, 0], rfl,
    by decide, hall v hv, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [IsVertex]
    decide
  · simp only [ListConsecutive, and_true]
    constructor <;>
      (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
  · simp only [Adjacent, IsVertex, UnitTransfer]
    decide

/-- A three-vertex layer in which any two vertices are adjacent is
Hamilton-connected: the path runs through the third vertex. -/
theorem hamiltonConnected_of_triangle (layer : BoundedCompositionLayer)
    (a b c : Vertex) (hvertices : layer.vertices = [a, b, c])
    (hab : layer.Adjacent a b) (hbc : layer.Adjacent b c)
    (hca : layer.Adjacent c a) : layer.HamiltonConnected := by
  have hnodup : [a, b, c].Nodup := hvertices ▸ layer.vertices_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnodup
  obtain ⟨⟨hab', hac'⟩, hbc', -⟩ := hnodup
  have hmem : ∀ x, layer.IsVertex x ↔ x = a ∨ x = b ∨ x = c := by
    intro x
    change x ∈ layer.vertices ↔ _
    rw [hvertices]
    simp
  have hpath : ∀ x y z, layer.Adjacent x y → layer.Adjacent y z →
      x ≠ y → x ≠ z → y ≠ z →
      (∀ w, (w = x ∨ w = y ∨ w = z) ↔ (w = a ∨ w = b ∨ w = c)) →
      layer.HasSpanningPath x z := by
    intro x y z hxy hyz hxy' hxz' hyz' hcover
    refine ⟨[x, y, z], (hmem x).mpr ((hcover x).mp (Or.inl rfl)),
      (hmem z).mpr ((hcover z).mp (Or.inr (Or.inr rfl))), rfl, rfl, ?_, ?_, ?_⟩
    · simp [hxy', hxz', hyz']
    · simp only [ListConsecutive, and_true]
      exact ⟨hxy, hyz⟩
    · intro w
      rw [hvertices]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hcover w
  have hba := adjacent_symm_t2 hab
  have hcb := adjacent_symm_t2 hbc
  have hac := adjacent_symm_t2 hca
  intro start finish hstart hfinish hne
  rcases (hmem start).mp hstart with rfl | rfl | rfl <;>
    rcases (hmem finish).mp hfinish with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact hpath _ _ _ hac hcb hac' hab' (Ne.symm hbc') (fun w => by tauto)
  · exact hpath _ _ _ hab hbc hab' hac' hbc' (fun w => by tauto)
  · exact hpath _ _ _ hbc hca hbc' (Ne.symm hab') (Ne.symm hac') (fun w => by tauto)
  · exact absurd rfl hne
  · exact hpath _ _ _ hba hac (Ne.symm hab') hbc' hac' (fun w => by tauto)
  · exact hpath _ _ _ hcb hba (Ne.symm hbc') (Ne.symm hac') (Ne.symm hab') (fun w => by tauto)
  · exact hpath _ _ _ hca hab (Ne.symm hac') (Ne.symm hbc') hab' (fun w => by tauto)
  · exact absurd rfl hne

/-- A proper layer with three bins of capacity one is a triangle, so it is
vertex-pancyclic and Hamilton-connected. -/
theorem ones_three_facts (layer : BoundedCompositionLayer)
    (hcapacities : layer.capacities = [1, 1, 1]) (hproper : layer.ProperRank) :
    layer.VertexPancyclic ∧ layer.HamiltonConnected := by
  rcases layer with ⟨capacities, rank⟩
  simp only at hcapacities
  subst hcapacities
  have hrank : rank = 1 ∨ rank = 2 := by
    rcases hproper with ⟨hlow, hhigh⟩
    simp only [totalCapacity, List.sum_cons, List.sum_nil] at hhigh
    simp only at hlow
    omega
  rcases hrank with rfl | rfl
  · refine ⟨vertexPancyclic_ones_one, ?_⟩
    apply hamiltonConnected_of_triangle _ [0, 0, 1] [0, 1, 0] [1, 0, 0]
      (by decide)
    all_goals (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
  · refine ⟨vertexPancyclic_ones_two, ?_⟩
    apply hamiltonConnected_of_triangle _ [0, 1, 1] [1, 0, 1] [1, 1, 0]
      (by decide)
    all_goals (simp only [Adjacent, IsVertex, UnitTransfer]; decide)

/-- **Split at a bin of capacity at least two** that `v` occupies, with at
least four bins.  The upper half keeps every bin. -/
theorem cyclesThrough_of_big_bin_four {total : Nat}
    (ih : VertexPancyclicBelowFour total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension)
    (i : Nat) (hi : i < layer.dimension) (hcapacity : 2 ≤ layer.capacity i)
    (v : Vertex) (hv : layer.IsVertex v) (hvi : 1 ≤ layer.coordinate v i) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, by omega⟩, rfl, rfl⟩
  apply cyclesThrough_of_split layer hpositive (by omega) hproper.1 c hcut v hv
    (by rw [hcoordinate]; exact hvi)
  · intro htwo
    have hupperRank : c.upperLayer.rank = layer.rank - 1 := by
      change layer.rank - c.cut - 1 = layer.rank - 1
      omega
    have hupperTotal := c.upperLayer_totalCapacity
    rw [hcoordinate, hcut] at hupperTotal
    have hupperProper : c.upperLayer.ProperRank := by
      refine ⟨by omega, ?_⟩
      have := hproper.2
      omega
    have hupperDimension := c.upperLayer_dimension
    have hupperPositive :=
      upperLayer_positiveCapacities_of_cut_not_boundary layer c hpositive
        (by rw [hcoordinate, hcut]; omega)
    have hupperVertex : c.upperLayer.VertexPancyclic :=
      ih _ (by rw [← htotal]; exact c.upperLayer_totalCapacity_lt) _ rfl
        hupperPositive hupperProper (by omega)
    refine ⟨hupperVertex (c.translateUpper v)
      (c.upperLayer_isVertex_translateUpper v
        ⟨hv, by rw [hcoordinate, hcut]; omega⟩), ?_⟩
    intro p q hp hq hpq _ _
    exact corollary_1_3_short _ hupperPositive hupperProper (by omega) q p hq hp
      (Ne.symm hpq)
  · exact lowerLayer_hasAllPathLengths_four layer hpositive hfour c hcut

/-- **Split at a bin of capacity one** that `v` occupies, when every
capacity is one and there are at least four bins.  The upper half loses that
bin; with four bins it is a triangle. -/
theorem cyclesThrough_of_unit_bins_four {total : Nat}
    (ih : VertexPancyclicBelowFour total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension)
    (hones : ∀ j, j < layer.dimension → layer.capacity j ≤ 1)
    (i : Nat) (hi : i < layer.dimension)
    (v : Vertex) (hv : layer.IsVertex v) (hvi : 1 ≤ layer.coordinate v i) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  obtain ⟨n, hn⟩ : ∃ n, layer.dimension = n + 1 :=
    ⟨layer.dimension - 1, by omega⟩
  have hcapacityPositive : 0 < layer.capacity i := hpositive ⟨i, hi⟩
  have hone : layer.capacity i = 1 := by
    have := hones i hi
    omega
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, hcapacityPositive⟩, rfl, rfl⟩
  obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (n + 1), pivot.1 = c.coordinate :=
    ⟨⟨c.coordinate, by have := c.coordinate_lt_dimension; omega⟩, rfl⟩
  apply cyclesThrough_of_split layer hpositive (by omega) hproper.1 c hcut v hv
    (by rw [hcoordinate]; exact hvi)
  · intro htwo
    have hupperRank : c.upperLayer.rank = layer.rank - 1 := by
      change layer.rank - c.cut - 1 = layer.rank - 1
      omega
    have hupperTotal := c.upperLayer_totalCapacity
    rw [hcoordinate, hcut] at hupperTotal
    have hupperProper : c.upperLayer.ProperRank := by
      refine ⟨by omega, ?_⟩
      have := hproper.2
      omega
    have hupperDimension := c.upperLayer_dimension
    have hupperLt : c.upperLayer.totalCapacity < total := by
      rw [← htotal]
      exact c.upperLayer_totalCapacity_lt
    have hzero : c.upperLayer.capacity pivot = 0 := by
      rw [hpivot, c.upperLayer_capacity_self, hcoordinate, hcut]
      omega
    have hawayEq : ∀ index : Fin n,
        c.upperLayer.capacity (pivot.succAbove index) =
          layer.capacity (pivot.succAbove index) := by
      intro index
      rw [c.upperLayer_capacity_of_ne _ (by
        intro hequal
        exact Fin.succAbove_ne pivot index
          (Fin.ext (hequal.trans hpivot.symm)))]
    have haway : ∀ index : Fin n,
        0 < c.upperLayer.capacity (pivot.succAbove index) := by
      intro index
      rw [hawayEq]
      exact hpositive ⟨(pivot.succAbove index).1, by
        have := (pivot.succAbove index).isLt
        omega⟩
    have hupperDimension' : c.upperLayer.dimension = n + 1 :=
      hupperDimension.trans hn
    have iso := deleteZeroCoordinateGraphIso c.upperLayer hupperDimension' pivot hzero
    have hreducedPositive :=
      deleteCoordinateLayer_positiveCapacities c.upperLayer hupperDimension' pivot haway
    have hreducedProper :=
      deleteCoordinateLayer_properRank c.upperLayer hupperDimension' pivot hzero
        hupperProper
    have hreducedTotal :=
      deleteCoordinateLayer_totalCapacity c.upperLayer hupperDimension' pivot hzero
    have hfacts :
        c.upperLayer.VertexPancyclic ∧ c.upperLayer.HamiltonConnected := by
      by_cases hfive : 4 ≤ n
      · exact ⟨iso.symm.vertexPancyclic
          (ih _ (by rw [hreducedTotal]; exact hupperLt) _ rfl hreducedPositive
            hreducedProper (by rw [deleteCoordinateLayer_dimension]; exact hfive)),
          iso.symm.hamiltonConnected
            (corollary_1_3_short _ hreducedPositive hreducedProper
              (by rw [deleteCoordinateLayer_dimension]; exact hfive))⟩
      · have hthree : n = 3 := by omega
        subst hthree
        have hcapacities :
            (deleteCoordinateLayer c.upperLayer hupperDimension' pivot).capacities =
              [1, 1, 1] := by
          have hunit : ∀ index : Fin 3,
              c.upperLayer.capacity (pivot.succAbove index) = 1 := by
            intro index
            have hle := hones (pivot.succAbove index).1 (by
              have := (pivot.succAbove index).isLt
              omega)
            have hpos := haway index
            rw [hawayEq] at hpos ⊢
            omega
          simp only [deleteCoordinateLayer, List.ofFn_succ, List.ofFn_zero, hunit]
        obtain ⟨hreducedVertex, hreducedConnected⟩ :=
          ones_three_facts _ hcapacities hreducedProper
        exact ⟨iso.symm.vertexPancyclic hreducedVertex,
          iso.symm.hamiltonConnected hreducedConnected⟩
    refine ⟨hfacts.1 (c.translateUpper v)
      (c.upperLayer_isVertex_translateUpper v
        ⟨hv, by rw [hcoordinate, hcut]; omega⟩), ?_⟩
    intro p q hp hq hpq _ _
    exact hfacts.2 q p hq hp (Ne.symm hpq)
  · exact lowerLayer_hasAllPathLengths_four layer hpositive hfour c hcut

/-- One step of the induction on the total capacity, with at least four
bins. -/
theorem vertexPancyclic_four_step {total : Nat} (ih : VertexPancyclicBelowFour total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension) : layer.VertexPancyclic := by
  intro v hv
  have hvLength := layer.isVertex_length v hv
  by_cases hbig : ∃ i, i < layer.dimension ∧ 2 ≤ layer.capacity i
  · obtain ⟨i, hi, hcapacity⟩ := hbig
    by_cases hvi : 1 ≤ layer.coordinate v i
    · exact cyclesThrough_of_big_bin_four ih layer htotal hpositive hproper
        hfour i hi hcapacity v hv hvi
    · have hrankLe : layer.rank ≤ layer.totalCapacity := hproper.2.le
      have hcomplement :=
        cyclesThrough_of_big_bin_four ih layer.globalComplement htotal
          (globalComplement_positiveCapacities layer hpositive)
          (globalComplement_properRank layer hproper) hfour i hi
          hcapacity (layer.complementWord v)
          (isVertex_complementWord_anyDim layer v hv)
          (by
            rw [coordinate_complementWord_anyDim layer v i hvLength]
            omega)
      intro k hthree hk
      have hcycle :=
        (complementGraphIso layer hrankLe).symm.hasCycleOfLengthThrough
          (hcomplement k hthree (by
            rw [← (complementGraphIso layer hrankLe).vertices_length]
            exact hk))
      have hback : (complementGraphIso layer hrankLe).symm.map
          (layer.complementWord v) = v :=
        (complementGraphIso layer hrankLe).left_inv v hv
      rwa [hback] at hcycle
  · have hones : ∀ j, j < layer.dimension → layer.capacity j ≤ 1 := by
      intro j hj
      by_contra hnot
      exact hbig ⟨j, hj, by omega⟩
    have hsum := ((layer.isVertex_iff_forall₂ v).mp hv).2
    obtain ⟨i, hvi⟩ := exists_pos_getD_of_sum_pos v (by
      have := hproper.1
      omega)
    have hi : i < layer.dimension := by
      have := lt_length_of_getD_pos v i hvi
      omega
    exact cyclesThrough_of_unit_bins_four ih layer htotal hpositive hproper hfour
      hones i hi v hv hvi

/-- **Theorem 1.4 with four or more bins, by the printed proof.**  In a
positive proper bounded-composition layer of dimension at least four, every
vertex lies on a cycle of every length from three to the number of vertices.
The proof uses Theorems 1.1 and 1.2 and not the three-bin classification. -/
theorem vertexPancyclic_four (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension) : layer.VertexPancyclic := by
  have hmain : ∀ total : Nat, ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = total →
      layer.PositiveCapacities → layer.ProperRank → 4 ≤ layer.dimension →
      layer.VertexPancyclic := by
    intro total
    induction total using Nat.strong_induction_on with
    | _ total ih =>
        intro layer htotal hpositive hproper hfour
        exact vertexPancyclic_four_step ih layer htotal hpositive hproper hfour
  exact hmain layer.totalCapacity layer rfl hpositive hproper hfour

/-! Non-vacuity of the four-bin route at the octahedron `Γ((1,1,1,1),2)`. -/

example :
    ({ capacities := [1, 1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).VertexPancyclic := by
  apply vertexPancyclic_four
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
