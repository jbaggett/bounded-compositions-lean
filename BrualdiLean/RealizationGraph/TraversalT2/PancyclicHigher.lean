/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PancyclicSplit

/-! # Pancyclicity: the step for four or more bins

Strong induction on the total capacity.  Split at a bin of capacity at least
two if there is one, and at bin zero otherwise.  The upper half is
Hamilton-connected by Theorem 1.2 (or Corollary 7.2 for `(1,1,1)`), and
both halves are pancyclic by induction after a zero-capacity bin is deleted.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

theorem sum_le_length_of_getD_le_one (items : List Nat)
    (hitems : ∀ index, index < items.length → items.getD index 0 ≤ 1) :
    items.sum ≤ items.length := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      have hhead := hitems 0 (by simp)
      have htail := ih (fun index hindex => by
        simpa using hitems (index + 1) (by simpa using hindex))
      simp only [List.getD_cons_zero] at hhead
      simp only [List.sum_cons, List.length_cons]
      omega

/-- The induction hypothesis of the higher step, at smaller total capacity. -/
def PancyclicBelow (total : Nat) : Prop :=
  ∀ smaller : Nat, smaller < total →
    ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = smaller →
      layer.PositiveCapacities → layer.ProperRank → 3 ≤ layer.dimension →
      layer.Pancyclic

/-- A proper layer with exactly one zero-capacity bin and at least three
positive ones inherits everything from the layer with that bin deleted. -/
theorem zeroCoordinate_reduction {total n : Nat} (ih : PancyclicBelow total)
    (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (hn : 3 ≤ n)
    (pivot : Fin (n + 1)) (hzero : layer.capacity pivot = 0)
    (haway : ∀ index : Fin n, 0 < layer.capacity (pivot.succAbove index))
    (hproper : layer.ProperRank) (htotal : layer.totalCapacity < total) :
    layer.Pancyclic ∧ 3 ≤ layer.vertices.length ∧
      ((4 ≤ n ∨ min layer.rank (layer.totalCapacity - layer.rank) = 1) →
        layer.HamiltonConnected) := by
  have hreducedPositive :=
    deleteCoordinateLayer_positiveCapacities layer hdimension pivot haway
  have hreducedProper :=
    deleteCoordinateLayer_properRank layer hdimension pivot hzero hproper
  have hreducedDimension :=
    deleteCoordinateLayer_dimension layer hdimension pivot
  have hreducedTotal :=
    deleteCoordinateLayer_totalCapacity layer hdimension pivot hzero
  have iso := deleteZeroCoordinateGraphIso layer hdimension pivot hzero
  have hreducedPancyclic :=
    ih _ (by rw [hreducedTotal]; exact htotal) _ rfl hreducedPositive
      hreducedProper (by omega)
  have hreducedThree :=
    vertices_length_at_least_three _ hreducedPositive hreducedProper
      (by omega)
  refine ⟨iso.symm.pancyclic hreducedPancyclic,
    by rw [iso.vertices_length]; exact hreducedThree, ?_⟩
  intro hcases
  apply iso.symm.hamiltonConnected
  by_cases hfour : 4 ≤ n
  · exact corollary_1_3 _ hreducedPositive hreducedProper (by omega)
  · have hmin : min layer.rank (layer.totalCapacity - layer.rank) = 1 := by
      rcases hcases with hfour' | hmin
      · exact absurd hfour' hfour
      · exact hmin
    refine (corollary_2_4 _ hreducedPositive hreducedProper (by omega)).mpr
      (Or.inl ?_)
    rw [hreducedTotal]
    exact hmin

/-- One step of the induction in dimension at least four. -/
theorem pancyclic_higher_step {total : Nat} (ih : PancyclicBelow total)
    (layer : BoundedCompositionLayer) (htotal : layer.totalCapacity = total)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hfour : 4 ≤ layer.dimension) : layer.Pancyclic := by
  obtain ⟨n, hn⟩ : ∃ n, layer.dimension = n + 1 :=
    ⟨layer.dimension - 1, by omega⟩
  obtain ⟨i, hi, hchoice⟩ : ∃ i, i < layer.dimension ∧
      (2 ≤ layer.capacity i ∨
        ∀ j, j < layer.dimension → layer.capacity j ≤ 1) := by
    by_cases hbig : ∃ i, i < layer.dimension ∧ 2 ≤ layer.capacity i
    · obtain ⟨i, hi, hcapacity⟩ := hbig
      exact ⟨i, hi, Or.inl hcapacity⟩
    · refine ⟨0, by omega, Or.inr ?_⟩
      intro j hj
      by_contra hnot
      exact hbig ⟨j, hj, by omega⟩
  have hcapacityPositive : 0 < layer.capacity i := hpositive ⟨i, hi⟩
  have hcapacityTotal : layer.capacity i ≤ layer.totalCapacity :=
    getD_le_sum layer.capacities i
  obtain ⟨c, hcoordinate, hcut⟩ :
      ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
    ⟨⟨i, hi, 0, hcapacityPositive⟩, rfl, rfl⟩
  obtain ⟨pivot, hpivot⟩ : ∃ pivot : Fin (n + 1), pivot.1 = c.coordinate :=
    ⟨⟨c.coordinate, by have := c.coordinate_lt_dimension; omega⟩, rfl⟩
  have hparentAway : ∀ index : Fin n,
      0 < layer.capacity (pivot.succAbove index) := by
    intro index
    exact hpositive ⟨(pivot.succAbove index).1, by
      have := (pivot.succAbove index).isLt
      omega⟩
  have hawayNe : ∀ index : Fin n,
      (pivot.succAbove index).1 ≠ c.coordinate := by
    intro index hequal
    exact Fin.succAbove_ne pivot index (Fin.ext (hequal.trans hpivot.symm))
  apply pancyclic_of_split layer hpositive (by omega) hproper.1 c hcut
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
    suffices hsuffices : c.upperLayer.Pancyclic ∧ c.upperLayer.HamiltonConnected by
      refine ⟨hsuffices.1, ?_⟩
      intro p q hp hq hpq _ _
      exact hsuffices.2 q p hq hp (Ne.symm hpq)
    rcases hchoice with hbig | hones
    · have hupperPositive :=
        upperLayer_positiveCapacities_of_cut_not_boundary layer c hpositive
          (by rw [hcoordinate, hcut]; omega)
      exact ⟨ih _ hupperLt _ rfl hupperPositive hupperProper (by omega),
        corollary_1_3 _ hupperPositive hupperProper (by omega)⟩
    · have hone : layer.capacity i = 1 := by
        have := hones i hi
        omega
      have hzero : c.upperLayer.capacity pivot = 0 := by
        rw [hpivot, c.upperLayer_capacity_self, hcoordinate, hcut]
        omega
      have haway : ∀ index : Fin n,
          0 < c.upperLayer.capacity (pivot.succAbove index) := by
        intro index
        rw [c.upperLayer_capacity_of_ne _ (hawayNe index)]
        exact hparentAway index
      obtain ⟨hpancyclic, _, hconnected⟩ :=
        zeroCoordinate_reduction ih c.upperLayer
          (hupperDimension.trans hn) (by omega) pivot hzero haway
          hupperProper hupperLt
      refine ⟨hpancyclic, hconnected ?_⟩
      by_cases hfive : 4 ≤ n
      · exact Or.inl hfive
      · right
        have hsum : layer.totalCapacity ≤ layer.dimension :=
          sum_le_length_of_getD_le_one layer.capacities hones
        have := hproper.2
        rw [hupperRank, hupperTotal]
        omega
  · by_cases hempty : c.lowerLayer.vertices = []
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
          rw [c.lowerLayer_capacity_of_ne _ (hawayNe index)]
          exact hparentAway index
        obtain ⟨hpancyclic, hthree, _⟩ :=
          zeroCoordinate_reduction ih c.lowerLayer
            (c.lowerLayer_dimension.trans hn) (by omega) pivot hzero haway
            hlowerProper (by rw [← htotal]; exact c.lowerLayer_totalCapacity_lt)
        exact hasAllPathLengths_of_pancyclic _ hpancyclic hthree

/-- **Stage 1.**  Pancyclicity in every dimension at least three follows
from pancyclicity in dimension three. -/
theorem pancyclic_of_planar
    (hplanar : ∀ layer : BoundedCompositionLayer,
      layer.PositiveCapacities → layer.ProperRank → layer.dimension = 3 →
      layer.Pancyclic) :
    ∀ layer : BoundedCompositionLayer,
      layer.PositiveCapacities → layer.ProperRank → 3 ≤ layer.dimension →
      layer.Pancyclic := by
  have hmain : ∀ total : Nat, ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = total →
      layer.PositiveCapacities → layer.ProperRank → 3 ≤ layer.dimension →
      layer.Pancyclic := by
    intro total
    induction total using Nat.strong_induction_on with
    | _ total ih =>
        intro layer htotal hpositive hproper hdimension
        by_cases hthree : layer.dimension = 3
        · exact hplanar layer hpositive hproper hthree
        · exact pancyclic_higher_step ih layer htotal hpositive hproper
            (by omega)
  intro layer hpositive hproper hdimension
  exact hmain layer.totalCapacity layer rfl hpositive hproper hdimension

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
