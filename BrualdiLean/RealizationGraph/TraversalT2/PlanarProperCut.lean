/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarTrim
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelectionCuts
import Mathlib.Tactic

/-! # Traversal T2: cuts with two proper halves

This file packages the exact lower and upper attainable coordinate endpoints
and the arithmetic criterion for a cut strictly between both endpoints.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- Least attainable value in coordinate `coordinate` (round-67 `t₀`). -/
def t0 (layer : BoundedCompositionLayer) (coordinate : Nat) : Nat :=
  layer.rank - (layer.totalCapacity - layer.capacity coordinate)

/-- Greatest attainable value in coordinate `coordinate` (round-67 `t₁`). -/
def t1 (layer : BoundedCompositionLayer) (coordinate : Nat) : Nat :=
  min (layer.capacity coordinate) layer.rank

theorem t0_eq_coordinateMinimum (layer : BoundedCompositionLayer)
    (coordinate : Nat) : layer.t0 coordinate = layer.coordinateMinimum coordinate :=
  rfl

theorem t1_eq_coordinateMaximum (layer : BoundedCompositionLayer)
    (coordinate : Nat) : layer.t1 coordinate = layer.coordinateMaximum coordinate :=
  rfl

/-- Executable bounded search for a cut with two proper halves. -/
def hasBothProperCutB (layer : BoundedCompositionLayer) : Bool :=
  (List.range layer.dimension).any fun coordinate =>
    (List.range (layer.capacity coordinate)).any fun cut =>
      decide (layer.t0 coordinate < cut ∧ cut + 1 < layer.t1 coordinate)

/-- There is a displayed cut, bounded by its capacity, whose two sides are
strictly inside the attainable coordinate interval. -/
def HasBothProperCut (layer : BoundedCompositionLayer) : Prop :=
  layer.hasBothProperCutB = true

instance (layer : BoundedCompositionLayer) : Decidable layer.HasBothProperCut :=
  by unfold HasBothProperCut; infer_instance

theorem hasBothProperCut_iff (layer : BoundedCompositionLayer) :
    layer.HasBothProperCut ↔
      ∃ coordinate : Nat, coordinate < layer.dimension ∧
        ∃ cut : Nat, cut < layer.capacity coordinate ∧
          layer.t0 coordinate < cut ∧ cut + 1 < layer.t1 coordinate := by
  simp [HasBothProperCut, hasBothProperCutB, List.any_eq_true]

private theorem capacity_le_totalCapacity (layer : BoundedCompositionLayer)
    (coordinate : Nat) (hcoordinate : coordinate < layer.dimension) :
    layer.capacity coordinate ≤ layer.totalCapacity := by
  rw [capacity, totalCapacity,
    List.getD_eq_getElem (l := layer.capacities) (d := 0) hcoordinate]
  exact List.le_sum_of_mem (List.getElem_mem hcoordinate)

theorem lowerLayer_positiveCapacities
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (ht0 : layer.t0 current.coordinate < current.cut) :
    current.lowerLayer.PositiveCapacities := by
  intro coordinate
  by_cases hequal : coordinate.1 = current.coordinate
  · rw [hequal, current.lowerLayer_capacity_self]
    exact Nat.zero_lt_of_lt ht0
  · rw [current.lowerLayer_capacity_of_ne coordinate.1 hequal]
    exact hpositive ⟨coordinate.1, by simpa [current.lowerLayer_dimension] using coordinate.2⟩

theorem upperLayer_positiveCapacities
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate) :
    current.upperLayer.PositiveCapacities := by
  intro coordinate
  by_cases hequal : coordinate.1 = current.coordinate
  · rw [hequal, current.upperLayer_capacity_self]
    simp only [t1, lt_min_iff] at ht1
    omega
  · rw [current.upperLayer_capacity_of_ne coordinate.1 hequal]
    exact hpositive ⟨coordinate.1, by simpa [current.upperLayer_dimension] using coordinate.2⟩

theorem lowerLayer_properRank
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hproper : layer.ProperRank) (ht0 : layer.t0 current.coordinate < current.cut) :
    current.lowerLayer.ProperRank := by
  rw [ProperRank] at hproper ⊢
  change 0 < layer.rank ∧ layer.rank < current.lowerLayer.totalCapacity
  rw [current.lowerLayer_totalCapacity]
  have hcapacity := capacity_le_totalCapacity layer current.coordinate
    current.coordinate_lt_dimension
  simp only [t0] at ht0
  constructor
  · exact hproper.1
  · omega

theorem upperLayer_properRank
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hproper : layer.ProperRank)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate) :
    current.upperLayer.ProperRank := by
  rw [ProperRank] at hproper ⊢
  change 0 < layer.rank - current.cut - 1 ∧
    layer.rank - current.cut - 1 < current.upperLayer.totalCapacity
  rw [current.upperLayer_totalCapacity]
  have hcapacity := capacity_le_totalCapacity layer current.coordinate
    current.coordinate_lt_dimension
  simp only [t1, lt_min_iff] at ht1
  constructor <;> omega

/-- A layer occupies a single row in `coordinate` when its least and
greatest attainable values in that coordinate agree. -/
def IsSingleCoordinateRow
    (layer : BoundedCompositionLayer) (coordinate : Nat) : Prop :=
  layer.coordinateMinimum coordinate = layer.coordinateMaximum coordinate

/-- **Lemma 5.1 (half structure).** For a cut between attainable rows, the
lower and upper halves have exactly the four structures stated in the paper,
and both are positive and proper exactly for a cut strictly between both row
extrema. -/
theorem halfStructure
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (ht0Le : layer.t0 current.coordinate ≤ current.cut)
    (hleT1 : current.cut + 1 ≤ layer.t1 current.coordinate) :
    (current.lowerLayer.IsSingleCoordinateRow current.coordinate ↔
        current.cut = layer.t0 current.coordinate) ∧
    (current.lowerLayer.PositiveCapacities ∧
        current.lowerLayer.ProperRank ↔
      layer.t0 current.coordinate < current.cut) ∧
    (current.upperLayer.IsSingleCoordinateRow current.coordinate ↔
        current.cut + 1 = layer.t1 current.coordinate) ∧
    (current.upperLayer.PositiveCapacities ∧
        current.upperLayer.ProperRank ↔
      current.cut + 1 < layer.t1 current.coordinate) ∧
    ((current.lowerLayer.PositiveCapacities ∧
          current.lowerLayer.ProperRank) ∧
        (current.upperLayer.PositiveCapacities ∧
          current.upperLayer.ProperRank) ↔
      layer.t0 current.coordinate < current.cut ∧
        current.cut + 1 < layer.t1 current.coordinate) := by
  have hcapacity := capacity_le_totalCapacity layer current.coordinate
    current.coordinate_lt_dimension
  have hcutLt := current.cut_lt_capacity
  have hlowerRank : current.lowerLayer.rank = layer.rank := rfl
  have hupperRank :
      current.upperLayer.rank = layer.rank - current.cut - 1 := rfl
  have ht0Def :
      layer.t0 current.coordinate =
        layer.rank -
          (layer.totalCapacity - layer.capacity current.coordinate) := rfl
  have ht1Def :
      layer.t1 current.coordinate =
        min (layer.capacity current.coordinate) layer.rank := rfl
  have hcutSuccLeCapacity :
      current.cut + 1 ≤ layer.capacity current.coordinate := by
    rw [ht1Def] at hleT1
    omega
  have hcutSuccLeRank : current.cut + 1 ≤ layer.rank := by
    rw [ht1Def] at hleT1
    omega
  have hlowerMinimum :
      current.lowerLayer.coordinateMinimum current.coordinate =
        layer.t0 current.coordinate := by
    rw [coordinateMinimum, current.lowerLayer_totalCapacity,
      current.lowerLayer_capacity_self, hlowerRank, ht0Def]
    omega
  have hlowerMaximum :
      current.lowerLayer.coordinateMaximum current.coordinate = current.cut := by
    rw [coordinateMaximum, current.lowerLayer_capacity_self, hlowerRank,
      min_eq_left (by omega)]
  have hupperMinimum :
      current.upperLayer.coordinateMinimum current.coordinate = 0 := by
    rw [coordinateMinimum, current.upperLayer_totalCapacity,
      current.upperLayer_capacity_self, hupperRank]
    rw [ht0Def] at ht0Le
    omega
  have hupperMaximum :
      current.upperLayer.coordinateMaximum current.coordinate =
        layer.t1 current.coordinate - current.cut - 1 := by
    rw [coordinateMaximum, current.upperLayer_capacity_self, hupperRank, ht1Def]
    by_cases hcapacityRank :
        layer.capacity current.coordinate ≤ layer.rank
    · rw [min_eq_left hcapacityRank, min_eq_left (by omega)]
    · have hrankCapacity :
          layer.rank ≤ layer.capacity current.coordinate := by omega
      rw [min_eq_right hrankCapacity, min_eq_right (by omega)]
  have hlowerSingle :
      current.lowerLayer.IsSingleCoordinateRow current.coordinate ↔
        current.cut = layer.t0 current.coordinate := by
    rw [IsSingleCoordinateRow, hlowerMinimum, hlowerMaximum]
    exact eq_comm
  have hupperSingle :
      current.upperLayer.IsSingleCoordinateRow current.coordinate ↔
        current.cut + 1 = layer.t1 current.coordinate := by
    rw [IsSingleCoordinateRow, hupperMinimum, hupperMaximum]
    omega
  have hlowerProper :
      current.lowerLayer.PositiveCapacities ∧
          current.lowerLayer.ProperRank ↔
        layer.t0 current.coordinate < current.cut := by
    constructor
    · intro hlower
      have hcutPositive : 0 < current.cut := by
        have := hlower.1
          ⟨current.coordinate, by
            rw [current.lowerLayer_dimension]
            exact current.coordinate_lt_dimension⟩
        rwa [current.lowerLayer_capacity_self] at this
      rw [ProperRank, current.lowerLayer_totalCapacity, hlowerRank] at hlower
      rw [ht0Def]
      omega
    · intro ht0
      exact ⟨lowerLayer_positiveCapacities layer current hpositive ht0,
        lowerLayer_properRank layer current hproper ht0⟩
  have hupperProper :
      current.upperLayer.PositiveCapacities ∧
          current.upperLayer.ProperRank ↔
        current.cut + 1 < layer.t1 current.coordinate := by
    constructor
    · intro hupper
      have hcapacityPositive :
          0 <
            layer.capacity current.coordinate - current.cut - 1 := by
        have := hupper.1
          ⟨current.coordinate, by
            rw [current.upperLayer_dimension]
            exact current.coordinate_lt_dimension⟩
        rwa [current.upperLayer_capacity_self] at this
      have hrankPositive :
          0 < layer.rank - current.cut - 1 := by
        simpa only [ProperRank, hupperRank] using hupper.2 |>.1
      rw [ht1Def, lt_min_iff]
      constructor <;> omega
    · intro ht1
      exact ⟨upperLayer_positiveCapacities layer current hpositive ht1,
        upperLayer_properRank layer current hproper ht1⟩
  exact ⟨hlowerSingle, hlowerProper, hupperSingle, hupperProper,
    and_congr hlowerProper hupperProper⟩

/-- **Lemma A.** A cut strictly between `t₀` and `t₁ - 1` has two
positive proper three-dimensional effective halves.  In particular the
effective dimension is derived here; it is not an input assumption. -/
theorem both_proper_cut_halves_positive_proper
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (ht0 : layer.t0 current.coordinate < current.cut)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate) :
    (current.lowerLayer.effectiveLayer.PositiveCapacities ∧
      current.lowerLayer.effectiveLayer.ProperRank ∧
      current.lowerLayer.effectiveDimension = 3) ∧
    (current.upperLayer.effectiveLayer.PositiveCapacities ∧
      current.upperLayer.effectiveLayer.ProperRank ∧
      current.upperLayer.effectiveDimension = 3) := by
  have hlowerPositive := lowerLayer_positiveCapacities layer current hpositive ht0
  have hupperPositive := upperLayer_positiveCapacities layer current hpositive ht1
  have hlowerProper := lowerLayer_properRank layer current hproper ht0
  have hupperProper := upperLayer_properRank layer current hproper ht1
  have hlowerDimension : current.lowerLayer.dimension = 3 :=
    current.lowerLayer_dimension.trans hdimension
  have hupperDimension : current.upperLayer.dimension = 3 :=
    current.upperLayer_dimension.trans hdimension
  have hlowerEffective : current.lowerLayer.effectiveDimension = 3 :=
    effectiveDimension_eq_three_of_positive_dimension_three _ hlowerPositive hlowerDimension
  have hupperEffective : current.upperLayer.effectiveDimension = 3 :=
    effectiveDimension_eq_three_of_positive_dimension_three _ hupperPositive hupperDimension
  have hlowerSelf : current.lowerLayer.effectiveLayer = current.lowerLayer :=
    effectiveLayer_eq_self_of_dimensions_eq _ (hlowerEffective.trans hlowerDimension.symm)
  have hupperSelf : current.upperLayer.effectiveLayer = current.upperLayer :=
    effectiveLayer_eq_self_of_dimensions_eq _ (hupperEffective.trans hupperDimension.symm)
  rw [hlowerSelf, hupperSelf]
  exact ⟨⟨hlowerPositive, hlowerProper, hlowerEffective⟩,
    ⟨hupperPositive, hupperProper, hupperEffective⟩⟩

/-- Discharge a collapsed recursive half, using only the singleton and
path-extreme constructors. -/
theorem da_of_collapsed_half
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hcollapsed : layer.IsSingleton ∨
      (layer.IsNontrivialPathLayer ∧ layer.ArePathExtremes left right)) :
    layer.DegenerateAwarePair left right := by
  rcases hcollapsed with hsingleton | ⟨hpath, hextremes⟩
  · exact degenerateAwarePair_of_singleton_vertices layer left right
      hleft hright hsingleton
  · exact degenerateAwarePair_of_path_extremes layer left right
      hleft hright hpath hextremes

/-- Discharge a genuine positive proper three-dimensional half.  The
effective-dimension equality is established from positivity and displayed
dimension, rather than assumed. -/
theorem da_of_proper_half
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hne : left ≠ right)
    (hbad : ¬ layer.BadStar left right) :
    layer.DegenerateAwarePair left right := by
  have heffectiveDimension :=
    effectiveDimension_eq_three_of_positive_dimension_three layer hpositive hdimension
  have heffectiveSelf : layer.effectiveLayer = layer :=
    effectiveLayer_eq_self_of_dimensions_eq layer
      (heffectiveDimension.trans hdimension.symm)
  have hleftEffective : layer.effectiveWord left = left :=
    effectiveWord_eq_self_of_dimensions_eq layer left
      (heffectiveDimension.trans hdimension.symm) hleft
  have hrightEffective : layer.effectiveWord right = right :=
    effectiveWord_eq_self_of_dimensions_eq layer right
      (heffectiveDimension.trans hdimension.symm) hright
  apply degenerateAwarePair_of_effective_tent layer left right hleft hright
  · simpa [heffectiveSelf] using hpositive
  · simpa [heffectiveSelf] using hproper
  · exact heffectiveDimension
  · exact hne
  · simpa [heffectiveSelf, hleftEffective, hrightEffective] using hbad

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
