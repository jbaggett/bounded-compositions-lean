/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCrossingEdges
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorGeometry
import Mathlib.Tactic

/-! # Traversal T2: per-coordinate minimum trimming

For a displayed coordinate `i`, its least attainable value is
`rank - (totalCapacity - capacity i)`.  This module subtracts that value from
the capacity, rank, and the corresponding coordinate of every vertex.  On a
positive proper three-dimensional layer this is a graph isomorphism and
preserves every planar obstruction used by selection.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The least attainable value in a displayed coordinate. -/
def coordinateMinimum (layer : BoundedCompositionLayer) (coordinate : Nat) : Nat :=
  layer.rank - (layer.totalCapacity - layer.capacity coordinate)

/-- The greatest attainable value in a displayed coordinate. -/
def coordinateMaximum (layer : BoundedCompositionLayer) (coordinate : Nat) : Nat :=
  min (layer.capacity coordinate) layer.rank

/-- Subtract the coordinate minimum from one capacity and from the rank. -/
def trimCoordinate (layer : BoundedCompositionLayer)
    (coordinate : Nat) : BoundedCompositionLayer where
  capacities := replaceAt layer.capacities coordinate
    (layer.capacity coordinate - layer.coordinateMinimum coordinate)
  rank := layer.rank - layer.coordinateMinimum coordinate

/-- Translate a parent word into the trimmed presentation. -/
def trimCoordinateWord (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex) : Vertex :=
  replaceAt word coordinate
    (layer.coordinate word coordinate - layer.coordinateMinimum coordinate)

/-- Translate a trimmed word back into the parent presentation. -/
def untrimCoordinateWord (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex) : Vertex :=
  replaceAt word coordinate
    (layer.coordinate word coordinate + layer.coordinateMinimum coordinate)

theorem trimCoordinate_dimension (layer : BoundedCompositionLayer)
    (coordinate : Nat) :
    (layer.trimCoordinate coordinate).dimension = layer.dimension := by
  simp [trimCoordinate, dimension, length_replaceAt]

theorem trimCoordinate_rank (layer : BoundedCompositionLayer)
    (coordinate : Nat) :
    (layer.trimCoordinate coordinate).rank =
      layer.rank - layer.coordinateMinimum coordinate := by
  rfl

theorem trimCoordinate_capacity_self (layer : BoundedCompositionLayer)
    (coordinate : Nat) (hcoordinate : coordinate < layer.dimension) :
    (layer.trimCoordinate coordinate).capacity coordinate =
      layer.capacity coordinate - layer.coordinateMinimum coordinate := by
  exact getD_replaceAt_self layer.capacities coordinate _ 0 hcoordinate

theorem trimCoordinate_capacity_of_ne (layer : BoundedCompositionLayer)
    (coordinate current : Nat) (hne : current ≠ coordinate) :
    (layer.trimCoordinate coordinate).capacity current =
      layer.capacity current := by
  exact getD_replaceAt_of_ne layer.capacities coordinate current _ 0 hne

theorem trimCoordinateWord_length (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex) :
    (layer.trimCoordinateWord coordinate word).length = word.length := by
  exact length_replaceAt word coordinate _

theorem untrimCoordinateWord_length (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex) :
    (layer.untrimCoordinateWord coordinate word).length = word.length := by
  exact length_replaceAt word coordinate _

theorem trimCoordinateWord_coordinate_self (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex)
    (hcoordinate : coordinate < word.length) :
    layer.coordinate (layer.trimCoordinateWord coordinate word) coordinate =
      layer.coordinate word coordinate - layer.coordinateMinimum coordinate := by
  exact getD_replaceAt_self word coordinate _ 0 hcoordinate

theorem untrimCoordinateWord_coordinate_self (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex)
    (hcoordinate : coordinate < word.length) :
    layer.coordinate (layer.untrimCoordinateWord coordinate word) coordinate =
      layer.coordinate word coordinate + layer.coordinateMinimum coordinate := by
  exact getD_replaceAt_self word coordinate _ 0 hcoordinate

theorem trimCoordinateWord_coordinate_of_ne (layer : BoundedCompositionLayer)
    (coordinate current : Nat) (word : Vertex) (hne : current ≠ coordinate) :
    layer.coordinate (layer.trimCoordinateWord coordinate word) current =
      layer.coordinate word current := by
  exact getD_replaceAt_of_ne word coordinate current _ 0 hne

theorem untrimCoordinateWord_coordinate_of_ne (layer : BoundedCompositionLayer)
    (coordinate current : Nat) (word : Vertex) (hne : current ≠ coordinate) :
    layer.coordinate (layer.untrimCoordinateWord coordinate word) current =
      layer.coordinate word current := by
  exact getD_replaceAt_of_ne word coordinate current _ 0 hne

private def coordinateView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem coordinateView_rowCoordinate (coordinate : Nat)
    (hcoordinate : coordinate < 3) :
    (coordinateView coordinate).rowCoordinate = coordinate := by
  interval_cases coordinate <;> rfl

theorem coordinateMinimum_eq_rowLower
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    layer.coordinateMinimum coordinate = layer.rowLower (coordinateView coordinate) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  interval_cases coordinate <;>
    simp [coordinateMinimum, totalCapacity, capacity, rowLower, coordinateView,
      hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;> omega

theorem coordinateMaximum_eq_rowUpper
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hcoordinate : coordinate < 3) :
    layer.coordinateMaximum coordinate = layer.rowUpper (coordinateView coordinate) := by
  interval_cases coordinate <;>
    rfl

theorem coordinateMinimum_le_coordinate_of_isVertex
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    layer.coordinateMinimum coordinate ≤ layer.coordinate word coordinate := by
  have hbounds := layer.isVertex_planar_bounds (coordinateView coordinate)
    word hdimension hword
  calc
    layer.coordinateMinimum coordinate =
        layer.rowLower (coordinateView coordinate) :=
      coordinateMinimum_eq_rowLower layer coordinate hdimension hcoordinate
    _ ≤ layer.coordinate word (coordinateView coordinate).rowCoordinate :=
      hbounds.1
    _ = layer.coordinate word coordinate := by
      rw [coordinateView_rowCoordinate coordinate hcoordinate]

theorem coordinate_le_coordinateMaximum_of_isVertex
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    layer.coordinate word coordinate ≤ layer.coordinateMaximum coordinate := by
  have hbounds := layer.isVertex_planar_bounds (coordinateView coordinate)
    word hdimension hword
  calc
    layer.coordinate word coordinate =
        layer.coordinate word (coordinateView coordinate).rowCoordinate := by
      rw [coordinateView_rowCoordinate coordinate hcoordinate]
    _ ≤ layer.rowUpper (coordinateView coordinate) := hbounds.2.1
    _ = layer.coordinateMaximum coordinate :=
      (coordinateMaximum_eq_rowUpper layer coordinate hcoordinate).symm

theorem coordinateMinimum_lt_capacity
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    layer.coordinateMinimum coordinate < layer.capacity coordinate := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  simp [capacity, hcapacities] at ha hb hc
  rw [ProperRank] at hproper
  simp [totalCapacity, hcapacities] at hproper
  interval_cases coordinate <;>
    simp [coordinateMinimum, totalCapacity, capacity, hcapacities] <;> omega

theorem coordinateMinimum_le_rank (layer : BoundedCompositionLayer)
    (coordinate : Nat) : layer.coordinateMinimum coordinate ≤ layer.rank := by
  simp [coordinateMinimum]

theorem untrim_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hcoordinate : coordinate < word.length)
    (hlower : layer.coordinateMinimum coordinate ≤
      layer.coordinate word coordinate) :
    layer.untrimCoordinateWord coordinate
      (layer.trimCoordinateWord coordinate word) = word := by
  rw [untrimCoordinateWord, trimCoordinateWord]
  have htranslated :
      layer.coordinate
        (replaceAt word coordinate
          (layer.coordinate word coordinate - layer.coordinateMinimum coordinate))
        coordinate =
      layer.coordinate word coordinate - layer.coordinateMinimum coordinate :=
    getD_replaceAt_self word coordinate _ 0 hcoordinate
  rw [htranslated, Nat.sub_add_cancel hlower, replaceAt_replaceAt]
  exact replaceAt_getD_eq_self word coordinate 0 hcoordinate

theorem trim_untrimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hcoordinate : coordinate < word.length) :
    layer.trimCoordinateWord coordinate
      (layer.untrimCoordinateWord coordinate word) = word := by
  rw [trimCoordinateWord, untrimCoordinateWord]
  have htranslated :
      layer.coordinate
        (replaceAt word coordinate
          (layer.coordinate word coordinate + layer.coordinateMinimum coordinate))
        coordinate =
      layer.coordinate word coordinate + layer.coordinateMinimum coordinate :=
    getD_replaceAt_self word coordinate _ 0 hcoordinate
  rw [htranslated, Nat.add_sub_cancel_right, replaceAt_replaceAt]
  exact replaceAt_getD_eq_self word coordinate 0 hcoordinate

theorem isVertex_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    (layer.trimCoordinate coordinate).IsVertex
      (layer.trimCoordinateWord coordinate word) := by
  have hcoordinateLayer : coordinate < layer.dimension := by omega
  have hlength := layer.isVertex_length word hword
  have hcoordinateWord : coordinate < word.length := by omega
  have hlower := coordinateMinimum_le_coordinate_of_isVertex layer coordinate
    word hdimension hcoordinate hword
  have hupper := coordinate_le_coordinateMaximum_of_isVertex layer coordinate
    word hdimension hcoordinate hword
  rw [isVertex_iff_forall₂] at hword ⊢
  constructor
  · apply forall₂_replaceAt_both layer.capacities word coordinate
      (layer.coordinate word coordinate - layer.coordinateMinimum coordinate)
      (layer.capacity coordinate - layer.coordinateMinimum coordinate)
      hcoordinateLayer hlength hword.1
    exact Nat.sub_le_sub_right (hupper.trans (min_le_left _ _)) _
  · rw [trimCoordinateWord, sum_replaceAt word coordinate _ hcoordinateWord,
      hword.2]
    change layer.rank - layer.coordinate word coordinate +
        (layer.coordinate word coordinate - layer.coordinateMinimum coordinate) =
      layer.rank - layer.coordinateMinimum coordinate
    have hcoordinateRank := layer.coordinate_le_rank_of_isVertex word coordinate
      hcoordinateLayer ((layer.isVertex_iff_forall₂ word).2 hword)
    omega

theorem isVertex_untrimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hminimumCapacity : layer.coordinateMinimum coordinate ≤
      layer.capacity coordinate)
    (hword : (layer.trimCoordinate coordinate).IsVertex word) :
    layer.IsVertex (layer.untrimCoordinateWord coordinate word) := by
  have hcoordinateLayer : coordinate < layer.dimension := by omega
  have hlengthTrim := (layer.trimCoordinate coordinate).isVertex_length word hword
  have hlength : word.length = layer.dimension := by
    rw [hlengthTrim, layer.trimCoordinate_dimension]
  have hcoordinateWord : coordinate < word.length := by omega
  have hcoordinateTrimCapacities :
      coordinate < (layer.trimCoordinate coordinate).capacities.length := by
    change coordinate < (layer.trimCoordinate coordinate).dimension
    rw [layer.trimCoordinate_dimension]
    exact hcoordinateLayer
  have hlengthTrimCapacities :
      word.length = (layer.trimCoordinate coordinate).capacities.length := by
    simpa [dimension] using hlengthTrim
  rw [isVertex_iff_forall₂] at hword ⊢
  constructor
  · have hbounded := forall₂_replaceAt_both
      (layer.trimCoordinate coordinate).capacities word coordinate
      (layer.coordinate word coordinate + layer.coordinateMinimum coordinate)
      (layer.capacity coordinate)
      hcoordinateTrimCapacities
      hlengthTrimCapacities
      hword.1
      (by
        have hwordCoordinate :
            layer.coordinate word coordinate ≤
              (layer.trimCoordinate coordinate).capacity coordinate := by
          have hpair := hword.1.get hcoordinateWord hcoordinateTrimCapacities
          rw [BoundedCompositionLayer.coordinate,
            List.getD_eq_getElem (l := word) (d := 0) hcoordinateWord,
            capacity,
            List.getD_eq_getElem
              (l := (layer.trimCoordinate coordinate).capacities) (d := 0)
              hcoordinateTrimCapacities]
          exact hpair
        rw [trimCoordinate_capacity_self layer coordinate hcoordinateLayer] at hwordCoordinate
        omega)
    change List.Forall₂ (· ≤ ·)
      (replaceAt word coordinate
        (layer.coordinate word coordinate + layer.coordinateMinimum coordinate))
      (replaceAt
        (replaceAt layer.capacities coordinate
          (layer.capacity coordinate - layer.coordinateMinimum coordinate))
        coordinate (layer.capacity coordinate)) at hbounded
    rw [replaceAt_replaceAt] at hbounded
    change List.Forall₂ (· ≤ ·)
      (replaceAt word coordinate
        (layer.coordinate word coordinate + layer.coordinateMinimum coordinate))
      (replaceAt layer.capacities coordinate
        (layer.capacities.getD coordinate 0)) at hbounded
    rw [replaceAt_getD_eq_self layer.capacities coordinate 0 hcoordinateLayer] at hbounded
    simpa [untrimCoordinateWord] using hbounded
  · rw [untrimCoordinateWord,
      sum_replaceAt word coordinate _ hcoordinateWord, hword.2]
    change (layer.rank - layer.coordinateMinimum coordinate) -
        layer.coordinate word coordinate +
          (layer.coordinate word coordinate + layer.coordinateMinimum coordinate) =
      layer.rank
    have hwordCoordinate : layer.coordinate word coordinate ≤
        layer.rank - layer.coordinateMinimum coordinate := by
      have hsumBound := List.le_sum_of_mem
        (List.getElem_mem hcoordinateWord)
      rw [BoundedCompositionLayer.coordinate,
        List.getD_eq_getElem (l := word) (d := 0) hcoordinateWord]
      have hsum := hword.2
      change word.sum = layer.rank - layer.coordinateMinimum coordinate at hsum
      omega
    have hminimumRank := coordinateMinimum_le_rank layer coordinate
    omega

theorem trimCoordinate_totalCapacity
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hcoordinate : coordinate < layer.dimension)
    (hminimumCapacity : layer.coordinateMinimum coordinate ≤
      layer.capacity coordinate) :
    (layer.trimCoordinate coordinate).totalCapacity =
      layer.totalCapacity - layer.coordinateMinimum coordinate := by
  rw [totalCapacity, trimCoordinate,
    sum_replaceAt layer.capacities coordinate _ hcoordinate]
  change layer.capacities.sum - layer.capacities.getD coordinate 0 +
      (layer.capacities.getD coordinate 0 - layer.coordinateMinimum coordinate) =
    layer.capacities.sum - layer.coordinateMinimum coordinate
  have hcapacityTotal : layer.capacities.getD coordinate 0 ≤
      layer.capacities.sum := by
    rw [List.getD_eq_getElem (l := layer.capacities) (d := 0) hcoordinate]
    exact List.le_sum_of_mem (List.getElem_mem hcoordinate)
  change layer.coordinateMinimum coordinate ≤
    layer.capacities.getD coordinate 0 at hminimumCapacity
  omega

theorem trimCoordinate_positiveCapacities
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.trimCoordinate coordinate).PositiveCapacities := by
  intro current
  have hcurrentParent : current.1 < layer.dimension := by
    simpa [trimCoordinate_dimension] using current.isLt
  by_cases hequal : current.1 = coordinate
  · rw [hequal, trimCoordinate_capacity_self layer coordinate (by omega)]
    exact Nat.sub_pos_of_lt (coordinateMinimum_lt_capacity layer coordinate
      hpositive hproper hdimension hcoordinate)
  · rw [trimCoordinate_capacity_of_ne layer coordinate current.1 hequal]
    exact hpositive ⟨current.1, hcurrentParent⟩

theorem trimCoordinate_properRank
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.trimCoordinate coordinate).ProperRank := by
  have hcoordinateLayer : coordinate < layer.dimension := by omega
  have hminimumCapacity := coordinateMinimum_lt_capacity layer coordinate
    hpositive hproper hdimension hcoordinate
  have hcapacityRank : layer.coordinateMinimum coordinate < layer.rank := by
    have hcapacityPositive := hpositive ⟨coordinate, hcoordinateLayer⟩
    rw [ProperRank] at hproper
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
    have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
    have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
    have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
    simp [capacity, hcapacities] at ha hb hc
    interval_cases coordinate
    all_goals
      simp [coordinateMinimum, totalCapacity, capacity, hcapacities] at hminimumCapacity hcapacityPositive hproper
    all_goals
      simp [coordinateMinimum, totalCapacity, capacity, hcapacities]
      omega
  rw [ProperRank, trimCoordinate_rank,
    trimCoordinate_totalCapacity layer coordinate hcoordinateLayer
      (Nat.le_of_lt hminimumCapacity)]
  rw [ProperRank] at hproper
  exact ⟨by omega, by omega⟩

theorem effectiveDimension_eq_three_of_positive_dimension_three
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3) :
    layer.effectiveDimension = 3 := by
  have hall : ∀ capacity ∈ layer.capacities,
      decide (0 < capacity) = true := by
    intro capacity hcapacity
    rcases List.mem_iff_getElem.mp hcapacity with ⟨index, hindex, rfl⟩
    have hpos := hpositive ⟨index, by simpa [dimension] using hindex⟩
    change 0 < layer.capacities.getD index 0 at hpos
    rw [List.getD_eq_getElem (l := layer.capacities) (d := 0) hindex] at hpos
    simpa using hpos
  change (layer.capacities.filter fun capacity => decide (0 < capacity)).length = 3
  rw [List.filter_eq_self.mpr hall]
  simpa [dimension] using hdimension

theorem trimCoordinate_effectiveDimension
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.trimCoordinate coordinate).effectiveDimension = 3 := by
  exact effectiveDimension_eq_three_of_positive_dimension_three
    (layer.trimCoordinate coordinate)
    (trimCoordinate_positiveCapacities layer coordinate hpositive hproper
      hdimension hcoordinate)
    ((trimCoordinate_dimension layer coordinate).trans hdimension)

theorem unitTransfer_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hsource : layer.IsVertex source)
    (htarget : layer.IsVertex target)
    (htransfer : layer.UnitTransfer source target) :
    (layer.trimCoordinate coordinate).UnitTransfer
      (layer.trimCoordinateWord coordinate source)
      (layer.trimCoordinateWord coordinate target) := by
  have hsourceLength := layer.isVertex_length source hsource
  have htargetLength := layer.isVertex_length target htarget
  have hsourceLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate source hdimension hcoordinate hsource
  have htargetLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate target hdimension hcoordinate htarget
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer ⊢
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  change layer.coordinateMinimum coordinate ≤ source.getD coordinate 0 at hsourceLower
  change layer.coordinateMinimum coordinate ≤ target.getD coordinate 0 at htargetLower
  change target.getD gain 0 = source.getD gain 0 + 1 at hgainEq
  change source.getD loss 0 = target.getD loss 0 + 1 at hlossEq
  change ∀ current ∈ List.range layer.dimension,
    (decide (current = gain ∨ current = loss) ||
      decide (source.getD current 0 = target.getD current 0)) = true at hother
  refine ⟨gain, by simpa [trimCoordinate_dimension] using hgain,
    loss, by simpa [trimCoordinate_dimension] using hloss,
    ⟨⟨hne, ?_⟩, ?_⟩, ?_⟩
  · by_cases hequal : gain = coordinate
    · subst gain
      simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
        getD_replaceAt_self target coordinate _ 0 (by omega),
        getD_replaceAt_self source coordinate _ 0 (by omega)]
      omega
    · simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
        getD_replaceAt_of_ne target coordinate gain _ 0 hequal,
        getD_replaceAt_of_ne source coordinate gain _ 0 hequal]
      exact hgainEq
  · by_cases hequal : loss = coordinate
    · subst loss
      simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
        getD_replaceAt_self source coordinate _ 0 (by omega),
        getD_replaceAt_self target coordinate _ 0 (by omega)]
      omega
    · simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
        getD_replaceAt_of_ne source coordinate loss _ 0 hequal,
        getD_replaceAt_of_ne target coordinate loss _ 0 hequal]
      exact hlossEq
  · intro current hcurrent
    have hold := hother current (by
      simpa [trimCoordinate_dimension] using hcurrent)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hold ⊢
    rcases hold with hspecial | hequal
    · exact Or.inl hspecial
    · right
      by_cases hcurrentEq : current = coordinate
      · subst current
        simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
          getD_replaceAt_self source coordinate _ 0 (by omega),
          getD_replaceAt_self target coordinate _ 0 (by omega)]
        omega
      · simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
          getD_replaceAt_of_ne source coordinate current _ 0 hcurrentEq,
          getD_replaceAt_of_ne target coordinate current _ 0 hcurrentEq]
        exact hequal

theorem unitTransfer_untrimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hsource : (layer.trimCoordinate coordinate).IsVertex source)
    (htarget : (layer.trimCoordinate coordinate).IsVertex target)
    (htransfer : (layer.trimCoordinate coordinate).UnitTransfer source target) :
    layer.UnitTransfer
      (layer.untrimCoordinateWord coordinate source)
      (layer.untrimCoordinateWord coordinate target) := by
  have hsourceLength : source.length = layer.dimension := by
    rw [(layer.trimCoordinate coordinate).isVertex_length source hsource,
      trimCoordinate_dimension]
  have htargetLength : target.length = layer.dimension := by
    rw [(layer.trimCoordinate coordinate).isVertex_length target htarget,
      trimCoordinate_dimension]
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer ⊢
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  change layer.coordinate target gain = layer.coordinate source gain + 1 at hgainEq
  change layer.coordinate source loss = layer.coordinate target loss + 1 at hlossEq
  change ∀ current ∈ List.range (layer.trimCoordinate coordinate).dimension,
    (decide (current = gain ∨ current = loss) ||
      decide (layer.coordinate source current =
        layer.coordinate target current)) = true at hother
  refine ⟨gain, by simpa [trimCoordinate_dimension] using hgain,
    loss, by simpa [trimCoordinate_dimension] using hloss,
    ⟨⟨hne, ?_⟩, ?_⟩, ?_⟩
  · by_cases hequal : gain = coordinate
    · subst gain
      rw [untrimCoordinateWord_coordinate_self layer coordinate target (by omega),
        untrimCoordinateWord_coordinate_self layer coordinate source (by omega)]
      omega
    · rw [untrimCoordinateWord_coordinate_of_ne layer coordinate gain target hequal,
        untrimCoordinateWord_coordinate_of_ne layer coordinate gain source hequal]
      exact hgainEq
  · by_cases hequal : loss = coordinate
    · subst loss
      rw [untrimCoordinateWord_coordinate_self layer coordinate source (by omega),
        untrimCoordinateWord_coordinate_self layer coordinate target (by omega)]
      omega
    · rw [untrimCoordinateWord_coordinate_of_ne layer coordinate loss source hequal,
        untrimCoordinateWord_coordinate_of_ne layer coordinate loss target hequal]
      exact hlossEq
  · intro current hcurrent
    have hold := hother current (by
      simpa [trimCoordinate_dimension] using hcurrent)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hold ⊢
    rcases hold with hspecial | hequal
    · exact Or.inl hspecial
    · right
      by_cases hcurrentEq : current = coordinate
      · subst current
        rw [untrimCoordinateWord_coordinate_self layer coordinate source (by omega),
          untrimCoordinateWord_coordinate_self layer coordinate target (by omega)]
        omega
      · rw [untrimCoordinateWord_coordinate_of_ne layer coordinate current source hcurrentEq,
          untrimCoordinateWord_coordinate_of_ne layer coordinate current target hcurrentEq]
        exact hequal

theorem adjacent_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (source target : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hsource : layer.IsVertex source)
    (htarget : layer.IsVertex target) :
    (layer.trimCoordinate coordinate).Adjacent
        (layer.trimCoordinateWord coordinate source)
        (layer.trimCoordinateWord coordinate target) ↔
      layer.Adjacent source target := by
  have hminimumCapacity : layer.coordinateMinimum coordinate ≤
      layer.capacity coordinate := Nat.le_of_lt
    (coordinateMinimum_lt_capacity layer coordinate hpositive hproper
      hdimension hcoordinate)
  constructor
  · intro hadjacent
    have huntrimmed : layer.Adjacent
        (layer.untrimCoordinateWord coordinate
          (layer.trimCoordinateWord coordinate source))
        (layer.untrimCoordinateWord coordinate
          (layer.trimCoordinateWord coordinate target)) := by
      refine ⟨isVertex_untrimCoordinateWord layer coordinate _ hdimension
          hcoordinate hminimumCapacity hadjacent.1,
        isVertex_untrimCoordinateWord layer coordinate _ hdimension
          hcoordinate hminimumCapacity hadjacent.2.1, ?_⟩
      rcases hadjacent.2.2 with hforward | hbackward
      · exact Or.inl (unitTransfer_untrimCoordinateWord layer coordinate _ _
          hdimension hcoordinate hadjacent.1 hadjacent.2.1 hforward)
      · exact Or.inr (unitTransfer_untrimCoordinateWord layer coordinate _ _
          hdimension hcoordinate hadjacent.2.1 hadjacent.1 hbackward)
    simpa [untrim_trimCoordinateWord layer coordinate source
        (by rw [layer.isVertex_length source hsource]; omega)
        (coordinateMinimum_le_coordinate_of_isVertex layer coordinate source
          hdimension hcoordinate hsource),
      untrim_trimCoordinateWord layer coordinate target
        (by rw [layer.isVertex_length target htarget]; omega)
        (coordinateMinimum_le_coordinate_of_isVertex layer coordinate target
          hdimension hcoordinate htarget)] using huntrimmed
  · intro hadjacent
    refine ⟨isVertex_trimCoordinateWord layer coordinate source hdimension
        hcoordinate hsource,
      isVertex_trimCoordinateWord layer coordinate target hdimension
        hcoordinate htarget, ?_⟩
    rcases hadjacent.2.2 with hforward | hbackward
    · exact Or.inl (unitTransfer_trimCoordinateWord layer coordinate source target
        hdimension hcoordinate hsource htarget hforward)
    · exact Or.inr (unitTransfer_trimCoordinateWord layer coordinate target source
        hdimension hcoordinate htarget hsource hbackward)

theorem rowPosition_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    (layer.trimCoordinate coordinate).rowPosition view
        (layer.trimCoordinateWord coordinate word) =
      layer.rowPosition view word := by
  have hlength := layer.isVertex_length word hword
  rcases List.length_eq_three.mp (hlength.trans hdimension) with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_forall₂] at hword
  interval_cases coordinate <;> cases view <;>
    simp [rowPosition, rowLower, columnLower, trimCoordinate,
      trimCoordinateWord, coordinateMinimum, totalCapacity, capacity,
      BoundedCompositionLayer.coordinate, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
      replaceAt, hcapacities] at hword ⊢ <;>
    simp_all <;> omega

private theorem rowProfile_length_trimCoordinate
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    ((layer.trimCoordinate coordinate).rowProfile view).length =
      (layer.rowProfile view).length := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hmincap := coordinateMinimum_lt_capacity layer coordinate hpositive
    hproper hdimension hcoordinate
  rw [ProperRank] at hproper
  interval_cases coordinate <;> cases view <;>
    simp [rowProfile, rowValues, rowLower, rowUpper, trimCoordinate,
      coordinateMinimum, totalCapacity, capacity,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, replaceAt, hcapacities] at hmincap hproper ha hb hc ⊢ <;> omega

set_option maxHeartbeats 1000000 in
private theorem rowLength_offset_trimCoordinate
    (layer : BoundedCompositionLayer) (coordinate offset : Nat)
    (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.trimCoordinate coordinate).rowLength view
        ((layer.trimCoordinate coordinate).rowLower view + offset) =
      layer.rowLength view (layer.rowLower view + offset) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hmincap := coordinateMinimum_lt_capacity layer coordinate hpositive
    hproper hdimension hcoordinate
  rw [ProperRank] at hproper
  interval_cases coordinate <;> cases view <;>
    simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
      trimCoordinate, coordinateMinimum, totalCapacity, capacity,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, replaceAt, hcapacities] at hmincap hproper ha hb hc ⊢ <;>
    split_ifs <;> omega

theorem rowProfile_trimCoordinate
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.trimCoordinate coordinate).rowProfile view =
      layer.rowProfile view := by
  apply List.ext_getElem
  · exact rowProfile_length_trimCoordinate layer coordinate view hpositive
      hproper hdimension hcoordinate
  · intro offset htrimmed hparent
    simp [rowProfile, rowValues]
    exact rowLength_offset_trimCoordinate layer coordinate offset view hpositive
      hproper hdimension hcoordinate

theorem trimCoordinateWord_injective_on_vertices
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (first second : Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hequal : layer.trimCoordinateWord coordinate first =
      layer.trimCoordinateWord coordinate second) :
    first = second := by
  have hfirstLength : coordinate < first.length := by
    rw [layer.isVertex_length first hfirst, hdimension]
    exact hcoordinate
  have hsecondLength : coordinate < second.length := by
    rw [layer.isVertex_length second hsecond, hdimension]
    exact hcoordinate
  have hfirstLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate first hdimension hcoordinate hfirst
  have hsecondLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate second hdimension hcoordinate hsecond
  have := congrArg (layer.untrimCoordinateWord coordinate) hequal
  simpa [untrim_trimCoordinateWord layer coordinate first hfirstLength hfirstLower,
    untrim_trimCoordinateWord layer coordinate second hsecondLength hsecondLower] using this

private theorem rowCoordinate_equal_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView) (first second : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second) :
    (layer.trimCoordinate coordinate).coordinate
        (layer.trimCoordinateWord coordinate first) view.rowCoordinate =
      (layer.trimCoordinate coordinate).coordinate
        (layer.trimCoordinateWord coordinate second) view.rowCoordinate ↔
    layer.coordinate first view.rowCoordinate =
      layer.coordinate second view.rowCoordinate := by
  have hfirstLength := layer.isVertex_length first hfirst
  have hsecondLength := layer.isVertex_length second hsecond
  have hfirstLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate first hdimension hcoordinate hfirst
  have hsecondLower := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate second hdimension hcoordinate hsecond
  by_cases hequal : view.rowCoordinate = coordinate
  · rw [hequal]
    simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
      getD_replaceAt_self first coordinate _ 0 (by omega),
      getD_replaceAt_self second coordinate _ 0 (by omega)]
    change layer.coordinateMinimum coordinate ≤ first.getD coordinate 0 at hfirstLower
    change layer.coordinateMinimum coordinate ≤ second.getD coordinate 0 at hsecondLower
    omega
  · have hne : view.rowCoordinate ≠ coordinate := hequal
    simp only [BoundedCompositionLayer.coordinate, trimCoordinateWord,
      getD_replaceAt_of_ne first coordinate view.rowCoordinate _ 0 hne,
      getD_replaceAt_of_ne second coordinate view.rowCoordinate _ 0 hne]

private theorem rowInternal_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    ((layer.trimCoordinate coordinate).rowLower view <
        (layer.trimCoordinate coordinate).coordinate
          (layer.trimCoordinateWord coordinate word) view.rowCoordinate ∧
      (layer.trimCoordinate coordinate).coordinate
          (layer.trimCoordinateWord coordinate word) view.rowCoordinate <
        (layer.trimCoordinate coordinate).rowUpper view) ↔
    (layer.rowLower view < layer.coordinate word view.rowCoordinate ∧
      layer.coordinate word view.rowCoordinate < layer.rowUpper view) := by
  have htrimmedVertex := isVertex_trimCoordinateWord layer coordinate word
    hdimension hcoordinate hword
  obtain ⟨hsourceLower, hsourceUpper, _⟩ :=
    isVertex_planar_bounds layer view word hdimension hword
  obtain ⟨htargetLower, htargetUpper, _⟩ :=
    isVertex_planar_bounds (layer.trimCoordinate coordinate) view
      (layer.trimCoordinateWord coordinate word)
      ((trimCoordinate_dimension layer coordinate).trans hdimension) htrimmedVertex
  have hposition := congrArg RowPosition.row
    (rowPosition_trimCoordinateWord layer coordinate view word hpositive hproper
      hdimension hcoordinate hword)
  have hlength := rowProfile_length_trimCoordinate layer coordinate view hpositive
    hproper hdimension hcoordinate
  simp only [rowPosition] at hposition
  simp only [rowProfile, rowValues, List.length_map, List.length_range] at hlength
  omega

private theorem rowLength_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    (layer.trimCoordinate coordinate).rowLength view
        ((layer.trimCoordinate coordinate).coordinate
          (layer.trimCoordinateWord coordinate word) view.rowCoordinate) =
      layer.rowLength view (layer.coordinate word view.rowCoordinate) := by
  have htrimmedVertex := isVertex_trimCoordinateWord layer coordinate word
    hdimension hcoordinate hword
  obtain ⟨hsourceLower, _, _⟩ :=
    isVertex_planar_bounds layer view word hdimension hword
  obtain ⟨htargetLower, _, _⟩ :=
    isVertex_planar_bounds (layer.trimCoordinate coordinate) view
      (layer.trimCoordinateWord coordinate word)
      ((trimCoordinate_dimension layer coordinate).trans hdimension) htrimmedVertex
  have hposition := congrArg RowPosition.row
    (rowPosition_trimCoordinateWord layer coordinate view word hpositive hproper
      hdimension hcoordinate hword)
  simp only [rowPosition] at hposition
  rw [show (layer.trimCoordinate coordinate).coordinate
      (layer.trimCoordinateWord coordinate word) view.rowCoordinate =
        (layer.trimCoordinate coordinate).rowLower view +
          (layer.coordinate word view.rowCoordinate - layer.rowLower view) by omega]
  rw [rowLength_offset_trimCoordinate layer coordinate
    (layer.coordinate word view.rowCoordinate - layer.rowLower view) view
    hpositive hproper hdimension hcoordinate]
  congr 2
  omega

theorem mem_rowVertices_iff (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (rowValue : Nat) (vertex : Vertex) :
    vertex ∈ layer.rowVertices view rowValue ↔
      layer.IsVertex vertex ∧
        layer.coordinate vertex view.rowCoordinate = rowValue := by
  simp [rowVertices, IsVertex]

theorem corridor_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.trimCoordinate coordinate).Corridor
        (layer.trimCoordinateWord coordinate left)
        (layer.trimCoordinateWord coordinate right) ↔
      layer.Corridor left right := by
  have hminimumCapacity : layer.coordinateMinimum coordinate ≤
      layer.capacity coordinate := Nat.le_of_lt
    (coordinateMinimum_lt_capacity layer coordinate hpositive hproper
      hdimension hcoordinate)
  have hleftTrim := isVertex_trimCoordinateWord layer coordinate left
    hdimension hcoordinate hleft
  have hrightTrim := isVertex_trimCoordinateWord layer coordinate right
    hdimension hcoordinate hright
  have hinjective : layer.trimCoordinateWord coordinate left ≠
      layer.trimCoordinateWord coordinate right ↔ left ≠ right := by
    constructor
    · intro hne hequal; exact hne (congrArg _ hequal)
    · intro hne hequal
      exact hne (trimCoordinateWord_injective_on_vertices layer coordinate left right
        hdimension hcoordinate hleft hright hequal)
  constructor
  · rintro ⟨_, _, _, hne, view, hview, hrow, hlower, hupper, hlength, hvertices⟩
    have hrowParent :=
      (rowCoordinate_equal_trimCoordinateWord_iff layer coordinate view left right
        hdimension hcoordinate hleft hright).mp hrow
    refine ⟨hdimension, hleft, hright, hinjective.mp hne, view, hview,
      hrowParent, ?_, ?_, ?_, ?_⟩
    · exact (rowInternal_trimCoordinateWord_iff layer coordinate view left
        hpositive hproper hdimension hcoordinate hleft).mp ⟨hlower, hupper⟩ |>.1
    · exact (rowInternal_trimCoordinateWord_iff layer coordinate view left
        hpositive hproper hdimension hcoordinate hleft).mp ⟨hlower, hupper⟩ |>.2
    · simpa [rowLength_trimCoordinateWord layer coordinate view left hpositive
        hproper hdimension hcoordinate hleft] using hlength
    · intro vertex
      constructor
      · intro hmember
        have hmemberData := (mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) vertex).mp hmember
        have htrimmedMember : layer.trimCoordinateWord coordinate vertex ∈
            (layer.trimCoordinate coordinate).rowVertices view
              ((layer.trimCoordinate coordinate).coordinate
                (layer.trimCoordinateWord coordinate left) view.rowCoordinate) := by
          rw [mem_rowVertices_iff]
          exact ⟨isVertex_trimCoordinateWord layer coordinate vertex hdimension
            hcoordinate hmemberData.1,
            (rowCoordinate_equal_trimCoordinateWord_iff layer coordinate view vertex left
              hdimension hcoordinate hmemberData.1 hleft).mpr hmemberData.2⟩
        rcases (hvertices _).mp htrimmedMember with hequal | hequal
        · exact Or.inl (trimCoordinateWord_injective_on_vertices layer coordinate
            vertex left hdimension hcoordinate hmemberData.1 hleft hequal)
        · exact Or.inr (trimCoordinateWord_injective_on_vertices layer coordinate
            vertex right hdimension hcoordinate hmemberData.1 hright hequal)
      · intro hequal
        rcases hequal with hequal | hequal
        · subst vertex
          rw [mem_rowVertices_iff]
          exact ⟨hleft, rfl⟩
        · subst vertex
          rw [mem_rowVertices_iff]
          exact ⟨hright, hrowParent.symm⟩
  · rintro ⟨_, _, _, hne, view, hview, hrow, hlower, hupper, hlength, hvertices⟩
    refine ⟨trimCoordinate_dimension layer coordinate |>.trans hdimension,
      hleftTrim, hrightTrim, hinjective.mpr hne, view, hview,
      (rowCoordinate_equal_trimCoordinateWord_iff layer coordinate view left right
        hdimension hcoordinate hleft hright).mpr hrow, ?_, ?_, ?_, ?_⟩
    · exact (rowInternal_trimCoordinateWord_iff layer coordinate view left
        hpositive hproper hdimension hcoordinate hleft).mpr ⟨hlower, hupper⟩ |>.1
    · exact (rowInternal_trimCoordinateWord_iff layer coordinate view left
        hpositive hproper hdimension hcoordinate hleft).mpr ⟨hlower, hupper⟩ |>.2
    · simpa [rowLength_trimCoordinateWord layer coordinate view left hpositive
        hproper hdimension hcoordinate hleft] using hlength
    · intro vertex
      constructor
      · intro hmember
        rw [mem_rowVertices_iff] at hmember
        let source := layer.untrimCoordinateWord coordinate vertex
        have hsource : layer.IsVertex source := isVertex_untrimCoordinateWord
          layer coordinate vertex hdimension hcoordinate hminimumCapacity hmember.1
        have hinverse : layer.trimCoordinateWord coordinate source = vertex := by
          exact trim_untrimCoordinateWord layer coordinate vertex
            (by rw [(layer.trimCoordinate coordinate).isVertex_length vertex hmember.1,
              trimCoordinate_dimension]; omega)
        have hsourceRow : layer.coordinate source view.rowCoordinate =
            layer.coordinate left view.rowCoordinate := by
          apply (rowCoordinate_equal_trimCoordinateWord_iff layer coordinate view
            source left hdimension hcoordinate hsource hleft).mp
          simpa [hinverse] using hmember.2
        have hsourceMember : source ∈ layer.rowVertices view
            (layer.coordinate left view.rowCoordinate) := by
          rw [mem_rowVertices_iff]
          exact ⟨hsource, hsourceRow⟩
        rcases (hvertices source).mp hsourceMember with hsourceEq | hsourceEq
        · exact Or.inl (by simpa [← hinverse, hsourceEq])
        · exact Or.inr (by simpa [← hinverse, hsourceEq])
      · intro hequal
        rcases hequal with hequal | hequal
        · subst vertex
          rw [mem_rowVertices_iff]
          exact ⟨hleftTrim, rfl⟩
        · subst vertex
          rw [mem_rowVertices_iff]
          exact ⟨hrightTrim,
            (rowCoordinate_equal_trimCoordinateWord_iff layer coordinate view right left
              hdimension hcoordinate hright hleft).mpr hrow.symm⟩

theorem matchesBadStarLiteralRow_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (view : OrderedPlanarView)
    (literal : BadStarLiteralRow) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.trimCoordinate coordinate).MatchesBadStarLiteralRow
        (layer.trimCoordinateWord coordinate left)
        (layer.trimCoordinateWord coordinate right) view literal ↔
      layer.MatchesBadStarLiteralRow left right view literal := by
  simp only [MatchesBadStarLiteralRow,
    rowProfile_trimCoordinate layer coordinate view hpositive hproper
      hdimension hcoordinate,
    rowPosition_trimCoordinateWord layer coordinate view left hpositive hproper
      hdimension hcoordinate hleft,
    rowPosition_trimCoordinateWord layer coordinate view right hpositive hproper
      hdimension hcoordinate hright]

theorem smallFactorStar_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.trimCoordinate coordinate).SmallFactorStar
        (layer.trimCoordinateWord coordinate left)
        (layer.trimCoordinateWord coordinate right) ↔
      layer.SmallFactorStar left right := by
  have hleftTrim := isVertex_trimCoordinateWord layer coordinate left
    hdimension hcoordinate hleft
  have hrightTrim := isVertex_trimCoordinateWord layer coordinate right
    hdimension hcoordinate hright
  have hne : layer.trimCoordinateWord coordinate left ≠
      layer.trimCoordinateWord coordinate right ↔ left ≠ right := by
    constructor
    · intro hnot hequal; exact hnot (congrArg _ hequal)
    · intro hnot hequal
      exact hnot (trimCoordinateWord_injective_on_vertices layer coordinate left right
        hdimension hcoordinate hleft hright hequal)
  simp only [SmallFactorStar, trimCoordinate_dimension, hdimension, hleftTrim,
    hrightTrim, hleft, hright, true_and, hne,
    adjacent_trimCoordinateWord_iff layer coordinate left right hpositive hproper
      hdimension hcoordinate hleft hright]
  constructor
  · rintro ⟨hne', hadjacent, view, hview, literal, hliteral, hmatch⟩
    exact ⟨hne', hadjacent, view, hview, literal, hliteral,
      (matchesBadStarLiteralRow_trimCoordinateWord_iff layer coordinate left right
        view literal hpositive hproper hdimension hcoordinate hleft hright).mp hmatch⟩
  · rintro ⟨hne', hadjacent, view, hview, literal, hliteral, hmatch⟩
    exact ⟨hne', hadjacent, view, hview, literal, hliteral,
      (matchesBadStarLiteralRow_trimCoordinateWord_iff layer coordinate left right
        view literal hpositive hproper hdimension hcoordinate hleft hright).mpr hmatch⟩

theorem badStar_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.trimCoordinate coordinate).BadStar
        (layer.trimCoordinateWord coordinate left)
        (layer.trimCoordinateWord coordinate right) ↔
      layer.BadStar left right := by
  simp only [BadStar,
    corridor_trimCoordinateWord_iff layer coordinate left right hpositive hproper
      hdimension hcoordinate hleft hright,
    smallFactorStar_trimCoordinateWord_iff layer coordinate left right hpositive
      hproper hdimension hcoordinate hleft hright]

/-- A vertex-level graph isomorphism between two concrete layers. -/
structure LayerGraphIso (source target : BoundedCompositionLayer) where
  map : Vertex → Vertex
  inv : Vertex → Vertex
  map_vertex : ∀ word, source.IsVertex word → target.IsVertex (map word)
  inv_vertex : ∀ word, target.IsVertex word → source.IsVertex (inv word)
  left_inv : ∀ word, source.IsVertex word → inv (map word) = word
  right_inv : ∀ word, target.IsVertex word → map (inv word) = word
  adjacent_iff : ∀ left right, source.IsVertex left → source.IsVertex right →
    (target.Adjacent (map left) (map right) ↔ source.Adjacent left right)

def LayerGraphIso.symm {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) : LayerGraphIso target source where
  map := iso.inv
  inv := iso.map
  map_vertex := iso.inv_vertex
  inv_vertex := iso.map_vertex
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  adjacent_iff := by
    intro left right hleft hright
    have hleftSource := iso.inv_vertex left hleft
    have hrightSource := iso.inv_vertex right hright
    have hiff := iso.adjacent_iff (iso.inv left) (iso.inv right)
      hleftSource hrightSource
    simpa [iso.right_inv left hleft, iso.right_inv right hright] using hiff.symm

theorem LayerGraphIso.isSingleton {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) (hsingleton : source.IsSingleton) :
    target.IsSingleton := by
  rcases hsingleton with ⟨unique, hunique⟩
  have huniqueVertex : source.IsVertex unique := by
    change unique ∈ source.vertices
    rw [hunique]
    simp
  apply target.isSingleton_of_unique_vertex (iso.map unique)
    (iso.map_vertex unique huniqueVertex)
  intro word hword
  have hinverse := iso.inv_vertex word hword
  have hequal : iso.inv word = unique := by
    change iso.inv word ∈ source.vertices at hinverse
    rw [hunique] at hinverse
    simpa using hinverse
  calc
    word = iso.map (iso.inv word) := (iso.right_inv word hword).symm
    _ = iso.map unique := congrArg iso.map hequal

theorem LayerGraphIso.isSingleton_iff {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) :
    target.IsSingleton ↔ source.IsSingleton :=
  ⟨iso.symm.isSingleton, iso.isSingleton⟩

private theorem listConsecutive_map_of_trim
    {alpha beta : Type} {relation : alpha → alpha → Prop}
    {targetRelation : beta → beta → Prop} (map : alpha → beta)
    (hmap : ∀ first second, relation first second →
      targetRelation (map first) (map second)) :
    ∀ items : List alpha, ListConsecutive relation items →
      ListConsecutive targetRelation (items.map map) := by
  intro items
  induction items with
  | nil => simp [ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [ListConsecutive]
      | cons second rest =>
          intro hchain
          simp only [ListConsecutive, List.map_cons] at hchain ⊢
          exact ⟨hmap first second hchain.1, ih hchain.2⟩

theorem LayerGraphIso.isNontrivialPathLayer
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (hpath : source.IsNontrivialPathLayer) : target.IsNontrivialPathLayer := by
  rcases hpath with ⟨order, hlength, hnodup, hcoverage, hconsecutive, hedges⟩
  refine ⟨order.map iso.map, by simpa, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro first hfirst second hsecond hequal
    exact congrArg iso.inv hequal |>.trans (iso.left_inv second
      ((hcoverage second).mp hsecond)) |>.symm.trans
        (iso.left_inv first ((hcoverage first).mp hfirst)) |>.symm
  · intro word
    constructor
    · intro hword
      simp only [List.mem_map] at hword
      rcases hword with ⟨original, horiginal, rfl⟩
      exact iso.map_vertex original ((hcoverage original).mp horiginal)
    · intro hword
      apply List.mem_map.mpr
      exact ⟨iso.inv word, (hcoverage _).mpr (iso.inv_vertex word hword),
        iso.right_inv word hword⟩
  · apply listConsecutive_map_of_trim iso.map
    · intro first second hadjacent
      exact (iso.adjacent_iff first second hadjacent.1 hadjacent.2.1).mpr hadjacent
    · exact hconsecutive
  · intro left right hadjacent
    have hleftSource := iso.inv_vertex left hadjacent.1
    have hrightSource := iso.inv_vertex right hadjacent.2.1
    have hsourceAdjacent : source.Adjacent (iso.inv left) (iso.inv right) := by
      apply (iso.adjacent_iff (iso.inv left) (iso.inv right)
        hleftSource hrightSource).mp
      simpa [iso.right_inv left hadjacent.1,
        iso.right_inv right hadjacent.2.1] using hadjacent
    rcases hedges _ _ hsourceAdjacent with ⟨before, after, hforward | hbackward⟩
    · refine ⟨before.map iso.map, after.map iso.map, Or.inl ?_⟩
      have hmapped := congrArg (List.map iso.map) hforward
      simpa [iso.right_inv left hadjacent.1,
        iso.right_inv right hadjacent.2.1] using hmapped
    · refine ⟨before.map iso.map, after.map iso.map, Or.inr ?_⟩
      have hmapped := congrArg (List.map iso.map) hbackward
      simpa [iso.right_inv left hadjacent.1,
        iso.right_inv right hadjacent.2.1] using hmapped

theorem LayerGraphIso.isNontrivialPathLayer_iff
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) :
    target.IsNontrivialPathLayer ↔ source.IsNontrivialPathLayer := by
  exact ⟨iso.symm.isNontrivialPathLayer, iso.isNontrivialPathLayer⟩

theorem LayerGraphIso.neighbors_length
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) (word : Vertex)
    (hword : source.IsVertex word) :
    (target.neighbors (iso.map word)).length =
      (source.neighbors word).length := by
  have hmapWord := iso.map_vertex word hword
  have hcard :
      (source.neighbors word).toFinset.card =
        (target.neighbors (iso.map word)).toFinset.card := by
    apply Finset.card_bij (fun candidate _ => iso.map candidate)
    · intro candidate hcandidate
      rw [List.mem_toFinset, mem_neighbors_iff] at hcandidate ⊢
      exact (iso.adjacent_iff word candidate hword hcandidate.2.1).mpr hcandidate
    · intro first hfirst second hsecond hequal
      rw [List.mem_toFinset, mem_neighbors_iff] at hfirst hsecond
      have := congrArg iso.inv hequal
      simpa [iso.left_inv first hfirst.2.1,
        iso.left_inv second hsecond.2.1] using this
    · intro displayed hdisplayed
      rw [List.mem_toFinset, mem_neighbors_iff] at hdisplayed
      refine ⟨iso.inv displayed, ?_, iso.right_inv displayed hdisplayed.2.1⟩
      rw [List.mem_toFinset, mem_neighbors_iff]
      have hpulled : source.Adjacent word (iso.inv displayed) := by
        apply (iso.adjacent_iff word (iso.inv displayed) hword
          (iso.inv_vertex displayed hdisplayed.2.1)).mp
        simpa [iso.right_inv displayed hdisplayed.2.1] using hdisplayed
      exact hpulled
  rw [List.toFinset_card_of_nodup (source.neighbors_nodup word),
    List.toFinset_card_of_nodup (target.neighbors_nodup (iso.map word))] at hcard
  exact hcard.symm

theorem LayerGraphIso.arePathExtremes_iff
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) (left right : Vertex)
    (hleft : source.IsVertex left) (hright : source.IsVertex right) :
    target.ArePathExtremes (iso.map left) (iso.map right) ↔
      source.ArePathExtremes left right := by
  have hleftMap := iso.map_vertex left hleft
  have hrightMap := iso.map_vertex right hright
  have hne : iso.map left ≠ iso.map right ↔ left ≠ right := by
    constructor
    · intro hnot hequal; exact hnot (congrArg iso.map hequal)
    · intro hnot hequal
      have := congrArg iso.inv hequal
      exact hnot (by simpa [(iso.left_inv left hleft),
        (iso.left_inv right hright)] using this)
  simp only [ArePathExtremes, hleftMap, hrightMap, hleft, hright, true_and, hne]
  rw [iso.neighbors_length left hleft, iso.neighbors_length right hright]

def trimCoordinateGraphIso
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    LayerGraphIso layer (layer.trimCoordinate coordinate) where
  map := layer.trimCoordinateWord coordinate
  inv := layer.untrimCoordinateWord coordinate
  map_vertex := fun word hword => isVertex_trimCoordinateWord layer coordinate word
    hdimension hcoordinate hword
  inv_vertex := fun word hword => isVertex_untrimCoordinateWord layer coordinate word
    hdimension hcoordinate (Nat.le_of_lt (coordinateMinimum_lt_capacity layer
      coordinate hpositive hproper hdimension hcoordinate)) hword
  left_inv := by
    intro word hword
    exact untrim_trimCoordinateWord layer coordinate word
      (by rw [layer.isVertex_length word hword, hdimension]; omega)
      (coordinateMinimum_le_coordinate_of_isVertex layer coordinate word
        hdimension hcoordinate hword)
  right_inv := by
    intro word hword
    exact trim_untrimCoordinateWord layer coordinate word
      (by rw [(layer.trimCoordinate coordinate).isVertex_length word hword,
        trimCoordinate_dimension, hdimension]; omega)
  adjacent_iff := fun left right hleft hright =>
    adjacent_trimCoordinateWord_iff layer coordinate left right hpositive hproper
      hdimension hcoordinate hleft hright

theorem degenerateAwarePair_trimCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.trimCoordinate coordinate).DegenerateAwarePair
        (layer.trimCoordinateWord coordinate left)
        (layer.trimCoordinateWord coordinate right) ↔
      layer.DegenerateAwarePair left right := by
  let iso := trimCoordinateGraphIso layer coordinate hpositive hproper
    hdimension hcoordinate
  change (layer.trimCoordinate coordinate).DegenerateAwarePair
      (iso.map left) (iso.map right) ↔ layer.DegenerateAwarePair left right
  have hsourceEffective :=
    effectiveDimension_eq_three_of_positive_dimension_three layer hpositive hdimension
  have htargetPositive := trimCoordinate_positiveCapacities layer coordinate
    hpositive hproper hdimension hcoordinate
  have htargetProper := trimCoordinate_properRank layer coordinate hpositive hproper
    hdimension hcoordinate
  have htargetDimension : (layer.trimCoordinate coordinate).dimension = 3 :=
    (trimCoordinate_dimension layer coordinate).trans hdimension
  have htargetEffective := effectiveDimension_eq_three_of_positive_dimension_three
    _ htargetPositive htargetDimension
  have hsourceSelf := effectiveLayer_eq_self_of_dimensions_eq layer
    (hsourceEffective.trans hdimension.symm)
  have htargetSelf := effectiveLayer_eq_self_of_dimensions_eq
    (layer.trimCoordinate coordinate)
    (htargetEffective.trans htargetDimension.symm)
  have hleftEffective := effectiveWord_eq_self_of_dimensions_eq layer left
    (hsourceEffective.trans hdimension.symm) hleft
  have hrightEffective := effectiveWord_eq_self_of_dimensions_eq layer right
    (hsourceEffective.trans hdimension.symm) hright
  have hleftTrim := iso.map_vertex left hleft
  have hrightTrim := iso.map_vertex right hright
  have hleftTargetEffective := effectiveWord_eq_self_of_dimensions_eq
    (layer.trimCoordinate coordinate) (iso.map left)
    (htargetEffective.trans htargetDimension.symm) hleftTrim
  have hrightTargetEffective := effectiveWord_eq_self_of_dimensions_eq
    (layer.trimCoordinate coordinate) (iso.map right)
    (htargetEffective.trans htargetDimension.symm) hrightTrim
  have hne : iso.map left ≠ iso.map right ↔ left ≠ right := by
    constructor
    · intro hnot hequal; exact hnot (congrArg iso.map hequal)
    · intro hnot hequal
      have := congrArg iso.inv hequal
      exact hnot (by simpa [(iso.left_inv left hleft),
        (iso.left_inv right hright)] using this)
  have heq : iso.map left = iso.map right ↔ left = right := by
    constructor
    · intro hequal
      have := congrArg iso.inv hequal
      simpa [(iso.left_inv left hleft), (iso.left_inv right hright)] using this
    · exact fun hequal => congrArg iso.map hequal
  have hbad : (layer.trimCoordinate coordinate).BadStar
      (iso.map left) (iso.map right) ↔ layer.BadStar left right := by
    simpa [iso, trimCoordinateGraphIso] using
      (badStar_trimCoordinateWord_iff layer coordinate left right hpositive hproper
        hdimension hcoordinate hleft hright)
  simp only [DegenerateAwarePair, hleftTrim, hrightTrim, hleft, hright,
    true_and, (iso.isSingleton_iff), (iso.isNontrivialPathLayer_iff),
    (iso.arePathExtremes_iff left right hleft hright), hsourceEffective,
    htargetEffective, hne, heq, hsourceSelf, htargetSelf, hleftEffective,
    hrightEffective, hleftTargetEffective, hrightTargetEffective,
    hpositive, hproper, htargetPositive, htargetProper, hbad]

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
