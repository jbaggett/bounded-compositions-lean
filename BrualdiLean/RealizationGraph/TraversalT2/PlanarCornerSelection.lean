/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport
import BrualdiLean.RealizationGraph.TraversalT2.PlanarProperCut
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelectedCutTransport
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorExclusion
import Mathlib.Tactic

/-! # Traversal T2: corner-selection foundations

This file begins the corner branch by proving the exact three-shape
displacement consequence of the absence of a both-proper cut.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

@[simp] private theorem permuteWord_view012_three (a b c : Nat) :
    OrderedPlanarView.view012.permuteWord [a, b, c] = [a, b, c] := rfl

@[simp] private theorem permuteWord_view021_three (a b c : Nat) :
    OrderedPlanarView.view021.permuteWord [a, b, c] = [a, c, b] := rfl

@[simp] private theorem permuteWord_view102_three (a b c : Nat) :
    OrderedPlanarView.view102.permuteWord [a, b, c] = [b, a, c] := rfl

@[simp] private theorem permuteWord_view120_three (a b c : Nat) :
    OrderedPlanarView.view120.permuteWord [a, b, c] = [b, c, a] := rfl

@[simp] private theorem permuteWord_view201_three (a b c : Nat) :
    OrderedPlanarView.view201.permuteWord [a, b, c] = [c, a, b] := rfl

@[simp] private theorem permuteWord_view210_three (a b c : Nat) :
    OrderedPlanarView.view210.permuteWord [a, b, c] = [c, b, a] := rfl

/-- The oriented `(1,-1,0)` displacement in a chosen displayed view. -/
def IsE11Difference (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  (view.permuteWord target).getD 0 0 =
      (view.permuteWord source).getD 0 0 + 1 ∧
  (view.permuteWord source).getD 1 0 =
      (view.permuteWord target).getD 1 0 + 1 ∧
  (view.permuteWord source).getD 2 0 =
      (view.permuteWord target).getD 2 0

instance (view : OrderedPlanarView) (source target : Vertex) :
    Decidable (IsE11Difference view source target) := by
  unfold IsE11Difference
  infer_instance

/-- The oriented `(2,-2,0)` displacement in a chosen displayed view. -/
def IsE22Difference (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  (view.permuteWord target).getD 0 0 =
      (view.permuteWord source).getD 0 0 + 2 ∧
  (view.permuteWord source).getD 1 0 =
      (view.permuteWord target).getD 1 0 + 2 ∧
  (view.permuteWord source).getD 2 0 =
      (view.permuteWord target).getD 2 0

instance (view : OrderedPlanarView) (source target : Vertex) :
    Decidable (IsE22Difference view source target) := by
  unfold IsE22Difference
  infer_instance

/-- The oriented `(2,-1,-1)` displacement in a chosen displayed view. -/
def IsE211Difference (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  (view.permuteWord target).getD 0 0 =
      (view.permuteWord source).getD 0 0 + 2 ∧
  (view.permuteWord source).getD 1 0 =
      (view.permuteWord target).getD 1 0 + 1 ∧
  (view.permuteWord source).getD 2 0 =
      (view.permuteWord target).getD 2 0 + 1

instance (view : OrderedPlanarView) (source target : Vertex) :
    Decidable (IsE211Difference view source target) := by
  unfold IsE211Difference
  infer_instance

/-- Executable recognition of the three corner displacement shapes, over all
six coordinate permutations and both endpoint orientations. -/
def cornerDifferenceShapeB (left right : Vertex) : Bool :=
  orderedPlanarViews.any fun view =>
    decide (IsE11Difference view left right ∨
      IsE11Difference view right left ∨
      IsE22Difference view left right ∨
      IsE22Difference view right left ∨
      IsE211Difference view left right ∨
      IsE211Difference view right left)

/-- Decidable membership in the normalized E11/E22/E211 corner family. -/
def CornerDifferenceShape (left right : Vertex) : Prop :=
  cornerDifferenceShapeB left right = true

instance (left right : Vertex) : Decidable (CornerDifferenceShape left right) := by
  unfold CornerDifferenceShape
  infer_instance

theorem cornerDifferenceShape_iff (left right : Vertex) :
    CornerDifferenceShape left right ↔
      ∃ view : OrderedPlanarView,
        IsE11Difference view left right ∨
        IsE11Difference view right left ∨
        IsE22Difference view left right ∨
        IsE22Difference view right left ∨
        IsE211Difference view left right ∨
        IsE211Difference view right left := by
  simp [CornerDifferenceShape, cornerDifferenceShapeB, List.any_eq_true,
    mem_orderedPlanarViews]

private theorem cornerDifferenceShape_of_e11
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE11Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2 ⟨view, Or.inl hshape⟩

private theorem cornerDifferenceShape_of_e22
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE22Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inl hshape))⟩

private theorem cornerDifferenceShape_of_e211
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE211Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hshape))))⟩

private theorem cornerDifferenceShape_of_e211_reversed
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE211Difference view right left) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hshape))))⟩

private theorem coordinate_distance_le_two_of_not_hasBothProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (coordinate : Nat) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hcorner : ¬ layer.HasBothProperCut) :
    layer.coordinate left coordinate ≤ layer.coordinate right coordinate + 2 ∧
      layer.coordinate right coordinate ≤ layer.coordinate left coordinate + 2 := by
  have hcoordinateDimension : coordinate < layer.dimension := by omega
  have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate left hdimension hcoordinate hleft
  have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex
    layer coordinate right hdimension hcoordinate hright
  have hleftMaximum := coordinate_le_coordinateMaximum_of_isVertex
    layer coordinate left hdimension hcoordinate hleft
  have hrightMaximum := coordinate_le_coordinateMaximum_of_isVertex
    layer coordinate right hdimension hcoordinate hright
  have hleftCapacity := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer left coordinate hdimension hcoordinate hleft
  have hrightCapacity := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer right coordinate hdimension hcoordinate hright
  constructor
  · by_contra hnot
    have hgap : layer.coordinate right coordinate + 2 <
        layer.coordinate left coordinate := by omega
    apply hcorner
    rw [hasBothProperCut_iff]
    refine ⟨coordinate, hcoordinateDimension,
      layer.coordinate right coordinate + 1, ?_, ?_, ?_⟩
    · omega
    · simpa only [t0_eq_coordinateMinimum] using
        (show layer.coordinateMinimum coordinate <
          layer.coordinate right coordinate + 1 by omega)
    · simpa only [t1_eq_coordinateMaximum] using
        (show layer.coordinate right coordinate + 1 + 1 <
          layer.coordinateMaximum coordinate by omega)
  · by_contra hnot
    have hgap : layer.coordinate left coordinate + 2 <
        layer.coordinate right coordinate := by omega
    apply hcorner
    rw [hasBothProperCut_iff]
    refine ⟨coordinate, hcoordinateDimension,
      layer.coordinate left coordinate + 1, ?_, ?_, ?_⟩
    · omega
    · simpa only [t0_eq_coordinateMinimum] using
        (show layer.coordinateMinimum coordinate <
          layer.coordinate left coordinate + 1 by omega)
    · simpa only [t1_eq_coordinateMaximum] using
        (show layer.coordinate left coordinate + 1 + 1 <
          layer.coordinateMaximum coordinate by omega)

set_option maxHeartbeats 1000000 in
-- `omega` normalizes the complete finite Presburger displacement split.
/-- Absence of a both-proper cut forces exactly one of the three displacement
shapes `(1,-1,0)`, `(2,-2,0)`, or `(2,-1,-1)`, up to coordinate permutation
and endpoint reversal. -/
theorem corner_difference_shape_of_not_hasBothProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (hcorner : ¬ layer.HasBothProperCut) :
    CornerDifferenceShape left right := by
  rcases List.length_eq_three.mp hdimension with ⟨cap0, cap1, cap2, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer left cap0 cap1 cap2
      hcapacities).mp hleft with
    ⟨a, ha, b, hb, c, hc, rfl, hleftSum⟩
  rcases (isVertex_iff_of_three_capacities layer right cap0 cap1 cap2
      hcapacities).mp hright with
    ⟨x, hx, y, hy, z, hz, rfl, hrightSum⟩
  have hzero := coordinate_distance_le_two_of_not_hasBothProperCut
    layer [a, b, c] [x, y, z] 0 hdimension (by omega) hleft hright hcorner
  have hone := coordinate_distance_le_two_of_not_hasBothProperCut
    layer [a, b, c] [x, y, z] 1 hdimension (by omega) hleft hright hcorner
  have htwo := coordinate_distance_le_two_of_not_hasBothProperCut
    layer [a, b, c] [x, y, z] 2 hdimension (by omega) hleft hright hcorner
  simp [coordinate] at hzero hone htwo
  have hzeroCases :
      a = x ∨ a = x + 1 ∨ a = x + 2 ∨ x = a + 1 ∨ x = a + 2 := by
    omega
  have hneCoordinates : a ≠ x ∨ b ≠ y ∨ c ≠ z := by
    by_contra hequal
    push Not at hequal
    apply hne
    simp [hequal.1, hequal.2.1, hequal.2.2]
  rcases hzeroCases with h0 | h0 | h0 | h0 | h0
  · have hlocal :
        (y = b + 1 ∧ c = z + 1) ∨
        (z = c + 1 ∧ b = y + 1) ∨
        (y = b + 2 ∧ c = z + 2) ∨
        (z = c + 2 ∧ b = y + 2) := by omega
    rcases hlocal with h | h | h | h
    · exact cornerDifferenceShape_of_e11 .view120 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e11 .view210 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e22 .view120 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e22 .view210 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
  · have hlocal :
        (y = b + 1 ∧ c = z) ∨
        (z = c + 1 ∧ b = y) ∨
        (y = b + 2 ∧ c = z + 1) ∨
        (z = c + 2 ∧ b = y + 1) := by omega
    rcases hlocal with h | h | h | h
    · exact cornerDifferenceShape_of_e11 .view102 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e11 .view201 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211 .view102 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211 .view201 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (y = b + 2 ∧ c = z) ∨
        (z = c + 2 ∧ b = y) ∨
        (y = b + 1 ∧ z = c + 1) := by omega
    rcases hlocal with h | h | h
    · exact cornerDifferenceShape_of_e22 .view102 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e22 .view201 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211_reversed .view012 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (b = y + 1 ∧ c = z) ∨
        (c = z + 1 ∧ b = y) ∨
        (b = y + 2 ∧ z = c + 1) ∨
        (c = z + 2 ∧ y = b + 1) := by omega
    rcases hlocal with h | h | h | h
    · exact cornerDifferenceShape_of_e11 .view012 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e11 .view021 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211_reversed .view102 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211_reversed .view201 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (b = y + 2 ∧ c = z) ∨
        (c = z + 2 ∧ b = y) ∨
        (b = y + 1 ∧ c = z + 1) := by omega
    rcases hlocal with h | h | h
    · exact cornerDifferenceShape_of_e22 .view012 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e22 .view021 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact cornerDifferenceShape_of_e211 .view012 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])

/-- **Lemma B, displacement core.** A positive proper Bad*-negative pair in a
three-dimensional layer with no both-proper cut belongs to the executable
E11/E22/E211 corner-shape predicate.  The arithmetic result is stronger than
this public form: positivity, properness, and Bad*-negativity are not needed
until the side-bit pruning and named-witness stage. -/
theorem corner_shape_classification
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (_hpositive : layer.PositiveCapacities)
    (_hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (_hbad : ¬ layer.BadStar left right)
    (hcorner : ¬ layer.HasBothProperCut) :
    CornerDifferenceShape left right := by
  exact corner_difference_shape_of_not_hasBothProperCut layer left right
    hdimension hleft hright hne hcorner

/-! ## Extremal side data needed by the named witnesses

The displacement classification alone does not say which half of a unit-gap
cut collapses.  The following executable templates retain exactly that side
information. -/

private theorem permute_capacity_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).capacity index =
      layer.capacity (view.toDisplayedIndex index) := by
  interval_cases index <;> cases view <;> rfl

private theorem t0_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hdimension : layer.dimension = 3)
    (hindex : index < 3) :
    (layer.permute view).t0 index =
      layer.t0 (view.toDisplayedIndex index) := by
  simp [t0, permute_totalCapacity layer view hdimension,
    permute_capacity_index layer view index hindex]

private theorem t1_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).t1 index =
      layer.t1 (view.toDisplayedIndex index) := by
  simp [t1, permute_capacity_index layer view index hindex]

private theorem hasBothProperCut_of_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (hcut : (layer.permute view).HasBothProperCut) :
    layer.HasBothProperCut := by
  rw [hasBothProperCut_iff] at hcut ⊢
  rcases hcut with ⟨index, hindex, cut, hcutCapacity, ht0, ht1⟩
  have hindexThree : index < 3 := by simpa using hindex
  refine ⟨view.toDisplayedIndex index, ?_, cut, ?_, ?_, ?_⟩
  · rw [hdimension]
    exact view.toDisplayedIndex_lt_three index hindexThree
  · simpa [permute_capacity_index layer view index hindexThree] using
      hcutCapacity
  · simpa [t0_permute layer view index hdimension hindexThree] using ht0
  · simpa [t1_permute layer view index hindexThree] using ht1

/-- Having a cut strictly inside both attainable endpoints is invariant under
the six displayed-coordinate permutations. -/
theorem hasBothProperCut_permute_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    (layer.permute view).HasBothProperCut ↔ layer.HasBothProperCut := by
  constructor
  · exact hasBothProperCut_of_permute layer view hdimension
  · intro hcut
    apply hasBothProperCut_of_permute (layer.permute view) view.inverse (by simp)
    simpa [permute_inverse layer view hdimension] using hcut

/-- A separating unit gap with no both-proper cut is extremal at at least one
end. -/
theorem unit_gap_extremal_of_not_hasBothProperCut
    (layer : BoundedCompositionLayer) (lower upper : Vertex)
    (index : Nat) (hdimension : layer.dimension = 3) (hindex : index < 3)
    (hlower : layer.IsVertex lower) (hupper : layer.IsVertex upper)
    (hstep : layer.coordinate upper index =
      layer.coordinate lower index + 1)
    (hcorner : ¬ layer.HasBothProperCut) :
    layer.coordinate lower index = layer.t0 index ∨
      layer.coordinate upper index = layer.t1 index := by
  have ht0Lower := coordinateMinimum_le_coordinate_of_isVertex layer index
    lower hdimension hindex hlower
  have hupperT1 := coordinate_le_coordinateMaximum_of_isVertex layer index
    upper hdimension hindex hupper
  have ht0Lower' : layer.t0 index ≤ layer.coordinate lower index := by
    simpa only [t0_eq_coordinateMinimum] using ht0Lower
  have hupperT1' : layer.coordinate upper index ≤ layer.t1 index := by
    simpa only [t1_eq_coordinateMaximum] using hupperT1
  by_contra hnot
  rw [not_or] at hnot
  apply hcorner
  rw [hasBothProperCut_iff]
  refine ⟨index, by omega, layer.coordinate lower index, ?_, ?_, ?_⟩
  · have hupperCapacity := coordinate_le_capacity_of_isVertex_of_dimension_three
      layer upper index hdimension hindex hupper
    omega
  · exact (show layer.t0 index < layer.coordinate lower index by omega)
  · exact (show layer.coordinate lower index + 1 < layer.t1 index by omega)

/-- A separating gap of two with no both-proper cut is extremal at both ends. -/
theorem double_gap_extremal_of_not_hasBothProperCut
    (layer : BoundedCompositionLayer) (lower upper : Vertex)
    (index : Nat) (hdimension : layer.dimension = 3) (hindex : index < 3)
    (hlower : layer.IsVertex lower) (hupper : layer.IsVertex upper)
    (hstep : layer.coordinate upper index =
      layer.coordinate lower index + 2)
    (hcorner : ¬ layer.HasBothProperCut) :
    layer.coordinate lower index = layer.t0 index ∧
      layer.coordinate upper index = layer.t1 index := by
  have ht0Lower := coordinateMinimum_le_coordinate_of_isVertex layer index
    lower hdimension hindex hlower
  have hupperT1 := coordinate_le_coordinateMaximum_of_isVertex layer index
    upper hdimension hindex hupper
  have ht0Lower' : layer.t0 index ≤ layer.coordinate lower index := by
    simpa only [t0_eq_coordinateMinimum] using ht0Lower
  have hupperT1' : layer.coordinate upper index ≤ layer.t1 index := by
    simpa only [t1_eq_coordinateMaximum] using hupperT1
  constructor
  · by_contra hnot
    apply hcorner
    rw [hasBothProperCut_iff]
    refine ⟨index, by omega, layer.coordinate lower index, ?_, ?_, ?_⟩
    · have hupperCapacity := coordinate_le_capacity_of_isVertex_of_dimension_three
        layer upper index hdimension hindex hupper
      omega
    · exact (show layer.t0 index < layer.coordinate lower index by omega)
    · exact (show layer.coordinate lower index + 1 < layer.t1 index by omega)
  · by_contra hnot
    apply hcorner
    rw [hasBothProperCut_iff]
    refine ⟨index, by omega, layer.coordinate lower index + 1, ?_, ?_, ?_⟩
    · have hupperCapacity := coordinate_le_capacity_of_isVertex_of_dimension_three
        layer upper index hdimension hindex hupper
      omega
    · exact (show layer.t0 index < layer.coordinate lower index + 1 by omega)
    · exact (show layer.coordinate lower index + 1 + 1 < layer.t1 index by omega)

/-- E11 together with the lower/upper extremal alternative for each of its
two separating coordinates. -/
def IsE11CornerTemplate (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  IsE11Difference view source target ∧
  (((layer.permute view).coordinate (view.permuteWord source) 0 =
        (layer.permute view).t0 0) ∨
    ((layer.permute view).coordinate (view.permuteWord target) 0 =
        (layer.permute view).t1 0)) ∧
  (((layer.permute view).coordinate (view.permuteWord target) 1 =
        (layer.permute view).t0 1) ∨
    ((layer.permute view).coordinate (view.permuteWord source) 1 =
        (layer.permute view).t1 1))

/-- E22 together with the forced extremality of both ends in both separating
coordinates. -/
def IsE22CornerTemplate (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  IsE22Difference view source target ∧
  (layer.permute view).coordinate (view.permuteWord source) 0 =
      (layer.permute view).t0 0 ∧
  (layer.permute view).coordinate (view.permuteWord target) 0 =
      (layer.permute view).t1 0 ∧
  (layer.permute view).coordinate (view.permuteWord target) 1 =
      (layer.permute view).t0 1 ∧
  (layer.permute view).coordinate (view.permuteWord source) 1 =
      (layer.permute view).t1 1

/-- E211 together with the forced double-gap extrema and the two unit-gap
side alternatives. -/
def IsE211CornerTemplate (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex) : Prop :=
  IsE211Difference view source target ∧
  (layer.permute view).coordinate (view.permuteWord source) 0 =
      (layer.permute view).t0 0 ∧
  (layer.permute view).coordinate (view.permuteWord target) 0 =
      (layer.permute view).t1 0 ∧
  (((layer.permute view).coordinate (view.permuteWord target) 1 =
        (layer.permute view).t0 1) ∨
    ((layer.permute view).coordinate (view.permuteWord source) 1 =
        (layer.permute view).t1 1)) ∧
  (((layer.permute view).coordinate (view.permuteWord target) 2 =
        (layer.permute view).t0 2) ∨
    ((layer.permute view).coordinate (view.permuteWord source) 2 =
        (layer.permute view).t1 2))

/-- The three named corner templates, including side bits, over all coordinate
permutations and both endpoint orientations. -/
def CornerExtremalTemplate (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ view : OrderedPlanarView,
    IsE11CornerTemplate layer view left right ∨
    IsE11CornerTemplate layer view right left ∨
    IsE22CornerTemplate layer view left right ∨
    IsE22CornerTemplate layer view right left ∨
    IsE211CornerTemplate layer view left right ∨
    IsE211CornerTemplate layer view right left

private theorem isE11CornerTemplate_of_difference
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasBothProperCut)
    (hshape : IsE11Difference view source target) :
    IsE11CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed : ¬ displayed.HasBothProperCut := by
    simpa [displayed, hasBothProperCut_permute_iff layer view hdimension] using
      hcorner
  have hzeroStep : displayed.coordinate displayedTarget 0 =
      displayed.coordinate displayedSource 0 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE11Difference, coordinate] using hshape.1
  have honeStep : displayed.coordinate displayedSource 1 =
      displayed.coordinate displayedTarget 1 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE11Difference, coordinate] using hshape.2.1
  exact ⟨hshape,
    unit_gap_extremal_of_not_hasBothProperCut displayed displayedSource
      displayedTarget 0 (by simp [displayed]) (by omega) hsourceDisplayed
      htargetDisplayed hzeroStep hcornerDisplayed,
    unit_gap_extremal_of_not_hasBothProperCut displayed displayedTarget
      displayedSource 1 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed honeStep hcornerDisplayed⟩

private theorem isE22CornerTemplate_of_difference
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasBothProperCut)
    (hshape : IsE22Difference view source target) :
    IsE22CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed : ¬ displayed.HasBothProperCut := by
    simpa [displayed, hasBothProperCut_permute_iff layer view hdimension] using
      hcorner
  have hzeroStep : displayed.coordinate displayedTarget 0 =
      displayed.coordinate displayedSource 0 + 2 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE22Difference, coordinate] using hshape.1
  have honeStep : displayed.coordinate displayedSource 1 =
      displayed.coordinate displayedTarget 1 + 2 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE22Difference, coordinate] using hshape.2.1
  have hzero := double_gap_extremal_of_not_hasBothProperCut displayed
    displayedSource displayedTarget 0 (by simp [displayed]) (by omega)
    hsourceDisplayed htargetDisplayed hzeroStep hcornerDisplayed
  have hone := double_gap_extremal_of_not_hasBothProperCut displayed
    displayedTarget displayedSource 1 (by simp [displayed]) (by omega)
    htargetDisplayed hsourceDisplayed honeStep hcornerDisplayed
  exact ⟨hshape, hzero.1, hzero.2, hone.1, hone.2⟩

private theorem isE211CornerTemplate_of_difference
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasBothProperCut)
    (hshape : IsE211Difference view source target) :
    IsE211CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed : ¬ displayed.HasBothProperCut := by
    simpa [displayed, hasBothProperCut_permute_iff layer view hdimension] using
      hcorner
  have hzeroStep : displayed.coordinate displayedTarget 0 =
      displayed.coordinate displayedSource 0 + 2 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE211Difference, coordinate] using hshape.1
  have honeStep : displayed.coordinate displayedSource 1 =
      displayed.coordinate displayedTarget 1 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE211Difference, coordinate] using hshape.2.1
  have htwoStep : displayed.coordinate displayedSource 2 =
      displayed.coordinate displayedTarget 2 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE211Difference, coordinate] using hshape.2.2
  have hzero := double_gap_extremal_of_not_hasBothProperCut displayed
    displayedSource displayedTarget 0 (by simp [displayed]) (by omega)
    hsourceDisplayed htargetDisplayed hzeroStep hcornerDisplayed
  exact ⟨hshape, hzero.1, hzero.2,
    unit_gap_extremal_of_not_hasBothProperCut displayed displayedTarget
      displayedSource 1 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed honeStep hcornerDisplayed,
    unit_gap_extremal_of_not_hasBothProperCut displayed displayedTarget
      displayedSource 2 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed htwoStep hcornerDisplayed⟩

/-- The exact extremal-side refinement of `corner_shape_classification`.
This is the last common arithmetic boundary before the three named witness
constructions split. -/
theorem corner_extremal_template_classification
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (hbad : ¬ layer.BadStar left right)
    (hcorner : ¬ layer.HasBothProperCut) :
    CornerExtremalTemplate layer left right := by
  have hshape := corner_shape_classification layer left right hpositive hproper
    hdimension hleft hright hne hbad hcorner
  rcases (cornerDifferenceShape_iff left right).1 hshape with
    ⟨view, h | h | h | h | h | h⟩
  · exact ⟨view, Or.inl (isE11CornerTemplate_of_difference layer view
      left right hdimension hleft hright hcorner h)⟩
  · exact ⟨view, Or.inr (Or.inl (isE11CornerTemplate_of_difference layer view
      right left hdimension hright hleft hcorner h))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inl
      (isE22CornerTemplate_of_difference layer view left right hdimension
        hleft hright hcorner h)))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inl
      (isE22CornerTemplate_of_difference layer view right left hdimension
        hright hleft hcorner h))))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (isE211CornerTemplate_of_difference layer view left right hdimension
        hleft hright hcorner h)))))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (isE211CornerTemplate_of_difference layer view right left hdimension
        hright hleft hcorner h)))))⟩

/-! The following closed instance records why the named-witness phase cannot
treat every extremal corner cut as having two collapsed halves. -/

/-- A smallest E22 corner with a proper upper side at the first extremal cut. -/
def e22ExtremalProperSideLayer : BoundedCompositionLayer where
  capacities := [2, 2, 1]
  rank := 2

/-- The coordinate-zero, cut-zero boundary cut in
`e22ExtremalProperSideLayer`. -/
def e22ExtremalProperSideCut : LayerCut e22ExtremalProperSideLayer where
  coordinate := 0
  coordinate_lt_dimension := by decide
  cut := 0
  cut_lt_capacity := by decide

/-- Kernel-checked correction to the proposed all-collapsed shortcut: this
E22 extremal cut has a two-dimensional lower path side but a positive proper
three-dimensional upper side. -/
theorem e22_extremal_cut_has_proper_upper_half :
    e22ExtremalProperSideLayer.PositiveCapacities ∧
    e22ExtremalProperSideLayer.ProperRank ∧
    e22ExtremalProperSideLayer.dimension = 3 ∧
    e22ExtremalProperSideLayer.IsVertex [0, 2, 0] ∧
    e22ExtremalProperSideLayer.IsVertex [2, 0, 0] ∧
    IsE22Difference .view012 [0, 2, 0] [2, 0, 0] ∧
    ¬ e22ExtremalProperSideLayer.HasBothProperCut ∧
    e22ExtremalProperSideCut.IsBoundary ∧
    e22ExtremalProperSideCut.lowerLayer.effectiveDimension = 2 ∧
    e22ExtremalProperSideCut.upperLayer.PositiveCapacities ∧
    e22ExtremalProperSideCut.upperLayer.ProperRank ∧
    e22ExtremalProperSideCut.upperLayer.effectiveDimension = 3 := by
  refine ⟨?_, by simp [e22ExtremalProperSideLayer, ProperRank,
      totalCapacity], by decide,
    by simp [e22ExtremalProperSideLayer, IsVertex, vertices, boundedWords],
    by simp [e22ExtremalProperSideLayer, IsVertex, vertices, boundedWords],
    by decide, by decide,
    by simp [e22ExtremalProperSideCut, LayerCut.IsBoundary],
    by decide, ?_,
    by simp [e22ExtremalProperSideCut, e22ExtremalProperSideLayer,
      LayerCut.upperLayer, ProperRank, totalCapacity, capacity, replaceAt],
    by decide⟩
  · intro coordinate
    fin_cases coordinate <;> decide
  · intro coordinate
    fin_cases coordinate <;> decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
