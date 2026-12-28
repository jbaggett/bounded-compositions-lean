/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinRailBridge
import BrualdiLean.RealizationGraph.TraversalT2.PlanarWideSelection
import BrualdiLean.RealizationGraph.TraversalT2.PlanarE211Witness
import Mathlib.Tactic

/-! # Traversal T2: residual thin selection

This module isolates the exact all-order rail-selection boundary in the thin
proper/proper branch.  Everything after the choice of an E/C/S-uncovered
crossing edge is discharged here, as is the complementary case in which the
endpoint pair has no separating proper cut.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A cut which separates the unordered endpoint pair and is strictly inside
both attainable coordinate endpoints. -/
def HasSeparatingProperCut (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ lowerTerminal upperTerminal : Vertex,
    ∃ cut : LayerCut layer,
      ((lowerTerminal = left ∧ upperTerminal = right) ∨
        (lowerTerminal = right ∧ upperTerminal = left)) ∧
      cut.Separates lowerTerminal upperTerminal ∧
      layer.t0 cut.coordinate < cut.cut ∧
      cut.cut + 1 < layer.t1 cut.coordinate

/-- A separating proper cut together with a crossing edge rejected by neither
recursive half.  This is the concrete selection output of the thin rail
argument, before the standard proper-half constructors are applied. -/
def HasGoodSeparatingProperCut (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ lowerTerminal upperTerminal : Vertex,
    ∃ cut : LayerCut layer,
      ∃ lowerInterface upperInterface : Vertex,
        ((lowerTerminal = left ∧ upperTerminal = right) ∨
          (lowerTerminal = right ∧ upperTerminal = left)) ∧
        cut.Separates lowerTerminal upperTerminal ∧
        layer.t0 cut.coordinate < cut.cut ∧
        cut.cut + 1 < layer.t1 cut.coordinate ∧
        cut.CrossingEdge lowerInterface upperInterface ∧
        ¬ cut.lowerLayer.ECSRejected lowerTerminal lowerInterface ∧
        ¬ cut.upperLayer.ECSRejected
          (cut.translateUpper upperInterface)
          (cut.translateUpper upperTerminal)

/-- The exact residual rail proposition.  Pair-corner cases (those with no
separating proper cut) are deliberately excluded: they are proved from the
existing E11/E22/E211 machinery below. -/
def ThinProperRailSelectionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left right : Vertex,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      layer.IsVertex left →
      layer.IsVertex right →
      left ≠ right →
      ¬ layer.BadStar left right →
      layer.ThinSelectionCase left right →
      layer.HasSeparatingProperCut left right →
      layer.HasGoodSeparatingProperCut left right

/-- Once a good rail edge has been selected, the two ordinary proper-half
constructors give the exact selected-cut package. -/
theorem selectedCutWitness_of_goodSeparatingProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hgood : layer.HasGoodSeparatingProperCut left right) :
    layer.SelectedCutWitness left right := by
  rcases hgood with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩
  have hlowerNe : lowerTerminal ≠ lowerInterface := by
    intro hequal
    apply hlowerGood
    exact Or.inl hequal
  have hlowerBad : ¬ cut.lowerLayer.BadStar lowerTerminal lowerInterface := by
    intro hbad
    apply hlowerGood
    rcases hbad with hcorridor | hsmall
    · exact Or.inr (Or.inl hcorridor)
    · exact Or.inr (Or.inr hsmall)
  have hupperNe : cut.translateUpper upperInterface ≠
      cut.translateUpper upperTerminal := by
    intro hequal
    apply hupperGood
    exact Or.inl hequal
  have hupperBad : ¬ cut.upperLayer.BadStar
      (cut.translateUpper upperInterface)
      (cut.translateUpper upperTerminal) := by
    intro hbad
    apply hupperGood
    rcases hbad with hcorridor | hsmall
    · exact Or.inr (Or.inl hcorridor)
    · exact Or.inr (Or.inr hsmall)
  have hlowerTerminalVertex : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1
  have hlowerInterfaceVertex : cut.lowerLayer.IsVertex lowerInterface :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
      ⟨hedge.1.1, by rw [hedge.2.1]⟩
  have hupperInterfaceVertex : cut.upperLayer.IsVertex
      (cut.translateUpper upperInterface) :=
    cut.upperLayer_isVertex_translateUpper upperInterface
      ⟨hedge.1.2.1, by rw [hedge.2.2]; omega⟩
  have hupperTerminalVertex : cut.upperLayer.IsVertex
      (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
  refine ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    horientation, hseparates, hedge, ?_, ?_⟩
  · exact da_of_proper_half cut.lowerLayer lowerTerminal lowerInterface
      hlowerTerminalVertex hlowerInterfaceVertex
      (lowerLayer_positiveCapacities layer cut hpositive ht0)
      (lowerLayer_properRank layer cut hproper ht0)
      (cut.lowerLayer_dimension.trans hdimension) hlowerNe hlowerBad
  · exact da_of_proper_half cut.upperLayer
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      hupperInterfaceVertex hupperTerminalVertex
      (upperLayer_positiveCapacities layer cut hpositive ht1)
      (upperLayer_properRank layer cut hproper ht1)
      (cut.upperLayer_dimension.trans hdimension) hupperNe hupperBad

/-- Failure of every crossing edge at a displayed proper cut forces both
canonical interface rows into the exact narrow range `2..4`.  The lower
bounds are the proper-interface theorem; the upper bounds are the
unconditional E/C/S covered-rail theorem. -/
theorem failedCanonicalProperRail_lengths_two_to_four
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (ht0 : layer.t0 cut.coordinate < cut.cut)
    (ht1 : cut.cut + 1 < layer.t1 cut.coordinate)
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    2 ≤ layer.rowLength .view012 cut.cut ∧
      layer.rowLength .view012 cut.cut ≤ 4 ∧
      2 ≤ layer.rowLength .view012 (cut.cut + 1) ∧
      layer.rowLength .view012 (cut.cut + 1) ≤ 4 := by
  have hrowBounds := isVertex_planar_bounds layer .view012 lowerTerminal
    hdimension hseparates.1.1
  have hnextBounds := isVertex_planar_bounds layer .view012 upperTerminal
    hdimension hseparates.2.1
  have hlowerRowLower : layer.rowLower .view012 ≤ cut.cut := by
    have hlowerCut : layer.coordinate lowerTerminal 0 ≤ cut.cut := by
      have := hseparates.1.2
      rw [hcoordinate] at this
      exact this
    have hrowLowerZero : layer.rowLower .view012 ≤
        layer.coordinate lowerTerminal 0 := by
      simpa only [OrderedPlanarView.rowCoordinate] using hrowBounds.1
    exact hrowLowerZero.trans hlowerCut
  have hupperRowUpper : cut.cut + 1 ≤ layer.rowUpper .view012 := by
    have hterminalRow : cut.cut + 1 ≤ layer.coordinate upperTerminal 0 := by
      have := hseparates.2.2
      rw [hcoordinate] at this
      omega
    exact hterminalRow.trans (by
      simpa [OrderedPlanarView.rowCoordinate] using hnextBounds.2.1)
  have hlowerUpper := ecsCanonicalRail_le_four layer cut lowerTerminal
    upperTerminal hpositive hproper hlowerRowLower hupperRowUpper hdimension
    hcoordinate ht0 ht1 hseparates.1 hseparates.2 hfailed
  have hlowerLower : 2 ≤ layer.rowLength .view012 cut.cut ∧
      2 ≤ layer.rowLength .view012 (cut.cut + 1) := by
    rcases List.length_eq_three.mp hdimension with
      ⟨a, b, c, hcapacities⟩
    have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
    have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
    have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
    simp [capacity, hcapacities] at ha hb hc
    rw [hcoordinate] at ht0 ht1
    simp [t0, t1, totalCapacity, capacity, hcapacities] at ht0 ht1
    simp [rowLength, rowLower, rowUpper, columnLower, columnUpper, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
    split_ifs <;> omega
  exact ⟨hlowerLower.1, hlowerUpper.1, hlowerLower.2, hlowerUpper.2⟩

/-- The complement of `WideSelectionCase` gives the non-strict wide bound
for every displayed separating proper cut of the endpoint pair. -/
theorem crossingEdges_length_le_threshold_of_not_wide
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right lowerTerminal upperTerminal : Vertex)
    (cut : LayerCut (layer.permute view))
    (horientation :
      (lowerTerminal = view.permuteWord left ∧
          upperTerminal = view.permuteWord right) ∨
        (lowerTerminal = view.permuteWord right ∧
          upperTerminal = view.permuteWord left))
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (ht0 : (layer.permute view).t0 cut.coordinate < cut.cut)
    (ht1 : cut.cut + 1 < (layer.permute view).t1 cut.coordinate)
    (hnotWide : ¬ layer.WideSelectionCase left right) :
    ((layer.permute view).crossingEdges cut).length ≤
      (layer.permute view).wideCutThreshold cut lowerTerminal upperTerminal := by
  by_contra hlength
  apply hnotWide
  refine ⟨view, lowerTerminal, upperTerminal, cut, hcoordinate,
    horientation, hseparates, ht0, ht1, ?_⟩
  omega

/-- At any displayed thin proper cut which has no good crossing edge, the
rail lies in the finite structural boundary `2 ≤ L,U ≤ 4`, and its actual
crossing-edge count is on the non-wide side of the shared threshold. -/
theorem failedDisplayedThinProperRail_boundary
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right lowerTerminal upperTerminal : Vertex)
    (cut : LayerCut (layer.permute view))
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (horientation :
      (lowerTerminal = view.permuteWord left ∧
          upperTerminal = view.permuteWord right) ∨
        (lowerTerminal = view.permuteWord right ∧
          upperTerminal = view.permuteWord left))
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (ht0 : (layer.permute view).t0 cut.coordinate < cut.cut)
    (ht1 : cut.cut + 1 < (layer.permute view).t1 cut.coordinate)
    (hthin : layer.ThinSelectionCase left right)
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    (2 ≤ (layer.permute view).rowLength .view012 cut.cut ∧
      (layer.permute view).rowLength .view012 cut.cut ≤ 4 ∧
      2 ≤ (layer.permute view).rowLength .view012 (cut.cut + 1) ∧
      (layer.permute view).rowLength .view012 (cut.cut + 1) ≤ 4) ∧
    ((layer.permute view).crossingEdges cut).length ≤
      (layer.permute view).wideCutThreshold cut lowerTerminal upperTerminal := by
  constructor
  · exact failedCanonicalProperRail_lengths_two_to_four
      (layer.permute view) cut lowerTerminal upperTerminal
      (permute_positiveCapacities layer view hdimension hpositive)
      (permute_properRank layer view hdimension hproper) (by simp)
      hcoordinate hseparates ht0 ht1 hfailed
  · exact crossingEdges_length_le_threshold_of_not_wide layer view left right
      lowerTerminal upperTerminal cut horientation hcoordinate hseparates ht0
      ht1 hthin.2

/-! ## Pair-corner complement of separating proper cuts -/

theorem hasSeparatingProperCut_swap
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hcut : layer.HasSeparatingProperCut left right) :
    layer.HasSeparatingProperCut right left := by
  rcases hcut with
    ⟨lowerTerminal, upperTerminal, cut, horientation, hseparates, ht0, ht1⟩
  refine ⟨lowerTerminal, upperTerminal, cut, ?_, hseparates, ht0, ht1⟩
  rcases horientation with hforward | hreverse
  · exact Or.inr hforward
  · exact Or.inl hreverse

private theorem coordinate_distance_le_two_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (coordinate : Nat) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hcorner : ¬ layer.HasSeparatingProperCut left right) :
    layer.coordinate left coordinate ≤ layer.coordinate right coordinate + 2 ∧
      layer.coordinate right coordinate ≤
        layer.coordinate left coordinate + 2 := by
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
    let cut : LayerCut layer :=
      { coordinate := coordinate
        coordinate_lt_dimension := hcoordinateDimension
        cut := layer.coordinate right coordinate + 1
        cut_lt_capacity := by omega }
    refine ⟨right, left, cut, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨hright, by simp [cut]⟩, ⟨hleft, by simp [cut]; omega⟩⟩
    · change layer.t0 coordinate < layer.coordinate right coordinate + 1
      simpa only [t0_eq_coordinateMinimum] using
        (show layer.coordinateMinimum coordinate <
          layer.coordinate right coordinate + 1 by omega)
    · change layer.coordinate right coordinate + 1 + 1 <
        layer.t1 coordinate
      simpa only [t1_eq_coordinateMaximum] using
        (show layer.coordinate right coordinate + 1 + 1 <
          layer.coordinateMaximum coordinate by omega)
  · by_contra hnot
    have hgap : layer.coordinate left coordinate + 2 <
        layer.coordinate right coordinate := by omega
    apply hcorner
    let cut : LayerCut layer :=
      { coordinate := coordinate
        coordinate_lt_dimension := hcoordinateDimension
        cut := layer.coordinate left coordinate + 1
        cut_lt_capacity := by omega }
    refine ⟨left, right, cut, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨hleft, by simp [cut]⟩, ⟨hright, by simp [cut]; omega⟩⟩
    · change layer.t0 coordinate < layer.coordinate left coordinate + 1
      simpa only [t0_eq_coordinateMinimum] using
        (show layer.coordinateMinimum coordinate <
          layer.coordinate left coordinate + 1 by omega)
    · change layer.coordinate left coordinate + 1 + 1 < layer.t1 coordinate
      simpa only [t1_eq_coordinateMaximum] using
        (show layer.coordinate left coordinate + 1 + 1 <
          layer.coordinateMaximum coordinate by omega)

private theorem thinCornerDifferenceShape_of_e11
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE11Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2 ⟨view, Or.inl hshape⟩

private theorem thinCornerDifferenceShape_of_e22
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE22Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inl hshape))⟩

private theorem thinCornerDifferenceShape_of_e211
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE211Difference view left right) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hshape))))⟩

private theorem thinCornerDifferenceShape_of_e211_reversed
    (view : OrderedPlanarView) (left right : Vertex)
    (hshape : IsE211Difference view right left) :
    CornerDifferenceShape left right :=
  (cornerDifferenceShape_iff left right).2
    ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hshape))))⟩

set_option maxHeartbeats 1000000 in
-- The complete five-way displacement split is a large Presburger goal.
/-- If the endpoint pair has no separating proper cut, its displacement is
one of the same three E11/E22/E211 shapes as in the layer-corner branch. -/
theorem cornerDifferenceShape_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right)
    (hcorner : ¬ layer.HasSeparatingProperCut left right) :
    CornerDifferenceShape left right := by
  rcases List.length_eq_three.mp hdimension with
    ⟨cap0, cap1, cap2, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer left cap0 cap1 cap2
      hcapacities).mp hleft with
    ⟨a, ha, b, hb, c, hc, rfl, hleftSum⟩
  rcases (isVertex_iff_of_three_capacities layer right cap0 cap1 cap2
      hcapacities).mp hright with
    ⟨x, hx, y, hy, z, hz, rfl, hrightSum⟩
  have hzero := coordinate_distance_le_two_of_not_hasSeparatingProperCut
    layer [a, b, c] [x, y, z] 0 hdimension (by omega) hleft hright hcorner
  have hone := coordinate_distance_le_two_of_not_hasSeparatingProperCut
    layer [a, b, c] [x, y, z] 1 hdimension (by omega) hleft hright hcorner
  have htwo := coordinate_distance_le_two_of_not_hasSeparatingProperCut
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
    · exact thinCornerDifferenceShape_of_e11 .view120 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e11 .view210 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e22 .view120 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e22 .view210 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
  · have hlocal :
        (y = b + 1 ∧ c = z) ∨
        (z = c + 1 ∧ b = y) ∨
        (y = b + 2 ∧ c = z + 1) ∨
        (z = c + 2 ∧ b = y + 1) := by omega
    rcases hlocal with h | h | h | h
    · exact thinCornerDifferenceShape_of_e11 .view102 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e11 .view201 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211 .view102 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211 .view201 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (y = b + 2 ∧ c = z) ∨
        (z = c + 2 ∧ b = y) ∨
        (y = b + 1 ∧ z = c + 1) := by omega
    rcases hlocal with h | h | h
    · exact thinCornerDifferenceShape_of_e22 .view102 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e22 .view201 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211_reversed .view012 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (b = y + 1 ∧ c = z) ∨
        (c = z + 1 ∧ b = y) ∨
        (b = y + 2 ∧ z = c + 1) ∨
        (c = z + 2 ∧ y = b + 1) := by omega
    rcases hlocal with h | h | h | h
    · exact thinCornerDifferenceShape_of_e11 .view012 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e11 .view021 _ _
        (by simp [IsE11Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211_reversed .view102 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211_reversed .view201 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])
  · have hlocal :
        (b = y + 2 ∧ c = z) ∨
        (c = z + 2 ∧ b = y) ∨
        (b = y + 1 ∧ c = z + 1) := by omega
    rcases hlocal with h | h | h
    · exact thinCornerDifferenceShape_of_e22 .view012 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e22 .view021 _ _
        (by simp [IsE22Difference, h0, h.1, h.2])
    · exact thinCornerDifferenceShape_of_e211 .view012 _ _
        (by simp [IsE211Difference, h0, h.1, h.2])

private theorem thin_t0_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hdimension : layer.dimension = 3)
    (hindex : index < 3) :
    (layer.permute view).t0 index =
      layer.t0 (view.toDisplayedIndex index) := by
  simp [t0, permute_totalCapacity layer view hdimension,
    capacity_permute_index layer view index hindex]

private theorem thin_t1_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).t1 index =
      layer.t1 (view.toDisplayedIndex index) := by
  simp [t1, capacity_permute_index layer view index hindex]

private theorem hasSeparatingProperCut_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hcut : layer.HasSeparatingProperCut left right) :
    (layer.permute view).HasSeparatingProperCut
      (view.permuteWord left) (view.permuteWord right) := by
  rcases hcut with
    ⟨lowerTerminal, upperTerminal, cut, horientation, hseparates, ht0, ht1⟩
  let displayedCut := cut.permute view hdimension
  refine ⟨view.permuteWord lowerTerminal, view.permuteWord upperTerminal,
    displayedCut, ?_, cut.separates_permuteWord view lowerTerminal
      upperTerminal hdimension hseparates, ?_, ?_⟩
  · exact horientation.imp
      (fun h => ⟨congrArg view.permuteWord h.1,
        congrArg view.permuteWord h.2⟩)
      (fun h => ⟨congrArg view.permuteWord h.1,
        congrArg view.permuteWord h.2⟩)
  · have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayedCoordinate : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    change (layer.permute view).t0 (view.fromDisplayedIndex cut.coordinate) <
      cut.cut
    rw [thin_t0_permute_index layer view _ hdimension hdisplayedCoordinate,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact ht0
  · have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayedCoordinate : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    change cut.cut + 1 <
      (layer.permute view).t1 (view.fromDisplayedIndex cut.coordinate)
    rw [thin_t1_permute_index layer view _ hdisplayedCoordinate,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact ht1

theorem hasSeparatingProperCut_permute_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).HasSeparatingProperCut
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.HasSeparatingProperCut left right := by
  constructor
  · intro hcut
    have hinverse := hasSeparatingProperCut_permute (layer.permute view)
      view.inverse (view.permuteWord left) (view.permuteWord right) (by simp)
      hcut
    simpa [permute_inverse layer view hdimension,
      view.permuteWord_inverse_permuteWord left
        ((layer.isVertex_length left hleft).trans hdimension),
      view.permuteWord_inverse_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] using hinverse
  · exact hasSeparatingProperCut_permute layer view left right hdimension

/-! ## Exact compatibility boundary for the remaining proper rails -/

/-- E/C/S rejection is invariant under displaying all three coordinates in
a new order. -/
theorem ecsRejected_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).ECSRejected
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.ECSRejected left right := by
  have hleftLength := (layer.isVertex_length left hleft).trans hdimension
  have hrightLength := (layer.isVertex_length right hright).trans hdimension
  have heq : view.permuteWord left = view.permuteWord right ↔ left = right := by
    constructor
    · intro h
      have := congrArg view.restoreWord h
      simpa [view.restoreWord_permuteWord left hleftLength,
        view.restoreWord_permuteWord right hrightLength] using this
    · exact fun h => congrArg view.permuteWord h
  constructor
  · rintro (hequal | hcorridor | hsmall)
    · exact Or.inl (heq.mp hequal)
    · exact Or.inr (Or.inl
        ((corridor_permuteWord_iff layer view left right hdimension hleft
          hright).1 hcorridor))
    · exact Or.inr (Or.inr
        ((smallFactorStar_permuteWord_iff layer view left right hdimension
          hleft hright).1 hsmall))
  · rintro (hequal | hcorridor | hsmall)
    · exact Or.inl (heq.mpr hequal)
    · exact Or.inr (Or.inl
        ((corridor_permuteWord_iff layer view left right hdimension hleft
          hright).2 hcorridor))
    · exact Or.inr (Or.inr
        ((smallFactorStar_permuteWord_iff layer view left right hdimension
          hleft hright).2 hsmall))

private theorem hasGoodSeparatingProperCut_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hgood : layer.HasGoodSeparatingProperCut left right) :
    (layer.permute view).HasGoodSeparatingProperCut
      (view.permuteWord left) (view.permuteWord right) := by
  rcases hgood with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩
  let displayedCut := cut.permute view hdimension
  have hlowerTerminal : layer.IsVertex lowerTerminal := hseparates.1.1
  have hupperTerminal : layer.IsVertex upperTerminal := hseparates.2.1
  have hlowerInterface : layer.IsVertex lowerInterface := hedge.1.1
  have hupperInterface : layer.IsVertex upperInterface := hedge.1.2.1
  have ht0Displayed :
      (layer.permute view).t0 displayedCut.coordinate < displayedCut.cut := by
    have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayedCoordinate : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    change (layer.permute view).t0 (view.fromDisplayedIndex cut.coordinate) <
      cut.cut
    rw [thin_t0_permute_index layer view _ hdimension hdisplayedCoordinate,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact ht0
  have ht1Displayed : displayedCut.cut + 1 <
      (layer.permute view).t1 displayedCut.coordinate := by
    have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayedCoordinate : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    change cut.cut + 1 <
      (layer.permute view).t1 (view.fromDisplayedIndex cut.coordinate)
    rw [thin_t1_permute_index layer view _ hdisplayedCoordinate,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact ht1
  have hlowerGoodDisplayed : ¬ displayedCut.lowerLayer.ECSRejected
      (view.permuteWord lowerTerminal) (view.permuteWord lowerInterface) := by
    rw [← cut.permute_lowerLayer view hdimension]
    exact (not_congr (ecsRejected_permuteWord_iff cut.lowerLayer view
      lowerTerminal lowerInterface (cut.lowerLayer_dimension.trans hdimension)
      (cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
      (cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
        ⟨hlowerInterface, by rw [hedge.2.1]⟩))).2 hlowerGood
  have hupperGoodDisplayed : ¬ displayedCut.upperLayer.ECSRejected
      (displayedCut.translateUpper (view.permuteWord upperInterface))
      (displayedCut.translateUpper (view.permuteWord upperTerminal)) := by
    rw [← cut.permute_upperLayer view hdimension,
      ← cut.permuteWord_translateUpper view hdimension upperInterface
        ((layer.isVertex_length upperInterface hupperInterface).trans hdimension),
      ← cut.permuteWord_translateUpper view hdimension upperTerminal
        ((layer.isVertex_length upperTerminal hupperTerminal).trans hdimension)]
    exact (not_congr (ecsRejected_permuteWord_iff cut.upperLayer view
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      (cut.upperLayer_dimension.trans hdimension)
      (cut.upperLayer_isVertex_translateUpper upperInterface
        ⟨hupperInterface, by rw [hedge.2.2]; omega⟩)
      (cut.upperLayer_isVertex_translateUpper upperTerminal
        hseparates.2))).2 hupperGood
  refine ⟨view.permuteWord lowerTerminal, view.permuteWord upperTerminal,
    displayedCut, view.permuteWord lowerInterface, view.permuteWord upperInterface,
    ?_, cut.separates_permuteWord view lowerTerminal upperTerminal hdimension
      hseparates, ht0Displayed, ht1Displayed,
    cut.crossingEdge_permuteWord view lowerInterface upperInterface hdimension
      hedge, hlowerGoodDisplayed, hupperGoodDisplayed⟩
  exact horientation.imp
    (fun h => ⟨congrArg view.permuteWord h.1,
      congrArg view.permuteWord h.2⟩)
    (fun h => ⟨congrArg view.permuteWord h.1,
      congrArg view.permuteWord h.2⟩)

/-- The concrete good-cut predicate is invariant under every displayed
coordinate permutation. -/
theorem hasGoodSeparatingProperCut_permute_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).HasGoodSeparatingProperCut
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.HasGoodSeparatingProperCut left right := by
  constructor
  · intro hgood
    have hinverse := hasGoodSeparatingProperCut_permute
      (layer.permute view) view.inverse
      (view.permuteWord left) (view.permuteWord right) (by simp) hgood
    simpa [permute_inverse layer view hdimension,
      view.permuteWord_inverse_permuteWord left
        ((layer.isVertex_length left hleft).trans hdimension),
      view.permuteWord_inverse_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] using hinverse
  · exact hasGoodSeparatingProperCut_permute layer view left right hdimension

/-- Endpoint order is immaterial to the concrete good-cut package. -/
theorem hasGoodSeparatingProperCut_swap
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hgood : layer.HasGoodSeparatingProperCut left right) :
    layer.HasGoodSeparatingProperCut right left := by
  rcases hgood with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩
  exact ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    horientation.symm, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩

/-- The fixed upper-half residue used by the resistant diagonal switch is
rejected by neither equality, Corridor, nor SmallFactor*. -/
theorem diagonalUpper_ecs_uncovered :
    ¬ (({ capacities := [3, 2, 3], rank := 3 } :
      BoundedCompositionLayer).ECSRejected [0, 2, 1] [2, 1, 0]) := by
  rintro (heq | hcorridor | hsmall)
  · simp at heq
  · rcases hcorridor with
      ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [coordinate, OrderedPlanarView.rowCoordinate] at hrow
  · exact ((smallFactorStarB_eq_false_iff
      ({ capacities := [3, 2, 3], rank := 3 } :
        BoundedCompositionLayer) [0, 2, 1] [2, 1, 0]).1 (by decide)) hsmall

set_option maxHeartbeats 1000000 in
-- The symbolic parameter family and its two obstruction exclusions need a
-- larger elaboration budget than the surrounding transport lemmas.
/-- Every member of the all-order resistant diagonal family has a concrete
good cut after switching to its long coordinate. -/
theorem canonicalDiagonal_hasGoodSeparatingProperCut (m : Nat) (hm : 5 ≤ m) :
    let layer : BoundedCompositionLayer :=
      { capacities := [m, 2, 3], rank := m }
    layer.HasGoodSeparatingProperCut
      [m - 4, 1, 3] [m - 1, 1, 0] := by
  dsimp
  let layer : BoundedCompositionLayer :=
    { capacities := [m, 2, 3], rank := m }
  let lowerTerminal : Vertex := [m - 4, 1, 3]
  let upperTerminal : Vertex := [m - 1, 1, 0]
  let lowerInterface : Vertex := [m - 4, 2, 2]
  let upperInterface : Vertex := [m - 4 + 1, 2, 2 - 1]
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by simp [layer, dimension]
      cut := m - 4
      cut_lt_capacity := by simp [layer, capacity]; omega }
  have hlowerTerminal : layer.IsVertex lowerTerminal := by
    have h : ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer).IsVertex [m - 4, 1, 3] := by
      apply (isVertex_iff_of_three_capacities _ _ m 2 3 rfl).2
      simp
      omega
    simpa [layer, lowerTerminal] using h
  have hupperTerminal : layer.IsVertex upperTerminal := by
    have h : ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer).IsVertex [m - 1, 1, 0] := by
      apply (isVertex_iff_of_three_capacities _ _ m 2 3 rfl).2
      simp
      omega
    simpa [layer, upperTerminal] using h
  have hlowerInterface : layer.IsVertex lowerInterface := by
    have h : ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer).IsVertex [m - 4, 2, 2] := by
      apply (isVertex_iff_of_three_capacities _ _ m 2 3 rfl).2
      simp
      omega
    simpa [layer, lowerInterface] using h
  have hupperInterface : layer.IsVertex upperInterface := by
    have h : ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer).IsVertex [m - 4 + 1, 2, 2 - 1] := by
      apply (isVertex_iff_of_three_capacities _ _ m 2 3 rfl).2
      simp
      omega
    simpa [layer, upperInterface] using h
  have hseparates : current.Separates lowerTerminal upperTerminal := by
    exact ⟨⟨hlowerTerminal, by simp [current, lowerTerminal, coordinate]⟩,
      ⟨hupperTerminal, by simp [current, upperTerminal, coordinate]; omega⟩⟩
  have ht0 : layer.t0 current.coordinate < current.cut := by
    simp [layer, current, t0, totalCapacity, capacity]
    omega
  have ht1 : current.cut + 1 < layer.t1 current.coordinate := by
    simp [layer, current, t1, capacity]
    omega
  have hedge : current.CrossingEdge lowerInterface upperInterface := by
    simpa [lowerInterface, upperInterface] using
      (crossingEdge_zero_gain_loss_two layer (m - 4) 2 2 current
        (by simp [layer, dimension]) rfl rfl hlowerInterface hupperInterface
        (by omega))
  have hlowerGood : ¬ current.lowerLayer.ECSRejected
      lowerTerminal lowerInterface := by
    have hlowerLayer : current.lowerLayer =
        ({ capacities := [m - 4, 2, 3], rank := m } :
          BoundedCompositionLayer) := by
      rfl
    intro hrejected
    rcases hrejected with hequal | hcorridor | hsmall
    · simp [lowerTerminal, lowerInterface] at hequal
    · have hbad : current.lowerLayer.BadStar lowerTerminal lowerInterface :=
        Or.inl hcorridor
      exact (not_badStar_of_distinct_max_coordinate current.lowerLayer
        lowerTerminal lowerInterface
        (current.lowerLayer_dimension.trans (by simp [layer, dimension]))
        (current.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
        (current.lowerLayer_isVertex_of_onLowerSide lowerInterface
          ⟨hlowerInterface, by rw [hedge.2.1]⟩)
        (by rw [hlowerLayer]; simp [lowerTerminal, coordinate, capacity])
        (by rw [hlowerLayer]; simp [lowerInterface, coordinate, capacity])
        (by simp [lowerTerminal, lowerInterface])) hbad
    · have hbad : current.lowerLayer.BadStar lowerTerminal lowerInterface :=
        Or.inr hsmall
      exact (not_badStar_of_distinct_max_coordinate current.lowerLayer
        lowerTerminal lowerInterface
        (current.lowerLayer_dimension.trans (by simp [layer, dimension]))
        (current.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
        (current.lowerLayer_isVertex_of_onLowerSide lowerInterface
          ⟨hlowerInterface, by rw [hedge.2.1]⟩)
        (by rw [hlowerLayer]; simp [lowerTerminal, coordinate, capacity])
        (by rw [hlowerLayer]; simp [lowerInterface, coordinate, capacity])
        (by simp [lowerTerminal, lowerInterface])) hbad
  have hupperGood : ¬ current.upperLayer.ECSRejected
      (current.translateUpper upperInterface)
      (current.translateUpper upperTerminal) := by
    have hupperLayer : current.upperLayer =
        ({ capacities := [3, 2, 3], rank := 3 } :
          BoundedCompositionLayer) := by
      have hmSub : m - (m - 4) - 1 = 3 := by omega
      simp only [current, LayerCut.upperLayer, layer]
      simp [capacity, hmSub, replaceAt]
    have hinterfaceTranslate : current.translateUpper upperInterface =
        [0, 2, 1] := by
      simp only [current, LayerCut.translateUpper, upperInterface, layer]
      simp [coordinate, replaceAt]
    have hterminalTranslate : current.translateUpper upperTerminal =
        [2, 1, 0] := by
      have hmSub : (m - 1) - (m - 4) - 1 = 2 := by omega
      simp only [current, LayerCut.translateUpper, upperTerminal, layer]
      simp [coordinate, hmSub, replaceAt]
    rw [hupperLayer, hinterfaceTranslate, hterminalTranslate]
    exact diagonalUpper_ecs_uncovered
  exact ⟨lowerTerminal, upperTerminal, current, lowerInterface, upperInterface,
    Or.inl ⟨rfl, rfl⟩, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩

/-- The sole-cut diagonal normal form, allowing all coordinate orders and
both endpoint orientations. -/
def ThinProperRailDiagonalNormalForm (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ view : OrderedPlanarView, ∃ m : Nat,
    5 ≤ m ∧
    layer.permute view =
      ({ capacities := [m, 2, 3], rank := m } : BoundedCompositionLayer) ∧
    ((view.permuteWord left = [m - 4, 1, 3] ∧
        view.permuteWord right = [m - 1, 1, 0]) ∨
      (view.permuteWord left = [m - 1, 1, 0] ∧
        view.permuteWord right = [m - 4, 1, 3]))

/-- The diagonal normal form already supplies the switched-coordinate good
cut; no further rail-selection assumption is used. -/
theorem hasGoodSeparatingProperCut_of_diagonalNormalForm
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hform : ThinProperRailDiagonalNormalForm layer left right) :
    layer.HasGoodSeparatingProperCut left right := by
  rcases hform with ⟨view, m, hm, hlayer, horientation⟩
  have hcanonical := canonicalDiagonal_hasGoodSeparatingProperCut m hm
  have hdisplayed : (layer.permute view).HasGoodSeparatingProperCut
      (view.permuteWord left) (view.permuteWord right) := by
    rw [hlayer]
    rcases horientation with hforward | hreverse
    · simpa [hforward.1, hforward.2] using hcanonical
    · simpa [hreverse.1, hreverse.2] using
        (hasGoodSeparatingProperCut_swap
          ({ capacities := [m, 2, 3], rank := m } :
            BoundedCompositionLayer) [m - 4, 1, 3] [m - 1, 1, 0]
          hcanonical)
  exact (hasGoodSeparatingProperCut_permute_iff layer view left right
    hdimension hleft hright).1 hdisplayed

/-- The length-two collision alternative produced by the sole-cut
classification.  It is stated after a display so all three collision
coordinates share one definition. -/
def ThinProperRailInternalLengthTwoCollision
    (layer : BoundedCompositionLayer) (left right : Vertex) : Prop :=
  ∃ view : OrderedPlanarView, ∃ row : Nat,
    (layer.permute view).rowLower .view012 < row ∧
    row < (layer.permute view).rowUpper .view012 ∧
    (layer.permute view).rowLength .view012 row = 2 ∧
    ((view.permuteWord left = (layer.permute view).rowLowerEndpoint row ∧
        view.permuteWord right = (layer.permute view).rowUpperEndpoint row) ∨
      (view.permuteWord left = (layer.permute view).rowUpperEndpoint row ∧
        view.permuteWord right = (layer.permute view).rowLowerEndpoint row))

/-- An internal length-two collision is exactly a Corridor obstruction, in
the original coordinate order. -/
theorem badStar_of_internalLengthTwoCollision
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hcollision :
      ThinProperRailInternalLengthTwoCollision layer left right) :
    layer.BadStar left right := by
  rcases hcollision with
    ⟨view, row, hrowLower, hrowUpper, hlength, horientation⟩
  have hcorridor := corridor_rowEndpoints_of_internal_length_two
    (layer.permute view) row (by simp) hrowLower hrowUpper hlength
  have hdisplayed : (layer.permute view).Corridor
      (view.permuteWord left) (view.permuteWord right) := by
    rcases horientation with hforward | hreverse
    · simpa [hforward.1, hforward.2] using hcorridor
    · simpa [hreverse.1, hreverse.2] using
        (corridor_symm (layer.permute view)
          ((layer.permute view).rowLowerEndpoint row)
          ((layer.permute view).rowUpperEndpoint row) hcorridor)
  exact Or.inl ((corridor_permuteWord_iff layer view left right hdimension
    hleft hright).1 hdisplayed)

/-- A fixed oriented cut is a candidate in the proper/proper rail interval. -/
def IsSeparatingProperRailCut {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Prop :=
  cut.Separates lowerTerminal upperTerminal ∧
  layer.t0 cut.coordinate < cut.cut ∧
  cut.cut + 1 < layer.t1 cut.coordinate

/-- An actual E/C/S-uncovered crossing edge at one oriented proper cut. -/
def HasGoodRailEdgeAt {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Prop :=
  ∃ lowerInterface upperInterface : Vertex,
    cut.CrossingEdge lowerInterface upperInterface ∧
    ¬ cut.lowerLayer.ECSRejected lowerTerminal lowerInterface ∧
    ¬ cut.upperLayer.ECSRejected
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)

/-- Every crossing edge of the cut is covered by one of the two concrete
E/C/S windows. -/
def FailedProperRailAt {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Prop :=
  ∀ lowerInterface upperInterface,
    cut.CrossingEdge lowerInterface upperInterface →
      cut.lowerLayer.ECSRejected lowerTerminal lowerInterface ∨
      cut.upperLayer.ECSRejected
        (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)

/-- The first separating proper candidate in a fixed coordinate and
endpoint orientation. -/
def IsLowerExtremalSeparatingProperRailCut
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) : Prop :=
  IsSeparatingProperRailCut cut lowerTerminal upperTerminal ∧
  ∀ other : LayerCut layer,
    other.coordinate = cut.coordinate →
    IsSeparatingProperRailCut other lowerTerminal upperTerminal →
      cut.cut ≤ other.cut

/-- The first and last candidates in this coordinate coincide. -/
def IsSoleSeparatingProperRailCut {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Prop :=
  ∀ other : LayerCut layer,
    other.coordinate = cut.coordinate →
    IsSeparatingProperRailCut other lowerTerminal upperTerminal →
      other.cut = cut.cut

/-- The rescued cut is the immediate successor of the failed lower-extremal
candidate. -/
def IsImmediateSuccessorCut {layer : BoundedCompositionLayer}
    (cut rescued : LayerCut layer) : Prop :=
  rescued.coordinate = cut.coordinate ∧ rescued.cut = cut.cut + 1

private theorem hasGoodSeparatingProperCut_of_goodRailEdgeAt
    (layer : BoundedCompositionLayer)
    (left right lowerTerminal upperTerminal : Vertex) (cut : LayerCut layer)
    (horientation : (lowerTerminal = left ∧ upperTerminal = right) ∨
      (lowerTerminal = right ∧ upperTerminal = left))
    (hproper : IsSeparatingProperRailCut cut lowerTerminal upperTerminal)
    (hgood : HasGoodRailEdgeAt cut lowerTerminal upperTerminal) :
    layer.HasGoodSeparatingProperCut left right := by
  rcases hgood with
    ⟨lowerInterface, upperInterface, hedge, hlowerGood, hupperGood⟩
  exact ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    horientation, hproper.1, hproper.2.1, hproper.2.2, hedge,
    hlowerGood, hupperGood⟩

private theorem failedProperRailAt_of_not_hasGoodRailEdgeAt
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hnotGood : ¬ HasGoodRailEdgeAt cut lowerTerminal upperTerminal) :
    FailedProperRailAt cut lowerTerminal upperTerminal := by
  intro lowerInterface upperInterface hedge
  by_cases hlower : cut.lowerLayer.ECSRejected lowerTerminal lowerInterface
  · exact Or.inl hlower
  · by_cases hupper : cut.upperLayer.ECSRejected
        (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
    · exact Or.inr hupper
    · exact False.elim (hnotGood
        ⟨lowerInterface, upperInterface, hedge, hlower, hupper⟩)

private theorem exists_lowerExtremalSeparatingProperRailCut
    {layer : BoundedCompositionLayer} (base : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hbase : IsSeparatingProperRailCut base lowerTerminal upperTerminal) :
    ∃ cut : LayerCut layer,
      cut.coordinate = base.coordinate ∧
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal := by
  classical
  let P : Nat → Prop := fun n => ∃ cut : LayerCut layer,
    cut.coordinate = base.coordinate ∧ cut.cut = n ∧
      IsSeparatingProperRailCut cut lowerTerminal upperTerminal
  have hP : ∃ n, P n := ⟨base.cut, base, rfl, rfl, hbase⟩
  obtain ⟨cut, hcoordinate, hcut, hproper⟩ := Nat.find_spec hP
  refine ⟨cut, hcoordinate, hproper, ?_⟩
  intro other hotherCoordinate hotherProper
  have hotherP : P other.cut :=
    ⟨other, hotherCoordinate.trans hcoordinate, rfl, hotherProper⟩
  have hminimal := Nat.find_min' hP hotherP
  rw [hcut]
  exact hminimal

/-- A nonsole lower-extremal candidate always has an actual immediately
adjacent separating proper candidate.  The remaining issue is whether that
adjacent cut has an uncovered edge. -/
theorem exists_immediateSuccessorSeparatingProperRailCut
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hextremal : IsLowerExtremalSeparatingProperRailCut
      cut lowerTerminal upperTerminal)
    (hnotSole : ¬ IsSoleSeparatingProperRailCut
      cut lowerTerminal upperTerminal) :
    ∃ rescued : LayerCut layer,
      IsImmediateSuccessorCut cut rescued ∧
      IsSeparatingProperRailCut rescued lowerTerminal upperTerminal := by
  classical
  have hother : ∃ other : LayerCut layer,
      other.coordinate = cut.coordinate ∧
      IsSeparatingProperRailCut other lowerTerminal upperTerminal ∧
      other.cut ≠ cut.cut := by
    by_contra hnone
    apply hnotSole
    intro other hcoordinate hproper
    by_contra hne
    apply hnone
    exact ⟨other, hcoordinate, hproper, hne⟩
  rcases hother with ⟨other, hcoordinate, hotherProper, hne⟩
  have hle := hextremal.2 other hcoordinate hotherProper
  have hlt : cut.cut < other.cut := lt_of_le_of_ne hle (Ne.symm hne)
  have hotherCapacity : other.cut < layer.capacity cut.coordinate := by
    simpa [hcoordinate] using other.cut_lt_capacity
  let rescued : LayerCut layer :=
    { coordinate := cut.coordinate
      coordinate_lt_dimension := cut.coordinate_lt_dimension
      cut := cut.cut + 1
      cut_lt_capacity := by omega }
  have hseparates : rescued.Separates lowerTerminal upperTerminal := by
    exact ⟨⟨hextremal.1.1.1.1, by
      simpa [rescued] using le_trans hextremal.1.1.1.2 (Nat.le_succ cut.cut)⟩,
      ⟨hotherProper.1.2.1, by
        have := hotherProper.1.2.2
        rw [hcoordinate] at this
        simp [rescued]
        omega⟩⟩
  refine ⟨rescued, ⟨rfl, rfl⟩, hseparates, ?_, ?_⟩
  · have := hextremal.1.2.1
    simp [rescued] at this ⊢
    omega
  · have := hotherProper.2.2
    rw [hcoordinate] at this
    simp [rescued] at this ⊢
    omega

/-- Exact nonsole parent-compatibility boundary: a failed first proper cut
with another same-coordinate candidate is rescued at the immediate next
proper cut. -/
def ThinProperRailAdjacentRescueStatement : Prop :=
  ∀ layer : BoundedCompositionLayer, ∀ left right : Vertex,
    layer.PositiveCapacities →
    layer.ProperRank →
    layer.dimension = 3 →
    layer.IsVertex left →
    layer.IsVertex right →
    left ≠ right →
    ¬ layer.BadStar left right →
    layer.ThinSelectionCase left right →
    ∀ lowerTerminal upperTerminal : Vertex, ∀ cut : LayerCut layer,
      ((lowerTerminal = left ∧ upperTerminal = right) ∨
        (lowerTerminal = right ∧ upperTerminal = left)) →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      ¬ IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      ∃ rescued : LayerCut layer,
        IsImmediateSuccessorCut cut rescued ∧
        IsSeparatingProperRailCut rescued lowerTerminal upperTerminal ∧
        HasGoodRailEdgeAt rescued lowerTerminal upperTerminal

/-- Exact sole-cut parent classification boundary.  Its first alternative is
the transported diagonal family with the proved switched cut; its second is
the length-two collision already proved to be Bad*. -/
def ThinProperRailSoleFailureClassificationStatement : Prop :=
  ∀ layer : BoundedCompositionLayer, ∀ left right : Vertex,
    layer.PositiveCapacities →
    layer.ProperRank →
    layer.dimension = 3 →
    layer.IsVertex left →
    layer.IsVertex right →
    left ≠ right →
    ¬ layer.BadStar left right →
    layer.ThinSelectionCase left right →
    ∀ lowerTerminal upperTerminal : Vertex, ∀ cut : LayerCut layer,
      ((lowerTerminal = left ∧ upperTerminal = right) ∨
        (lowerTerminal = right ∧ upperTerminal = left)) →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      ThinProperRailDiagonalNormalForm layer left right ∨
        ThinProperRailInternalLengthTwoCollision layer left right

/-- The two exact parent-compatibility obligations remaining after the local
rail and diagonal-switch arguments. -/
def ThinProperRailCompatibilityStatement : Prop :=
  ThinProperRailAdjacentRescueStatement ∧
    ThinProperRailSoleFailureClassificationStatement

/-- The residual thin proper-rail selector follows from precisely the
nonsole adjacent-rescue and sole-cut classification propositions. -/
theorem thinProperRailSelection_of_compatibility
    (hcompatibility : ThinProperRailCompatibilityStatement) :
    ThinProperRailSelectionStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
    hthin hseparating
  rcases hseparating with
    ⟨lowerTerminal, upperTerminal, base, horientation, hseparates, ht0, ht1⟩
  have hbase : IsSeparatingProperRailCut base lowerTerminal upperTerminal :=
    ⟨hseparates, ht0, ht1⟩
  obtain ⟨first, _, hfirstExtremal⟩ :=
    exists_lowerExtremalSeparatingProperRailCut base lowerTerminal
      upperTerminal hbase
  by_cases hfirstGood : HasGoodRailEdgeAt first lowerTerminal upperTerminal
  · exact hasGoodSeparatingProperCut_of_goodRailEdgeAt layer left right
      lowerTerminal upperTerminal first horientation hfirstExtremal.1 hfirstGood
  · have hfirstFailed := failedProperRailAt_of_not_hasGoodRailEdgeAt first
      lowerTerminal upperTerminal hfirstGood
    by_cases hsole :
        IsSoleSeparatingProperRailCut first lowerTerminal upperTerminal
    · rcases hcompatibility.2 layer left right hpositive hproper hdimension
        hleft hright hne hbad hthin lowerTerminal upperTerminal first
        horientation hfirstExtremal hsole hfirstFailed with hnormal | hcollision
      · exact hasGoodSeparatingProperCut_of_diagonalNormalForm layer left right
          hdimension hleft hright hnormal
      · exact False.elim (hbad
          (badStar_of_internalLengthTwoCollision layer left right hdimension
            hleft hright hcollision))
    · rcases hcompatibility.1 layer left right hpositive hproper hdimension
        hleft hright hne hbad hthin lowerTerminal upperTerminal first
        horientation hfirstExtremal hsole hfirstFailed with
        ⟨rescued, _, hrescuedProper, hrescuedGood⟩
      exact hasGoodSeparatingProperCut_of_goodRailEdgeAt layer left right
        lowerTerminal upperTerminal rescued horientation hrescuedProper
        hrescuedGood

private theorem unit_gap_extremal_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (lower upper : Vertex)
    (index : Nat) (hdimension : layer.dimension = 3) (hindex : index < 3)
    (hlower : layer.IsVertex lower) (hupper : layer.IsVertex upper)
    (hstep : layer.coordinate upper index =
      layer.coordinate lower index + 1)
    (hcorner : ¬ layer.HasSeparatingProperCut lower upper) :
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
  have hcoordinateDimension : index < layer.dimension := by omega
  let cut : LayerCut layer :=
    { coordinate := index
      coordinate_lt_dimension := hcoordinateDimension
      cut := layer.coordinate lower index
      cut_lt_capacity := by
        have hupperCapacity :=
          coordinate_le_capacity_of_isVertex_of_dimension_three layer upper
            index hdimension hindex hupper
        omega }
  refine ⟨lower, upper, cut, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨hlower, by simp [cut]⟩,
      ⟨hupper, by simp [cut, hstep]⟩⟩
  · simpa [cut] using (show layer.t0 index <
      layer.coordinate lower index by omega)
  · simpa [cut, hstep] using (show layer.coordinate lower index + 1 <
      layer.t1 index by omega)

private theorem double_gap_extremal_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (lower upper : Vertex)
    (index : Nat) (hdimension : layer.dimension = 3) (hindex : index < 3)
    (hlower : layer.IsVertex lower) (hupper : layer.IsVertex upper)
    (hstep : layer.coordinate upper index =
      layer.coordinate lower index + 2)
    (hcorner : ¬ layer.HasSeparatingProperCut lower upper) :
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
  have hcoordinateDimension : index < layer.dimension := by omega
  constructor
  · by_contra hnot
    apply hcorner
    let cut : LayerCut layer :=
      { coordinate := index
        coordinate_lt_dimension := hcoordinateDimension
        cut := layer.coordinate lower index
        cut_lt_capacity := by
          have hupperCapacity :=
            coordinate_le_capacity_of_isVertex_of_dimension_three layer upper
              index hdimension hindex hupper
          omega }
    refine ⟨lower, upper, cut, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨hlower, by simp [cut]⟩,
        ⟨hupper, by simp [cut, hstep]⟩⟩
    · simpa [cut] using (show layer.t0 index <
        layer.coordinate lower index by omega)
    · simpa [cut, hstep] using (show layer.coordinate lower index + 1 <
        layer.t1 index by omega)
  · by_contra hnot
    apply hcorner
    let cut : LayerCut layer :=
      { coordinate := index
        coordinate_lt_dimension := hcoordinateDimension
        cut := layer.coordinate lower index + 1
        cut_lt_capacity := by
          have hupperCapacity :=
            coordinate_le_capacity_of_isVertex_of_dimension_three layer upper
              index hdimension hindex hupper
          omega }
    refine ⟨lower, upper, cut, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨hlower, by simp [cut]⟩,
        ⟨hupper, by simp [cut, hstep]⟩⟩
    · simpa [cut] using (show layer.t0 index <
        layer.coordinate lower index + 1 by omega)
    · simpa [cut, hstep] using (show layer.coordinate lower index + 1 + 1 <
        layer.t1 index by omega)

private theorem isE11CornerTemplate_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasSeparatingProperCut source target)
    (hshape : IsE11Difference view source target) :
    IsE11CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed :
      ¬ displayed.HasSeparatingProperCut displayedSource displayedTarget := by
    intro hcut
    apply hcorner
    exact (hasSeparatingProperCut_permute_iff layer view source target
      hdimension hsource htarget).1 hcut
  have hcornerDisplayedSwap :
      ¬ displayed.HasSeparatingProperCut displayedTarget displayedSource := by
    intro hcut
    exact hcornerDisplayed
      (hasSeparatingProperCut_swap displayed displayedTarget displayedSource hcut)
  have hzeroStep : displayed.coordinate displayedTarget 0 =
      displayed.coordinate displayedSource 0 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE11Difference, coordinate] using hshape.1
  have honeStep : displayed.coordinate displayedSource 1 =
      displayed.coordinate displayedTarget 1 + 1 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE11Difference, coordinate] using hshape.2.1
  exact ⟨hshape,
    unit_gap_extremal_of_not_hasSeparatingProperCut displayed displayedSource
      displayedTarget 0 (by simp [displayed]) (by omega) hsourceDisplayed
      htargetDisplayed hzeroStep hcornerDisplayed,
    unit_gap_extremal_of_not_hasSeparatingProperCut displayed displayedTarget
      displayedSource 1 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed honeStep hcornerDisplayedSwap⟩

private theorem isE22CornerTemplate_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasSeparatingProperCut source target)
    (hshape : IsE22Difference view source target) :
    IsE22CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed :
      ¬ displayed.HasSeparatingProperCut displayedSource displayedTarget := by
    intro hcut
    apply hcorner
    exact (hasSeparatingProperCut_permute_iff layer view source target
      hdimension hsource htarget).1 hcut
  have hcornerDisplayedSwap :
      ¬ displayed.HasSeparatingProperCut displayedTarget displayedSource := by
    intro hcut
    exact hcornerDisplayed
      (hasSeparatingProperCut_swap displayed displayedTarget displayedSource hcut)
  have hzeroStep : displayed.coordinate displayedTarget 0 =
      displayed.coordinate displayedSource 0 + 2 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE22Difference, coordinate] using hshape.1
  have honeStep : displayed.coordinate displayedSource 1 =
      displayed.coordinate displayedTarget 1 + 2 := by
    simpa [displayed, displayedSource, displayedTarget,
      IsE22Difference, coordinate] using hshape.2.1
  have hzero := double_gap_extremal_of_not_hasSeparatingProperCut displayed
    displayedSource displayedTarget 0 (by simp [displayed]) (by omega)
    hsourceDisplayed htargetDisplayed hzeroStep hcornerDisplayed
  have hone := double_gap_extremal_of_not_hasSeparatingProperCut displayed
    displayedTarget displayedSource 1 (by simp [displayed]) (by omega)
    htargetDisplayed hsourceDisplayed honeStep hcornerDisplayedSwap
  exact ⟨hshape, hzero.1, hzero.2, hone.1, hone.2⟩

private theorem isE211CornerTemplate_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hcorner : ¬ layer.HasSeparatingProperCut source target)
    (hshape : IsE211Difference view source target) :
    IsE211CornerTemplate layer view source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hcornerDisplayed :
      ¬ displayed.HasSeparatingProperCut displayedSource displayedTarget := by
    intro hcut
    apply hcorner
    exact (hasSeparatingProperCut_permute_iff layer view source target
      hdimension hsource htarget).1 hcut
  have hcornerDisplayedSwap :
      ¬ displayed.HasSeparatingProperCut displayedTarget displayedSource := by
    intro hcut
    exact hcornerDisplayed
      (hasSeparatingProperCut_swap displayed displayedTarget displayedSource hcut)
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
  have hzero := double_gap_extremal_of_not_hasSeparatingProperCut displayed
    displayedSource displayedTarget 0 (by simp [displayed]) (by omega)
    hsourceDisplayed htargetDisplayed hzeroStep hcornerDisplayed
  exact ⟨hshape, hzero.1, hzero.2,
    unit_gap_extremal_of_not_hasSeparatingProperCut displayed displayedTarget
      displayedSource 1 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed honeStep hcornerDisplayedSwap,
    unit_gap_extremal_of_not_hasSeparatingProperCut displayed displayedTarget
      displayedSource 2 (by simp [displayed]) (by omega) htargetDisplayed
      hsourceDisplayed htwoStep hcornerDisplayedSwap⟩

/-- Pair-specific corner classification.  It strengthens the old layer-level
corner branch: only the absence of a proper cut separating these endpoints is
needed to obtain all side bits required by the named witnesses. -/
theorem cornerExtremalTemplate_of_not_hasSeparatingProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right)
    (hcorner : ¬ layer.HasSeparatingProperCut left right) :
    CornerExtremalTemplate layer left right := by
  have hshape := cornerDifferenceShape_of_not_hasSeparatingProperCut layer
    left right hdimension hleft hright hne hcorner
  have hcornerSwap : ¬ layer.HasSeparatingProperCut right left := by
    intro hcut
    exact hcorner (hasSeparatingProperCut_swap layer right left hcut)
  rcases (cornerDifferenceShape_iff left right).1 hshape with
    ⟨view, h | h | h | h | h | h⟩
  · exact ⟨view, Or.inl
      (isE11CornerTemplate_of_not_hasSeparatingProperCut layer view left right
        hdimension hleft hright hcorner h)⟩
  · exact ⟨view, Or.inr (Or.inl
      (isE11CornerTemplate_of_not_hasSeparatingProperCut layer view right left
        hdimension hright hleft hcornerSwap h))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inl
      (isE22CornerTemplate_of_not_hasSeparatingProperCut layer view left right
        hdimension hleft hright hcorner h)))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inl
      (isE22CornerTemplate_of_not_hasSeparatingProperCut layer view right left
        hdimension hright hleft hcornerSwap h))))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (isE211CornerTemplate_of_not_hasSeparatingProperCut layer view left right
        hdimension hleft hright hcorner h)))))⟩
  · exact ⟨view, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (isE211CornerTemplate_of_not_hasSeparatingProperCut layer view right left
        hdimension hright hleft hcornerSwap h)))))⟩

/-- Dispatch an already-classified corner template through the three landed
corner witnesses. -/
theorem selectedCutWitness_of_cornerExtremalTemplate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (hbad : ¬ layer.BadStar left right)
    (hcorner : layer.CornerExtremalTemplate left right) :
    layer.SelectedCutWitness left right := by
  rcases hcorner with
    ⟨view, hE11 | hE11rev | hE22 | hE22rev | hE211 | hE211rev⟩
  · exact witness_E11 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE11
  · exact selectedCutWitness_swap layer right left
      (witness_E11 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE11rev)
  · exact witness_E22 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE22
  · exact selectedCutWitness_swap layer right left
      (witness_E22 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE22rev)
  · exact witness_E211 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE211
  · exact selectedCutWitness_swap layer right left
      (witness_E211 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE211rev)

/-- Exact conditional thin selector.  The only hypothesis not discharged by
this module is `ThinProperRailSelectionStatement`, whose domain consists
precisely of thin endpoint pairs admitting a separating proper cut. -/
theorem thinSelectedCutWitness_of_thinProperRailSelection
    (hrail : ThinProperRailSelectionStatement)
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (hbad : ¬ layer.BadStar left right)
    (hthin : layer.ThinSelectionCase left right) :
    layer.SelectedCutWitness left right := by
  by_cases hseparating : layer.HasSeparatingProperCut left right
  · exact selectedCutWitness_of_goodSeparatingProperCut layer left right
      hpositive hproper hdimension
      (hrail layer left right hpositive hproper hdimension hleft hright hne
        hbad hthin hseparating)
  · exact selectedCutWitness_of_cornerExtremalTemplate layer left right
      hpositive hproper hdimension hleft hright hne hbad
      (cornerExtremalTemplate_of_not_hasSeparatingProperCut layer left right
        hdimension hleft hright hne hseparating)

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
