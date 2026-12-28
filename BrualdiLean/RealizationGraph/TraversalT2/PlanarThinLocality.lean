/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import Mathlib.Tactic

/-! # Traversal T2: symbolic locality at proper interfaces

This module records the integer-interval facts which make rejection at a
proper cut local.  The proofs are uniform in the capacities and rank; no
finite carrier or large reduction is involved.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

set_option maxHeartbeats 1000000 in
/-- A Corridor from a terminal to a vertex on an extreme row in a chosen
coordinate can only come from the immediately adjacent row. -/
theorem proper_half_reject_locality
    (layer : BoundedCompositionLayer) (terminal interface : Vertex)
    (splitCoordinate : Nat)
    (_hpositive : layer.PositiveCapacities)
    (_hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsplitCoordinate : splitCoordinate < 3)
    (hinterfaceExtreme :
      layer.coordinate interface splitCoordinate =
          layer.coordinateMinimum splitCoordinate ∨
        layer.coordinate interface splitCoordinate =
          layer.coordinateMaximum splitCoordinate)
    (hcorridor : layer.Corridor terminal interface) :
    (layer.coordinate terminal splitCoordinate -
        layer.coordinate interface splitCoordinate) +
      (layer.coordinate interface splitCoordinate -
        layer.coordinate terminal splitCoordinate) = 1 := by
  rcases hcorridor with
    ⟨_, hterminal, hinterface, hne, view, _, hshared,
      hrowLower, hrowUpper, hrowLength, _⟩
  have hterminalPlanarBounds :=
    isVertex_planar_bounds layer view terminal hdimension hterminal
  have hinterfacePlanarBounds :=
    isVertex_planar_bounds layer view interface hdimension hinterface
  have hterminalPositionLt :=
    rowPosition_column_lt_rowLength layer view terminal hdimension hterminal
  have hinterfacePositionLt :=
    rowPosition_column_lt_rowLength layer view interface hdimension hinterface
  rw [hrowLength] at hterminalPositionLt
  have hinterfaceRowLength :
      layer.rowLength view
          (layer.coordinate interface view.rowCoordinate) = 2 := by
    rw [← hshared]
    exact hrowLength
  rw [hinterfaceRowLength] at hinterfacePositionLt
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer terminal a b c
      hcapacities).1 hterminal with
    ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
  rcases (isVertex_iff_of_three_capacities layer interface a b c
      hcapacities).1 hinterface with
    ⟨u, hu, v, hv, w, hw, rfl, hinterfaceSum⟩
  interval_cases splitCoordinate <;> cases view
  all_goals
    simp [coordinate, coordinateMinimum, coordinateMaximum, totalCapacity,
      capacity, rowLower, rowUpper, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hne hshared hrowLower hrowUpper hinterfaceExtreme
    simp [coordinate, columnLower, columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hterminalPlanarBounds hinterfacePlanarBounds
    simp [rowPosition, coordinate, columnLower, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hterminalPositionLt hinterfacePositionLt
    simp [coordinate]
    by_contra hdistance
    apply hne <;> omega

set_option maxHeartbeats 1000000 in
/-- If a parent cut lies strictly between `t0` and `t1 - 1`, then both
extreme interface rows contain at least two vertices.  The parent-cut
inequalities are essential: the corresponding claim is false for an
arbitrary positive proper three-dimensional layer. -/
theorem proper_interface_len_ge_two
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities)
    (_hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hview : view.rowCoordinate = current.coordinate)
    (ht0 : layer.t0 current.coordinate < current.cut)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate) :
    2 ≤ current.lowerLayer.rowLength view current.cut ∧
      2 ≤ current.upperLayer.rowLength view 0 := by
  rcases current with ⟨coordinate, hcoordinateDimension, cut, hcutCapacity⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  simp [capacity, hcapacities] at ha hb hc
  have hcoordinate : coordinate < 3 := by
    simpa [hdimension] using hcoordinateDimension
  interval_cases coordinate <;> cases view <;>
    simp [OrderedPlanarView.rowCoordinate] at hview
  all_goals
    simp [t0, t1, totalCapacity, capacity, hcapacities] at ht0 ht1 hcutCapacity
    simp [LayerCut.lowerLayer, LayerCut.upperLayer, replaceAt, rowLength,
      rowLower, rowUpper, columnLower, columnUpper, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
    split_ifs <;> omega

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
