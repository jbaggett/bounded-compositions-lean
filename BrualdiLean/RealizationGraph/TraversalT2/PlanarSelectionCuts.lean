/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarDisplayedDegeneracy
import Mathlib.Tactic

/-! # Traversal T2: first and second separating cuts -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

theorem exists_separating_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ coordinate : Nat,
      coordinate < 3 ∧
      layer.coordinate left coordinate ≠ layer.coordinate right coordinate := by
  have hleftLength := (layer.isVertex_length left hleft).trans hdimension
  have hrightLength := (layer.isVertex_length right hright).trans hdimension
  rcases List.length_eq_three.mp hleftLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp hrightLength with ⟨u, v, w, rfl⟩
  by_cases hzero : x ≠ u
  · exact ⟨0, by omega, by simpa [coordinate] using hzero⟩
  · have hx : x = u := not_ne_iff.mp hzero
    by_cases hone : y ≠ v
    · exact ⟨1, by omega, by simpa [coordinate] using hone⟩
    · have hy : y = v := not_ne_iff.mp hone
      have hz : z ≠ w := by
        intro hz
        apply hne
        simp [hx, hy, hz]
      exact ⟨2, by omega, by simpa [coordinate] using hz⟩

theorem exists_oriented_separating_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ lowerTerminal upperTerminal : Vertex,
      ∃ coordinate : Nat,
        ((lowerTerminal = left ∧ upperTerminal = right) ∨
          (lowerTerminal = right ∧ upperTerminal = left)) ∧
        coordinate < 3 ∧
        layer.coordinate lowerTerminal coordinate <
          layer.coordinate upperTerminal coordinate := by
  rcases exists_separating_coordinate layer left right hdimension hleft hright hne with
    ⟨coordinate, hcoordinate, hseparates⟩
  rcases lt_or_gt_of_ne hseparates with hforward | hbackward
  · exact ⟨left, right, coordinate, Or.inl ⟨rfl, rfl⟩,
      hcoordinate, hforward⟩
  · exact ⟨right, left, coordinate, Or.inr ⟨rfl, rfl⟩,
      hcoordinate, hbackward⟩

theorem exists_first_terminal_cut
    (layer : BoundedCompositionLayer) (lowerTerminal upperTerminal : Vertex)
    (coordinate : Nat) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hlower : layer.IsVertex lowerTerminal)
    (hupper : layer.IsVertex upperTerminal)
    (hseparates : layer.coordinate lowerTerminal coordinate <
      layer.coordinate upperTerminal coordinate) :
    ∃ cut : LayerCut layer,
      cut.coordinate = coordinate ∧
      cut.cut = layer.coordinate lowerTerminal coordinate ∧
      cut.Separates lowerTerminal upperTerminal := by
  have hupperBound := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer upperTerminal coordinate hdimension hcoordinate hupper
  have hcutLt :
      layer.coordinate lowerTerminal coordinate < layer.capacity coordinate :=
    lt_of_lt_of_le hseparates hupperBound
  let cut : LayerCut layer := {
    coordinate := coordinate
    coordinate_lt_dimension := by omega
    cut := layer.coordinate lowerTerminal coordinate
    cut_lt_capacity := hcutLt
  }
  refine ⟨cut, rfl, rfl, ?_⟩
  exact ⟨⟨hlower, le_rfl⟩, ⟨hupper, hseparates⟩⟩

theorem exists_oriented_first_terminal_cut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ lowerTerminal upperTerminal : Vertex,
      ∃ cut : LayerCut layer,
        ((lowerTerminal = left ∧ upperTerminal = right) ∨
          (lowerTerminal = right ∧ upperTerminal = left)) ∧
        cut.cut = layer.coordinate lowerTerminal cut.coordinate ∧
        cut.Separates lowerTerminal upperTerminal := by
  rcases exists_oriented_separating_coordinate
    layer left right hdimension hleft hright hne with
    ⟨lowerTerminal, upperTerminal, coordinate, horientation,
      hcoordinate, hseparates⟩
  have hlower : layer.IsVertex lowerTerminal := by
    rcases horientation with horientation | horientation
    · simpa [horientation.1] using hleft
    · simpa [horientation.1] using hright
  have hupper : layer.IsVertex upperTerminal := by
    rcases horientation with horientation | horientation
    · simpa [horientation.2] using hright
    · simpa [horientation.2] using hleft
  rcases exists_first_terminal_cut layer lowerTerminal upperTerminal coordinate
    hdimension hcoordinate hlower hupper hseparates with
    ⟨cut, hcutCoordinate, hcutValue, hcutSeparates⟩
  refine ⟨lowerTerminal, upperTerminal, cut, horientation, ?_, hcutSeparates⟩
  simpa [hcutCoordinate] using hcutValue

theorem exists_second_terminal_cut_of_gap
    (layer : BoundedCompositionLayer) (lowerTerminal upperTerminal : Vertex)
    (coordinate : Nat) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hlower : layer.IsVertex lowerTerminal)
    (hupper : layer.IsVertex upperTerminal)
    (hgap : layer.coordinate lowerTerminal coordinate + 1 <
      layer.coordinate upperTerminal coordinate) :
    ∃ cut : LayerCut layer,
      cut.coordinate = coordinate ∧
      cut.cut = layer.coordinate lowerTerminal coordinate + 1 ∧
      cut.Separates lowerTerminal upperTerminal := by
  have hupperBound := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer upperTerminal coordinate hdimension hcoordinate hupper
  have hcutLt : layer.coordinate lowerTerminal coordinate + 1 <
      layer.capacity coordinate := lt_of_lt_of_le hgap hupperBound
  let cut : LayerCut layer := {
    coordinate := coordinate
    coordinate_lt_dimension := by omega
    cut := layer.coordinate lowerTerminal coordinate + 1
    cut_lt_capacity := hcutLt
  }
  refine ⟨cut, rfl, rfl, ?_⟩
  change (layer.IsVertex lowerTerminal ∧
      layer.coordinate lowerTerminal coordinate ≤
        layer.coordinate lowerTerminal coordinate + 1) ∧
    (layer.IsVertex upperTerminal ∧
      layer.coordinate lowerTerminal coordinate + 1 <
        layer.coordinate upperTerminal coordinate)
  exact ⟨⟨hlower, by omega⟩, ⟨hupper, hgap⟩⟩

theorem separated_half_degeneracy_classification
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    (cut.lowerLayer.IsSingleton ∨
        cut.lowerLayer.IsNontrivialPathLayer ∨
        (cut.lowerLayer.effectiveLayer.PositiveCapacities ∧
          cut.lowerLayer.effectiveLayer.ProperRank ∧
          cut.lowerLayer.effectiveDimension = 3)) ∧
      (cut.upperLayer.IsSingleton ∨
        cut.upperLayer.IsNontrivialPathLayer ∨
        (cut.upperLayer.effectiveLayer.PositiveCapacities ∧
          cut.upperLayer.effectiveLayer.ProperRank ∧
          cut.upperLayer.effectiveDimension = 3)) := by
  have hlowerVertex : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1
  have hupperVertex :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
  constructor
  · exact displayed_planar_degeneracy_classification cut.lowerLayer
      lowerTerminal hlowerVertex (cut.lowerLayer_dimension.trans hdimension)
  · exact displayed_planar_degeneracy_classification cut.upperLayer
      (cut.translateUpper upperTerminal) hupperVertex
      (cut.upperLayer_dimension.trans hdimension)

theorem degenerateAwarePair_of_singleton
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsingleton : layer.IsSingleton) (hequal : left = right) :
    layer.DegenerateAwarePair left right := by
  exact ⟨hleft, hright, Or.inl ⟨hsingleton, hequal⟩⟩

theorem eq_of_isSingleton_of_isVertex
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsingleton : layer.IsSingleton)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    left = right := by
  rcases hsingleton with ⟨unique, hunique⟩
  change left ∈ layer.vertices at hleft
  change right ∈ layer.vertices at hright
  rw [hunique] at hleft hright
  simp only [List.mem_singleton] at hleft hright
  exact hleft.trans hright.symm

theorem degenerateAwarePair_of_singleton_vertices
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsingleton : layer.IsSingleton) :
    layer.DegenerateAwarePair left right := by
  exact degenerateAwarePair_of_singleton layer left right hleft hright
    hsingleton (eq_of_isSingleton_of_isVertex layer left right
      hsingleton hleft hright)

theorem degenerateAwarePair_of_path_extremes
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hpath : layer.IsNontrivialPathLayer)
    (hextremes : layer.ArePathExtremes left right) :
    layer.DegenerateAwarePair left right := by
  exact ⟨hleft, hright, Or.inr (Or.inl ⟨hpath, hextremes⟩)⟩

theorem degenerateAwarePair_of_effective_tent
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hpositive : layer.effectiveLayer.PositiveCapacities)
    (hproper : layer.effectiveLayer.ProperRank)
    (hdimension : layer.effectiveDimension = 3)
    (hne : left ≠ right)
    (hbad : ¬layer.effectiveLayer.BadStar
      (layer.effectiveWord left) (layer.effectiveWord right)) :
    layer.DegenerateAwarePair left right := by
  exact ⟨hleft, hright,
    Or.inr (Or.inr (Or.inl ⟨hpositive, hproper, hdimension, hne, hbad⟩))⟩

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
