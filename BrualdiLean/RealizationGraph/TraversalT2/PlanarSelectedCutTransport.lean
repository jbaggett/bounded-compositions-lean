/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarDisplayedDegeneracy
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport
import Mathlib.Tactic

/-! # Traversal T2: transport of selected planar cuts

This module transports the complete selected-cut package through a displayed
coordinate permutation.  In particular it transports the cut, its separating
orientation, its crossing edge, and both recursive `DegenerateAwarePair`
obligations.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The exact conclusion package of `PlanarSelectionStatement`, factored out
so that a displayed witness can be transported without changing its endpoint
orientation convention. -/
def SelectedCutWitness (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ lowerTerminal : Vertex,
    ∃ upperTerminal : Vertex,
      ∃ cut : LayerCut layer,
        ∃ lowerInterface : Vertex,
          ∃ upperInterface : Vertex,
            ((lowerTerminal = left ∧ upperTerminal = right) ∨
              (lowerTerminal = right ∧ upperTerminal = left)) ∧
            cut.Separates lowerTerminal upperTerminal ∧
            cut.CrossingEdge lowerInterface upperInterface ∧
            cut.lowerLayer.DegenerateAwarePair
              lowerTerminal lowerInterface ∧
            cut.upperLayer.DegenerateAwarePair
              (cut.translateUpper upperInterface)
              (cut.translateUpper upperTerminal)

/-- Capacity lookup commutes with a displayed coordinate permutation. -/
theorem capacity_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).capacity index =
      layer.capacity (view.toDisplayedIndex index) := by
  interval_cases index <;> cases view <;> rfl

/-- A coordinate permutation as a graph isomorphism on the actual vertices. -/
def permuteGraphIso (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    LayerGraphIso layer (layer.permute view) where
  map := view.permuteWord
  inv := view.restoreWord
  map_vertex := fun word hword =>
    isVertex_permuteWord layer view word hdimension hword
  inv_vertex := fun word hword =>
    isVertex_restoreWord layer view word hdimension hword
  left_inv := fun word hword =>
    view.restoreWord_permuteWord word
      ((layer.isVertex_length word hword).trans hdimension)
  right_inv := fun word hword =>
    view.permuteWord_restoreWord word
      ((layer.permute view).isVertex_length word hword)
  adjacent_iff := fun left right hleft hright =>
    adjacent_permuteWord_iff layer view left right hdimension
      ((layer.isVertex_length left hleft).trans hdimension)
      ((layer.isVertex_length right hright).trans hdimension)

private theorem positiveCapacities_of_effectiveDimension_eq_three
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3)
    (heffective : layer.effectiveDimension = 3) :
    layer.PositiveCapacities := by
  change layer.capacities.length = 3 at hdimension
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hc : 0 < c
  all_goals
    simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
      ha, hb, hc] at heffective
  intro index
  have hindex : index.1 < 3 := by simpa [BoundedCompositionLayer.dimension,
    hcapacities] using index.2
  interval_cases index.1 <;>
    simp [capacity, hcapacities, ha, hb, hc]

/-- The recursive endpoint predicate is invariant under displayed coordinate
permutation.  The impossible fourth disjunct is eliminated from the
three-dimensional source rather than transported. -/
theorem degenerateAwarePair_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).DegenerateAwarePair
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.DegenerateAwarePair left right := by
  let iso := permuteGraphIso layer view hdimension
  have hleftMap := iso.map_vertex left hleft
  have hrightMap := iso.map_vertex right hright
  have heq : iso.map left = iso.map right ↔ left = right := by
    constructor
    · intro h
      have := congrArg iso.inv h
      simpa [iso.left_inv left hleft, iso.left_inv right hright] using this
    · exact fun h => congrArg iso.map h
  have hne : iso.map left ≠ iso.map right ↔ left ≠ right := not_congr heq
  constructor
  · rintro ⟨_, _, hsingleton | hpath | hproper | hlarge⟩
    · exact ⟨hleft, hright, Or.inl ⟨
        iso.isSingleton_iff.mp hsingleton.1,
        heq.mp hsingleton.2⟩⟩
    · exact ⟨hleft, hright, Or.inr (Or.inl ⟨
        iso.isNontrivialPathLayer_iff.mp hpath.1,
        (iso.arePathExtremes_iff left right hleft hright).mp hpath.2⟩)⟩
    · have htargetDimension : (layer.permute view).dimension = 3 := by simp
      have htargetPositive := positiveCapacities_of_effectiveDimension_eq_three
        (layer.permute view) htargetDimension hproper.2.2.1
      have htargetSelf := effectiveLayer_eq_self_of_dimensions_eq
        (layer.permute view) (hproper.2.2.1.trans htargetDimension.symm)
      have hsourcePositive : layer.PositiveCapacities := by
        have hinverse := permute_positiveCapacities (layer.permute view)
          view.inverse (by simp) htargetPositive
        simpa [permute_inverse layer view hdimension] using hinverse
      have hsourceEffective :=
        effectiveDimension_eq_three_of_positive_dimension_three layer
          hsourcePositive hdimension
      have hsourceSelf := effectiveLayer_eq_self_of_dimensions_eq layer
        (hsourceEffective.trans hdimension.symm)
      have htargetProper : (layer.permute view).ProperRank := by
        simpa [htargetSelf] using hproper.2.1
      have hsourceProper : layer.ProperRank := by
        have hinverse := permute_properRank (layer.permute view) view.inverse
          (by simp) htargetProper
        simpa [permute_inverse layer view hdimension] using hinverse
      have hleftTargetEffective := effectiveWord_eq_self_of_dimensions_eq
        (layer.permute view) (iso.map left)
        (hproper.2.2.1.trans htargetDimension.symm) hleftMap
      have hrightTargetEffective := effectiveWord_eq_self_of_dimensions_eq
        (layer.permute view) (iso.map right)
        (hproper.2.2.1.trans htargetDimension.symm) hrightMap
      change (layer.permute view).effectiveWord (view.permuteWord left) =
        view.permuteWord left at hleftTargetEffective
      change (layer.permute view).effectiveWord (view.permuteWord right) =
        view.permuteWord right at hrightTargetEffective
      have hleftSourceEffective := effectiveWord_eq_self_of_dimensions_eq
        layer left (hsourceEffective.trans hdimension.symm) hleft
      have hrightSourceEffective := effectiveWord_eq_self_of_dimensions_eq
        layer right (hsourceEffective.trans hdimension.symm) hright
      have hbad : ¬ layer.BadStar left right := by
        intro hbad
        apply hproper.2.2.2.2
        rw [htargetSelf, hleftTargetEffective, hrightTargetEffective]
        exact (badStar_permuteWord_iff layer view left right hdimension
          hleft hright).2 hbad
      exact ⟨hleft, hright, Or.inr (Or.inr (Or.inl ⟨
        by simpa [hsourceSelf] using hsourcePositive,
        by simpa [hsourceSelf] using hsourceProper,
        hsourceEffective, hne.mp hproper.2.2.2.1,
        by simpa [hsourceSelf, hleftSourceEffective,
          hrightSourceEffective] using hbad⟩))⟩
    · have hbound : (layer.permute view).effectiveDimension ≤
          (layer.permute view).dimension := by
        exact List.length_filter_le _ _
      simp at hbound
      omega
  · rintro ⟨_, _, hsingleton | hpath | hproper | hlarge⟩
    · exact ⟨hleftMap, hrightMap, Or.inl ⟨
        iso.isSingleton_iff.mpr hsingleton.1,
        heq.mpr hsingleton.2⟩⟩
    · exact ⟨hleftMap, hrightMap, Or.inr (Or.inl ⟨
        iso.isNontrivialPathLayer_iff.mpr hpath.1,
        (iso.arePathExtremes_iff left right hleft hright).mpr hpath.2⟩)⟩
    · have hsourcePositive := positiveCapacities_of_effectiveDimension_eq_three
        layer hdimension hproper.2.2.1
      have hsourceSelf := effectiveLayer_eq_self_of_dimensions_eq layer
        (hproper.2.2.1.trans hdimension.symm)
      have hsourceProper : layer.ProperRank := by
        simpa [hsourceSelf] using hproper.2.1
      have htargetPositive := permute_positiveCapacities layer view hdimension
        hsourcePositive
      have htargetProper := permute_properRank layer view hdimension hsourceProper
      have htargetEffective :=
        effectiveDimension_eq_three_of_positive_dimension_three
          (layer.permute view) htargetPositive (by simp)
      have htargetSelf := effectiveLayer_eq_self_of_dimensions_eq
        (layer.permute view) (by simpa using htargetEffective)
      have hleftSourceEffective := effectiveWord_eq_self_of_dimensions_eq
        layer left (hproper.2.2.1.trans hdimension.symm) hleft
      have hrightSourceEffective := effectiveWord_eq_self_of_dimensions_eq
        layer right (hproper.2.2.1.trans hdimension.symm) hright
      have hleftTargetEffective := effectiveWord_eq_self_of_dimensions_eq
        (layer.permute view) (iso.map left) (by simpa using htargetEffective)
        hleftMap
      have hrightTargetEffective := effectiveWord_eq_self_of_dimensions_eq
        (layer.permute view) (iso.map right) (by simpa using htargetEffective)
        hrightMap
      change (layer.permute view).effectiveWord (view.permuteWord left) =
        view.permuteWord left at hleftTargetEffective
      change (layer.permute view).effectiveWord (view.permuteWord right) =
        view.permuteWord right at hrightTargetEffective
      have hbad : ¬ (layer.permute view).BadStar (iso.map left) (iso.map right) := by
        intro hbad
        apply hproper.2.2.2.2
        rw [hsourceSelf, hleftSourceEffective, hrightSourceEffective]
        exact (badStar_permuteWord_iff layer view left right hdimension
          hleft hright).1 hbad
      change ¬ (layer.permute view).BadStar
        (view.permuteWord left) (view.permuteWord right) at hbad
      exact ⟨hleftMap, hrightMap, Or.inr (Or.inr (Or.inl ⟨
        by simpa [htargetSelf] using htargetPositive,
        by simpa [htargetSelf] using htargetProper,
        htargetEffective, hne.mpr hproper.2.2.2.1,
        by simpa [htargetSelf, hleftTargetEffective,
          hrightTargetEffective] using hbad⟩))⟩
    · have hbound : layer.effectiveDimension ≤ layer.dimension := by
        exact List.length_filter_le _ _
      rw [hdimension] at hbound
      omega

end BoundedCompositionLayer

namespace LayerCut

/-- Permute the selected coordinate of a concrete cut. -/
def permute {layer : BoundedCompositionLayer} (current : LayerCut layer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    LayerCut (layer.permute view) where
  coordinate := view.fromDisplayedIndex current.coordinate
  coordinate_lt_dimension := by
    rw [BoundedCompositionLayer.permute_dimension]
    exact view.fromDisplayedIndex_lt_three current.coordinate
      (by rw [← hdimension]; exact current.coordinate_lt_dimension)
  cut := current.cut
  cut_lt_capacity := by
    have hcoordinate : current.coordinate < 3 := by
      rw [← hdimension]
      exact current.coordinate_lt_dimension
    have hnewCoordinate :=
      view.fromDisplayedIndex_lt_three current.coordinate hcoordinate
    rw [BoundedCompositionLayer.capacity_permute_index]
    · change current.cut < layer.capacity
        (view.toDisplayedIndex (view.fromDisplayedIndex current.coordinate))
      simpa only [view.toDisplayedIndex_fromDisplayedIndex current.coordinate
        hcoordinate] using current.cut_lt_capacity
    · exact hnewCoordinate

theorem permute_lowerLayer {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    current.lowerLayer.permute view = (current.permute view hdimension).lowerLayer := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 3 at hdimension
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
  rcases current with ⟨coordinate, hcoordinate, cut, hcut⟩
  simp only [BoundedCompositionLayer.dimension, List.length_cons,
    List.length_nil, Nat.reduceAdd] at hcoordinate
  interval_cases coordinate <;> cases view <;> rfl

theorem permute_upperLayer {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    current.upperLayer.permute view = (current.permute view hdimension).upperLayer := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 3 at hdimension
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
  rcases current with ⟨coordinate, hcoordinate, cut, hcut⟩
  simp only [BoundedCompositionLayer.dimension, List.length_cons,
    List.length_nil, Nat.reduceAdd] at hcoordinate
  interval_cases coordinate <;> cases view <;> rfl

theorem permuteWord_translateUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) (word : BoundedCompositionLayer.Vertex)
    (hlength : word.length = 3) :
    view.permuteWord (current.translateUpper word) =
      (current.permute view hdimension).translateUpper (view.permuteWord word) := by
  have hcoordinate : current.coordinate < 3 := by
    rw [← hdimension]
    exact current.coordinate_lt_dimension
  rcases current with ⟨coordinate, hcoordinateDimension, cut, hcut⟩
  rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
  interval_cases coordinate <;> cases view <;> rfl

theorem separates_permuteWord {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (view : OrderedPlanarView)
    (lower upper : BoundedCompositionLayer.Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : current.Separates lower upper) :
    (current.permute view hdimension).Separates
      (view.permuteWord lower) (view.permuteWord upper) := by
  rcases hseparates with ⟨⟨hlower, hlowerSide⟩, hupper, hupperSide⟩
  have hcoordinate : current.coordinate < 3 := by
    rw [← hdimension]
    exact current.coordinate_lt_dimension
  have hnewCoordinate := view.fromDisplayedIndex_lt_three current.coordinate hcoordinate
  have hcoordinateBack :=
    view.toDisplayedIndex_fromDisplayedIndex current.coordinate hcoordinate
  refine ⟨⟨BoundedCompositionLayer.isVertex_permuteWord layer view lower
      hdimension hlower, ?_⟩,
    ⟨BoundedCompositionLayer.isVertex_permuteWord layer view upper
      hdimension hupper, ?_⟩⟩
  · change (layer.permute view).coordinate (view.permuteWord lower)
      (view.fromDisplayedIndex current.coordinate) ≤ current.cut
    rw [BoundedCompositionLayer.coordinate_permuteWord layer view lower _
      hnewCoordinate, hcoordinateBack]
    exact hlowerSide
  · change current.cut < (layer.permute view).coordinate
      (view.permuteWord upper) (view.fromDisplayedIndex current.coordinate)
    rw [BoundedCompositionLayer.coordinate_permuteWord layer view upper _
      hnewCoordinate, hcoordinateBack]
    exact hupperSide

theorem crossingEdge_permuteWord {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (view : OrderedPlanarView)
    (lower upper : BoundedCompositionLayer.Vertex)
    (hdimension : layer.dimension = 3)
    (hedge : current.CrossingEdge lower upper) :
    (current.permute view hdimension).CrossingEdge
      (view.permuteWord lower) (view.permuteWord upper) := by
  rcases hedge with ⟨hadjacent, hlower, hupper⟩
  have hcoordinate : current.coordinate < 3 := by
    rw [← hdimension]
    exact current.coordinate_lt_dimension
  have hnewCoordinate := view.fromDisplayedIndex_lt_three current.coordinate hcoordinate
  have hcoordinateBack :=
    view.toDisplayedIndex_fromDisplayedIndex current.coordinate hcoordinate
  refine ⟨(BoundedCompositionLayer.adjacent_permuteWord_iff layer view lower
      upper hdimension
      ((layer.isVertex_length lower hadjacent.1).trans hdimension)
      ((layer.isVertex_length upper hadjacent.2.1).trans hdimension)).2 hadjacent,
    ?_, ?_⟩
  · change (layer.permute view).coordinate (view.permuteWord lower)
      (view.fromDisplayedIndex current.coordinate) = current.cut
    rw [BoundedCompositionLayer.coordinate_permuteWord layer view lower _
      hnewCoordinate, hcoordinateBack]
    exact hlower
  · change (layer.permute view).coordinate (view.permuteWord upper)
      (view.fromDisplayedIndex current.coordinate) = current.cut + 1
    rw [BoundedCompositionLayer.coordinate_permuteWord layer view upper _
      hnewCoordinate, hcoordinateBack]
    exact hupper

end LayerCut

namespace BoundedCompositionLayer

/-- Transport the complete selected-cut witness to a permuted display. -/
theorem selectedCutWitness_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hwitness : layer.SelectedCutWitness left right) :
    (layer.permute view).SelectedCutWitness
      (view.permuteWord left) (view.permuteWord right) := by
  rcases hwitness with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, hedge, hlowerDA, hupperDA⟩
  have hlowerTerminal : layer.IsVertex lowerTerminal := hseparates.1.1
  have hupperTerminal : layer.IsVertex upperTerminal := hseparates.2.1
  have hlowerInterface : layer.IsVertex lowerInterface := hedge.1.1
  have hupperInterface : layer.IsVertex upperInterface := hedge.1.2.1
  let displayedCut := cut.permute view hdimension
  refine ⟨view.permuteWord lowerTerminal, view.permuteWord upperTerminal,
    displayedCut, view.permuteWord lowerInterface,
    view.permuteWord upperInterface, ?_, ?_, ?_, ?_, ?_⟩
  · exact horientation.imp
      (fun h => ⟨congrArg view.permuteWord h.1,
        congrArg view.permuteWord h.2⟩)
      (fun h => ⟨congrArg view.permuteWord h.1,
        congrArg view.permuteWord h.2⟩)
  · exact cut.separates_permuteWord view lowerTerminal upperTerminal
      hdimension hseparates
  · exact cut.crossingEdge_permuteWord view lowerInterface upperInterface
      hdimension hedge
  · rw [← cut.permute_lowerLayer view hdimension]
    exact (degenerateAwarePair_permuteWord_iff cut.lowerLayer view
      lowerTerminal lowerInterface (cut.lowerLayer_dimension.trans hdimension)
      hlowerDA.1 hlowerDA.2.1).2 hlowerDA
  · rw [← cut.permute_upperLayer view hdimension]
    have hupperInterfaceTranslated := hupperDA.1
    have hupperTerminalTranslated := hupperDA.2.1
    rw [← cut.permuteWord_translateUpper view hdimension upperInterface
        ((layer.isVertex_length upperInterface hupperInterface).trans hdimension),
      ← cut.permuteWord_translateUpper view hdimension upperTerminal
        ((layer.isVertex_length upperTerminal hupperTerminal).trans hdimension)]
    exact (degenerateAwarePair_permuteWord_iff cut.upperLayer view
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      (cut.upperLayer_dimension.trans hdimension)
      hupperInterfaceTranslated hupperTerminalTranslated).2 hupperDA

/-- A selected cut in a canonical displayed view yields the exact witness in
the original display, including whichever endpoint orientation was selected. -/
theorem selectedCutWitness_of_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hwitness : (layer.permute view).SelectedCutWitness
      (view.permuteWord left) (view.permuteWord right)) :
    layer.SelectedCutWitness left right := by
  have hinverse := selectedCutWitness_permute (layer.permute view) view.inverse
    (view.permuteWord left) (view.permuteWord right) (by simp) hwitness
  simpa [permute_inverse layer view hdimension,
    view.permuteWord_inverse_permuteWord left
      ((layer.isVertex_length left hleft).trans hdimension),
    view.permuteWord_inverse_permuteWord right
      ((layer.isVertex_length right hright).trans hdimension)] using hinverse

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
