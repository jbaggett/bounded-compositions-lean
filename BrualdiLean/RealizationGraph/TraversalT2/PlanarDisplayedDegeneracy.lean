/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarDegeneracy
import Mathlib.Tactic

/-! # Traversal T2: displayed planar degeneracies -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

private theorem listConsecutive_map_of
    {α β : Type} {relation : α → α → Prop} {targetRelation : β → β → Prop}
    (map : α → β)
    (hmap : ∀ first second, relation first second →
      targetRelation (map first) (map second)) :
    ∀ items : List α,
      ListConsecutive relation items →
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

namespace BoundedCompositionLayer

theorem isVertex_iff_of_two_capacities_and_trailing_zero
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0]) :
    layer.IsVertex word ↔
      ∃ x ≤ a, ∃ y ≤ b, word = [x, y, 0] ∧ x + y = layer.rank := by
  rw [isVertex_iff_forall₂]
  constructor
  · rintro ⟨hbounded, hsum⟩
    rw [hcapacities] at hbounded
    cases word with
    | nil => simp at hbounded
    | cons x tail =>
        cases tail with
        | nil => simp at hbounded
        | cons y tail =>
            cases tail with
            | nil => simp at hbounded
            | cons z tail =>
                have hdata : x ≤ a ∧ y ≤ b ∧ z = 0 ∧ tail = [] := by
                  simpa using hbounded
                rcases hdata with ⟨hx, hy, rfl, rfl⟩
                exact ⟨x, hx, y, hy, rfl, by simpa using hsum⟩
  · rintro ⟨x, hx, y, hy, rfl, hsum⟩
    exact ⟨by simp [hcapacities, hx, hy], by simpa using hsum⟩

theorem unitTransfer_first_coordinate_step_of_two_capacities_and_trailing_zero
    (layer : BoundedCompositionLayer) (x y u v a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hsumFirst : x + y = layer.rank) (hsumSecond : u + v = layer.rank)
    (hstep : x + 1 = u) :
    layer.UnitTransfer [x, y, 0] [u, v, 0] := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨0, by simp [dimension, hcapacities], 1,
    by simp [dimension, hcapacities], ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
  · simpa [coordinate] using hstep.symm
  · simp [coordinate]
    omega
  · intro current hcurrent
    simp only [List.mem_range] at hcurrent
    have hdimension : layer.dimension = 3 := by simp [dimension, hcapacities]
    rw [hdimension] at hcurrent
    interval_cases current <;>
      simp [coordinate]

theorem unitTransfer_first_coordinate_step_necessary_of_two_capacities_and_trailing_zero
    (layer : BoundedCompositionLayer) (x y u v a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (htransfer : layer.UnitTransfer [x, y, 0] [u, v, 0]) :
    x + 1 = u ∨ u + 1 = x := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, _⟩ := htransfer
  have hdimension : layer.dimension = 3 := by simp [dimension, hcapacities]
  simp only [List.mem_range] at hgain hloss
  rw [hdimension] at hgain hloss
  interval_cases gain <;> interval_cases loss <;>
    simp [coordinate] at hne hgainEq hlossEq ⊢ <;>
    omega

theorem adjacent_iff_first_coordinate_step_of_two_capacities_and_trailing_zero
    (layer : BoundedCompositionLayer) (first second : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second) :
    layer.Adjacent first second ↔
      layer.coordinate first 0 + 1 = layer.coordinate second 0 ∨
        layer.coordinate second 0 + 1 = layer.coordinate first 0 := by
  rw [isVertex_iff_of_two_capacities_and_trailing_zero
    layer first a b hcapacities] at hfirst
  rw [isVertex_iff_of_two_capacities_and_trailing_zero
    layer second a b hcapacities] at hsecond
  rcases hfirst with ⟨x, hx, y, hy, rfl, hsumFirst⟩
  rcases hsecond with ⟨u, hu, v, hv, rfl, hsumSecond⟩
  constructor
  · intro hadjacent
    rcases hadjacent.2.2 with htransfer | htransfer
    · exact
        unitTransfer_first_coordinate_step_necessary_of_two_capacities_and_trailing_zero
          layer x y u v a b hcapacities htransfer
    · exact
        (unitTransfer_first_coordinate_step_necessary_of_two_capacities_and_trailing_zero
          layer u v x y a b hcapacities htransfer).symm
  · intro hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [isVertex_iff_of_two_capacities_and_trailing_zero
        layer [x, y, 0] a b hcapacities]
      exact ⟨x, hx, y, hy, rfl, hsumFirst⟩
    · rw [isVertex_iff_of_two_capacities_and_trailing_zero
        layer [u, v, 0] a b hcapacities]
      exact ⟨u, hu, v, hv, rfl, hsumSecond⟩
    · rcases hstep with hforward | hbackward
      · left
        exact
          unitTransfer_first_coordinate_step_of_two_capacities_and_trailing_zero
            layer x y u v a b hcapacities hsumFirst hsumSecond hforward
      · right
        exact
          unitTransfer_first_coordinate_step_of_two_capacities_and_trailing_zero
            layer u v x y a b hcapacities hsumSecond hsumFirst hbackward

private def twoCoordinateCoreLayer (a b rank : Nat) :
    BoundedCompositionLayer where
  capacities := [a, b]
  rank := rank

/-- The canonical two-coordinate order with the displayed trailing zero
restored. -/
def twoCoordinateTrailingZeroOrder (a b rank : Nat) : List Vertex :=
  (twoCoordinateOrder a b rank).map fun word => word ++ [0]

theorem isVertex_append_trailing_zero_iff
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0]) :
    layer.IsVertex (word ++ [0]) ↔
      (twoCoordinateCoreLayer a b layer.rank).IsVertex word := by
  constructor
  · intro hword
    have hdisplayed :=
      (isVertex_iff_of_two_capacities_and_trailing_zero
        layer (word ++ [0]) a b hcapacities).1 hword
    rcases hdisplayed with ⟨x, hx, y, hy, hequal, hsum⟩
    have hwordEqual : word = [x, y] := by
      apply List.append_cancel_right (bs := [0])
      simpa using hequal
    subst word
    exact (isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
      ⟨x, hx, y, hy, rfl, hsum⟩
  · intro hword
    rw [isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) word a b rfl] at hword
    rcases hword with ⟨x, hx, y, hy, rfl, hsum⟩
    exact (isVertex_iff_of_two_capacities_and_trailing_zero
      layer ([x, y] ++ [0]) a b hcapacities).2
      ⟨x, hx, y, hy, by simp, hsum⟩

theorem adjacent_append_trailing_zero_iff
    (layer : BoundedCompositionLayer) (first second : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hfirst : (twoCoordinateCoreLayer a b layer.rank).IsVertex first)
    (hsecond : (twoCoordinateCoreLayer a b layer.rank).IsVertex second) :
    layer.Adjacent (first ++ [0]) (second ++ [0]) ↔
      (twoCoordinateCoreLayer a b layer.rank).Adjacent first second := by
  rw [isVertex_iff_of_two_capacities
    (twoCoordinateCoreLayer a b layer.rank) first a b rfl] at hfirst
  rw [isVertex_iff_of_two_capacities
    (twoCoordinateCoreLayer a b layer.rank) second a b rfl] at hsecond
  rcases hfirst with ⟨x, hx, y, hy, rfl, hsumFirst⟩
  rcases hsecond with ⟨u, hu, v, hv, rfl, hsumSecond⟩
  have hfirstDisplayed : layer.IsVertex [x, y, 0] :=
    (isVertex_iff_of_two_capacities_and_trailing_zero
      layer [x, y, 0] a b hcapacities).2
      ⟨x, hx, y, hy, rfl, hsumFirst⟩
  have hsecondDisplayed : layer.IsVertex [u, v, 0] :=
    (isVertex_iff_of_two_capacities_and_trailing_zero
      layer [u, v, 0] a b hcapacities).2
      ⟨u, hu, v, hv, rfl, hsumSecond⟩
  change layer.Adjacent [x, y, 0] [u, v, 0] ↔
    (twoCoordinateCoreLayer a b layer.rank).Adjacent [x, y] [u, v]
  rw [adjacent_iff_first_coordinate_step_of_two_capacities_and_trailing_zero
    layer [x, y, 0] [u, v, 0] a b hcapacities
      hfirstDisplayed hsecondDisplayed]
  rw [adjacent_iff_first_coordinate_step_of_two_capacities
    (twoCoordinateCoreLayer a b layer.rank) [x, y] [u, v] a b rfl
      ((isVertex_iff_of_two_capacities
        (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
        ⟨x, hx, y, hy, rfl, hsumFirst⟩)
      ((isVertex_iff_of_two_capacities
        (twoCoordinateCoreLayer a b layer.rank) [u, v] a b rfl).2
        ⟨u, hu, v, hv, rfl, hsumSecond⟩)]
  simp [coordinate]

theorem neighbors_length_append_trailing_zero
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hword : (twoCoordinateCoreLayer a b layer.rank).IsVertex word) :
    (layer.neighbors (word ++ [0])).length =
      ((twoCoordinateCoreLayer a b layer.rank).neighbors word).length := by
  let core := twoCoordinateCoreLayer a b layer.rank
  have hcard :
      (core.neighbors word).toFinset.card =
        (layer.neighbors (word ++ [0])).toFinset.card := by
    apply Finset.card_bij (fun candidate _ => candidate ++ [0])
    · intro candidate hcandidate
      rw [List.mem_toFinset, mem_neighbors_iff] at hcandidate ⊢
      exact (adjacent_append_trailing_zero_iff layer word candidate a b
        hcapacities hword hcandidate.2.1).2 hcandidate
    · intro first hfirst second hsecond hequal
      exact List.append_cancel_right hequal
    · intro displayed hdisplayed
      rw [List.mem_toFinset, mem_neighbors_iff] at hdisplayed
      have hdisplayedVertex := hdisplayed.2.1
      have hcoordinates :=
        (isVertex_iff_of_two_capacities_and_trailing_zero
          layer displayed a b hcapacities).1 hdisplayedVertex
      rcases hcoordinates with ⟨x, hx, y, hy, rfl, hsum⟩
      have hcoreVertex : core.IsVertex [x, y] := by
        change (twoCoordinateCoreLayer a b layer.rank).IsVertex [x, y]
        exact (isVertex_iff_of_two_capacities
          (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
          ⟨x, hx, y, hy, rfl, hsum⟩
      have hcoreAdjacent : core.Adjacent word [x, y] := by
        change (twoCoordinateCoreLayer a b layer.rank).Adjacent word [x, y]
        apply (adjacent_append_trailing_zero_iff layer word [x, y] a b
          hcapacities hword hcoreVertex).1
        simpa using hdisplayed
      refine ⟨[x, y], ?_, by simp⟩
      rw [List.mem_toFinset, mem_neighbors_iff]
      exact hcoreAdjacent
  rw [List.toFinset_card_of_nodup
      ((twoCoordinateCoreLayer a b layer.rank).neighbors_nodup word),
    List.toFinset_card_of_nodup (layer.neighbors_nodup (word ++ [0]))] at hcard
  exact hcard.symm

theorem arePathExtremes_append_trailing_zero_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hleft : (twoCoordinateCoreLayer a b layer.rank).IsVertex left)
    (hright : (twoCoordinateCoreLayer a b layer.rank).IsVertex right) :
    layer.ArePathExtremes (left ++ [0]) (right ++ [0]) ↔
      (twoCoordinateCoreLayer a b layer.rank).ArePathExtremes left right := by
  have hleftDisplayed :=
    (isVertex_append_trailing_zero_iff layer left a b hcapacities).2 hleft
  have hrightDisplayed :=
    (isVertex_append_trailing_zero_iff layer right a b hcapacities).2 hright
  have hleftDegree :=
    neighbors_length_append_trailing_zero layer left a b hcapacities hleft
  have hrightDegree :=
    neighbors_length_append_trailing_zero layer right a b hcapacities hright
  constructor
  · rintro ⟨_, _, hne, hleftOne, hrightOne⟩
    refine ⟨hleft, hright, ?_, ?_, ?_⟩
    · intro hequal
      apply hne
      simp [hequal]
    · omega
    · omega
  · rintro ⟨_, _, hne, hleftOne, hrightOne⟩
    refine ⟨hleftDisplayed, hrightDisplayed, ?_, ?_, ?_⟩
    · intro hequal
      exact hne (List.append_cancel_right hequal)
    · omega
    · omega

theorem arePathExtremes_iff_effectiveWords_of_trailing_zero
    (layer : BoundedCompositionLayer) (left right : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.ArePathExtremes left right ↔
      layer.effectiveLayer.ArePathExtremes
        (layer.effectiveWord left) (layer.effectiveWord right) := by
  have hleftCoordinates :=
    (isVertex_iff_of_two_capacities_and_trailing_zero
      layer left a b hcapacities).1 hleft
  have hrightCoordinates :=
    (isVertex_iff_of_two_capacities_and_trailing_zero
      layer right a b hcapacities).1 hright
  rcases hleftCoordinates with ⟨x, hx, y, hy, rfl, hsumFirst⟩
  rcases hrightCoordinates with ⟨u, hu, v, hv, rfl, hsumSecond⟩
  have hfirstCore :
      (twoCoordinateCoreLayer a b layer.rank).IsVertex [x, y] :=
    (isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
      ⟨x, hx, y, hy, rfl, hsumFirst⟩
  have hsecondCore :
      (twoCoordinateCoreLayer a b layer.rank).IsVertex [u, v] :=
    (isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) [u, v] a b rfl).2
      ⟨u, hu, v, hv, rfl, hsumSecond⟩
  have haNonzero : a ≠ 0 := Nat.ne_of_gt hpositiveA
  have hbNonzero : b ≠ 0 := Nat.ne_of_gt hpositiveB
  simpa [effectiveLayer, effectiveWord, eraseZeroCoordinates, hcapacities,
    hpositiveA, hpositiveB, haNonzero, hbNonzero, twoCoordinateCoreLayer] using
    (arePathExtremes_append_trailing_zero_iff layer [x, y] [u, v] a b
      hcapacities hfirstCore hsecondCore)

theorem mem_twoCoordinateTrailingZeroOrder_iff
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    word ∈ twoCoordinateTrailingZeroOrder a b layer.rank ↔
      layer.IsVertex word := by
  have hcoreProper :
      (twoCoordinateCoreLayer a b layer.rank).ProperRank := by
    simpa [twoCoordinateCoreLayer, ProperRank, totalCapacity, hcapacities]
      using hproper
  constructor
  · intro hword
    simp only [twoCoordinateTrailingZeroOrder, List.mem_map] at hword
    rcases hword with ⟨coreWord, hcoreMem, rfl⟩
    have hcoreVertex :=
      (mem_twoCoordinateOrder_iff
        (twoCoordinateCoreLayer a b layer.rank) coreWord a b rfl
        hpositiveA hpositiveB hcoreProper).1 hcoreMem
    rw [isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) coreWord a b rfl] at hcoreVertex
    rcases hcoreVertex with ⟨x, hx, y, hy, rfl, hsum⟩
    apply (isVertex_iff_of_two_capacities_and_trailing_zero
      layer ([x, y] ++ [0]) a b hcapacities).2
    exact ⟨x, hx, y, hy, by simp, hsum⟩
  · intro hword
    rw [isVertex_iff_of_two_capacities_and_trailing_zero
      layer word a b hcapacities] at hword
    rcases hword with ⟨x, hx, y, hy, rfl, hsum⟩
    simp only [twoCoordinateTrailingZeroOrder, List.mem_map]
    refine ⟨[x, y], ?_, by simp⟩
    apply (mem_twoCoordinateOrder_iff
      (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl
      hpositiveA hpositiveB hcoreProper).2
    exact (isVertex_iff_of_two_capacities
      (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
      ⟨x, hx, y, hy, rfl, hsum⟩

theorem isNontrivialPathLayer_of_two_capacities_and_trailing_zero
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b, 0])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.IsNontrivialPathLayer := by
  have hcoreProper :
      (twoCoordinateCoreLayer a b layer.rank).ProperRank := by
    simpa [twoCoordinateCoreLayer, ProperRank, totalCapacity, hcapacities]
      using hproper
  refine ⟨twoCoordinateTrailingZeroOrder a b layer.rank, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [twoCoordinateTrailingZeroOrder, twoCoordinateCoreLayer] using
      (twoCoordinateOrder_length_ge_two
        (twoCoordinateCoreLayer a b layer.rank) a b rfl
        hpositiveA hpositiveB hcoreProper)
  · unfold twoCoordinateTrailingZeroOrder
    exact (twoCoordinateOrder_nodup a b layer.rank).map
      (List.append_left_injective [0])
  · intro word
    exact mem_twoCoordinateTrailingZeroOrder_iff layer word a b
      hcapacities hpositiveA hpositiveB hproper
  · unfold twoCoordinateTrailingZeroOrder
    apply listConsecutive_map_of (fun word => word ++ [0])
    · intro first second
        (hadjacent : (twoCoordinateCoreLayer a b layer.rank).Adjacent
          first second)
      exact (adjacent_append_trailing_zero_iff layer first second a b
        hcapacities hadjacent.1 hadjacent.2.1).2 hadjacent
    · exact twoCoordinateOrder_consecutive
        (twoCoordinateCoreLayer a b layer.rank) a b rfl
        hpositiveA hpositiveB hcoreProper
  · intro left right hadjacent
    have hleft :=
      (isVertex_iff_of_two_capacities_and_trailing_zero
        layer left a b hcapacities).1 hadjacent.1
    have hright :=
      (isVertex_iff_of_two_capacities_and_trailing_zero
        layer right a b hcapacities).1 hadjacent.2.1
    rcases hleft with ⟨x, hx, y, hy, rfl, hsumFirst⟩
    rcases hright with ⟨u, hu, v, hv, rfl, hsumSecond⟩
    have hfirstCore :
        (twoCoordinateCoreLayer a b layer.rank).IsVertex [x, y] :=
      (isVertex_iff_of_two_capacities
        (twoCoordinateCoreLayer a b layer.rank) [x, y] a b rfl).2
        ⟨x, hx, y, hy, rfl, hsumFirst⟩
    have hsecondCore :
        (twoCoordinateCoreLayer a b layer.rank).IsVertex [u, v] :=
      (isVertex_iff_of_two_capacities
        (twoCoordinateCoreLayer a b layer.rank) [u, v] a b rfl).2
        ⟨u, hu, v, hv, rfl, hsumSecond⟩
    have hcoreAdjacent :
        (twoCoordinateCoreLayer a b layer.rank).Adjacent [x, y] [u, v] :=
      (adjacent_append_trailing_zero_iff layer [x, y] [u, v] a b
        hcapacities hfirstCore hsecondCore).1 (by simpa using hadjacent)
    rcases twoCoordinateOrder_edges_consecutive
      (twoCoordinateCoreLayer a b layer.rank) a b rfl hpositiveA
      hpositiveB hcoreProper [x, y] [u, v] hcoreAdjacent with
      ⟨before, after, hforward | hbackward⟩
    · refine ⟨before.map (fun word => word ++ [0]),
        after.map (fun word => word ++ [0]), Or.inl ?_⟩
      have hmapped := congrArg (List.map fun word => word ++ [0]) hforward
      simpa [twoCoordinateTrailingZeroOrder, twoCoordinateCoreLayer] using hmapped
    · refine ⟨before.map (fun word => word ++ [0]),
        after.map (fun word => word ++ [0]), Or.inr ?_⟩
      have hmapped := congrArg (List.map fun word => word ++ [0]) hbackward
      simpa [twoCoordinateTrailingZeroOrder, twoCoordinateCoreLayer] using hmapped

/-- The exact computed-path-layer predicate is invariant under every frozen
ordered planar coordinate permutation. -/
theorem isNontrivialPathLayer_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (hpath : layer.IsNontrivialPathLayer) :
    (layer.permute view).IsNontrivialPathLayer := by
  rcases hpath with ⟨order, hlength, hnodup, hcoverage, hconsecutive, hedges⟩
  refine ⟨order.map view.permuteWord, by simpa, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro first hfirst second hsecond hequal
    have hfirstVertex : layer.IsVertex first := (hcoverage first).1 hfirst
    have hsecondVertex : layer.IsVertex second := (hcoverage second).1 hsecond
    have hfirstLength := (layer.isVertex_length first hfirstVertex).trans hdimension
    have hsecondLength := (layer.isVertex_length second hsecondVertex).trans hdimension
    have hrestored := congrArg view.restoreWord hequal
    simpa [view.restoreWord_permuteWord first hfirstLength,
      view.restoreWord_permuteWord second hsecondLength] using hrestored
  · intro word
    constructor
    · intro hword
      simp only [List.mem_map] at hword
      rcases hword with ⟨original, horiginal, rfl⟩
      exact isVertex_permuteWord layer view original hdimension
        ((hcoverage original).1 horiginal)
    · intro hword
      let original := view.restoreWord word
      have horiginal : layer.IsVertex original :=
        isVertex_restoreWord layer view word hdimension hword
      have horiginalMem : original ∈ order := (hcoverage original).2 horiginal
      refine List.mem_map.mpr ⟨original, horiginalMem, ?_⟩
      have hwordLength : word.length = 3 := by
        simpa using (layer.permute view).isVertex_length word hword
      exact view.permuteWord_restoreWord word hwordLength
  · apply listConsecutive_map_of view.permuteWord
    · intro first second (hadjacent : layer.Adjacent first second)
      have hfirstLength :=
        (layer.isVertex_length first hadjacent.1).trans hdimension
      have hsecondLength :=
        (layer.isVertex_length second hadjacent.2.1).trans hdimension
      exact (adjacent_permuteWord_iff layer view first second hdimension
        hfirstLength hsecondLength).2 hadjacent
    · exact hconsecutive
  · intro left right hadjacent
    let originalLeft := view.restoreWord left
    let originalRight := view.restoreWord right
    have hleftLength : left.length = 3 := by
      simpa using (layer.permute view).isVertex_length left hadjacent.1
    have hrightLength : right.length = 3 := by
      simpa using (layer.permute view).isVertex_length right hadjacent.2.1
    have horiginalLeft : layer.IsVertex originalLeft :=
      isVertex_restoreWord layer view left hdimension hadjacent.1
    have horiginalRight : layer.IsVertex originalRight :=
      isVertex_restoreWord layer view right hdimension hadjacent.2.1
    have hleftPermute : view.permuteWord originalLeft = left := by
      exact view.permuteWord_restoreWord left hleftLength
    have hrightPermute : view.permuteWord originalRight = right := by
      exact view.permuteWord_restoreWord right hrightLength
    have horiginalAdjacent : layer.Adjacent originalLeft originalRight := by
      apply (adjacent_permuteWord_iff layer view originalLeft originalRight
        hdimension (by simp [originalLeft]) (by simp [originalRight])).1
      simpa [hleftPermute, hrightPermute] using hadjacent
    rcases hedges originalLeft originalRight horiginalAdjacent with
      ⟨before, after, hforward | hbackward⟩
    · refine ⟨before.map view.permuteWord, after.map view.permuteWord,
        Or.inl ?_⟩
      have hmapped := congrArg (List.map view.permuteWord) hforward
      simpa [hleftPermute, hrightPermute] using hmapped
    · refine ⟨before.map view.permuteWord, after.map view.permuteWord,
        Or.inr ?_⟩
      have hmapped := congrArg (List.map view.permuteWord) hbackward
      simpa [hleftPermute, hrightPermute] using hmapped

theorem isNontrivialPathLayer_permute_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    (layer.permute view).IsNontrivialPathLayer ↔
      layer.IsNontrivialPathLayer := by
  constructor
  · intro hpath
    have hinverse := isNontrivialPathLayer_permute (layer.permute view)
      view.inverse (by simp) hpath
    rw [permute_inverse layer view hdimension] at hinverse
    exact hinverse
  · exact isNontrivialPathLayer_permute layer view hdimension

theorem neighbors_length_permuteWord
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) :
    ((layer.permute view).neighbors (view.permuteWord word)).length =
      (layer.neighbors word).length := by
  have hwordLength := (layer.isVertex_length word hword).trans hdimension
  have hcard :
      (layer.neighbors word).toFinset.card =
        ((layer.permute view).neighbors (view.permuteWord word)).toFinset.card := by
    apply Finset.card_bij (fun candidate _ => view.permuteWord candidate)
    · intro candidate hcandidate
      rw [List.mem_toFinset, mem_neighbors_iff] at hcandidate ⊢
      have hcandidateLength :=
        (layer.isVertex_length candidate hcandidate.2.1).trans hdimension
      exact (adjacent_permuteWord_iff layer view word candidate hdimension
        hwordLength hcandidateLength).2 hcandidate
    · intro first hfirst second hsecond hequal
      rw [List.mem_toFinset, mem_neighbors_iff] at hfirst hsecond
      have hfirstLength :=
        (layer.isVertex_length first hfirst.2.1).trans hdimension
      have hsecondLength :=
        (layer.isVertex_length second hsecond.2.1).trans hdimension
      have hrestored := congrArg view.restoreWord hequal
      simpa [view.restoreWord_permuteWord first hfirstLength,
        view.restoreWord_permuteWord second hsecondLength] using hrestored
    · intro displayed hdisplayed
      rw [List.mem_toFinset, mem_neighbors_iff] at hdisplayed
      let original := view.restoreWord displayed
      have horiginalVertex : layer.IsVertex original :=
        isVertex_restoreWord layer view displayed hdimension hdisplayed.2.1
      have hdisplayedLength : displayed.length = 3 := by
        simpa using (layer.permute view).isVertex_length displayed hdisplayed.2.1
      have hpermute : view.permuteWord original = displayed :=
        view.permuteWord_restoreWord displayed hdisplayedLength
      have horiginalLength :=
        (layer.isVertex_length original horiginalVertex).trans hdimension
      have horiginalAdjacent : layer.Adjacent word original := by
        apply (adjacent_permuteWord_iff layer view word original hdimension
          hwordLength horiginalLength).1
        simpa [hpermute] using hdisplayed
      refine ⟨original, ?_, hpermute⟩
      rw [List.mem_toFinset, mem_neighbors_iff]
      exact horiginalAdjacent
  rw [List.toFinset_card_of_nodup (layer.neighbors_nodup word),
    List.toFinset_card_of_nodup
      ((layer.permute view).neighbors_nodup (view.permuteWord word))] at hcard
  exact hcard.symm

theorem arePathExtremes_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).ArePathExtremes
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.ArePathExtremes left right := by
  have hleftLength := (layer.isVertex_length left hleft).trans hdimension
  have hrightLength := (layer.isVertex_length right hright).trans hdimension
  have hleftPermuted :=
    isVertex_permuteWord layer view left hdimension hleft
  have hrightPermuted :=
    isVertex_permuteWord layer view right hdimension hright
  have hleftDegree := neighbors_length_permuteWord layer view left hdimension hleft
  have hrightDegree :=
    neighbors_length_permuteWord layer view right hdimension hright
  constructor
  · rintro ⟨_, _, hne, hleftOne, hrightOne⟩
    refine ⟨hleft, hright, ?_, ?_, ?_⟩
    · intro hequal
      apply hne
      simp [hequal]
    · omega
    · omega
  · rintro ⟨_, _, hne, hleftOne, hrightOne⟩
    refine ⟨hleftPermuted, hrightPermuted, ?_, ?_, ?_⟩
    · intro hequal
      apply hne
      have hrestored := congrArg view.restoreWord hequal
      simpa [view.restoreWord_permuteWord left hleftLength,
        view.restoreWord_permuteWord right hrightLength] using hrestored
    · omega
    · omega

theorem isNontrivialPathLayer_of_effectiveDimension_eq_two
    (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = 3)
    (heffectiveDimension : layer.effectiveDimension = 2)
    (hproper : layer.ProperRank) :
    layer.IsNontrivialPathLayer := by
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  by_cases haZero : a = 0
  · subst a
    have hbPositive : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro hbZero
      subst b
      by_cases hcPositive : 0 < c <;>
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          hcPositive] at heffectiveDimension
    have hcPositive : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro hcZero
      subst c
      simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
        hbPositive] at heffectiveDimension
    have hpermutedCapacities :
        (layer.permute .view120).capacities = [b, c, 0] := by
      simp [permute, OrderedPlanarView.permuteWord, hcapacities,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
    have hpermutedPath :=
      isNontrivialPathLayer_of_two_capacities_and_trailing_zero
        (layer.permute .view120) b c hpermutedCapacities hbPositive
        hcPositive (permute_properRank layer .view120 hdimension hproper)
    exact (isNontrivialPathLayer_permute_iff layer .view120 hdimension).1
      hpermutedPath
  · have haPositive : 0 < a := Nat.pos_of_ne_zero haZero
    by_cases hbZero : b = 0
    · subst b
      have hcPositive : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro hcZero
        subst c
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          haPositive] at heffectiveDimension
      have hpermutedCapacities :
          (layer.permute .view021).capacities = [a, c, 0] := by
        simp [permute, OrderedPlanarView.permuteWord, hcapacities,
          OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
      have hpermutedPath :=
        isNontrivialPathLayer_of_two_capacities_and_trailing_zero
          (layer.permute .view021) a c hpermutedCapacities haPositive
          hcPositive (permute_properRank layer .view021 hdimension hproper)
      exact (isNontrivialPathLayer_permute_iff layer .view021 hdimension).1
        hpermutedPath
    · have hbPositive : 0 < b := Nat.pos_of_ne_zero hbZero
      have hcZero : c = 0 := by
        by_contra hcZero
        have hcPositive : 0 < c := Nat.pos_of_ne_zero hcZero
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          haPositive, hbPositive, hcPositive] at heffectiveDimension
      subst c
      exact isNontrivialPathLayer_of_two_capacities_and_trailing_zero
        layer a b hcapacities haPositive hbPositive hproper

theorem arePathExtremes_iff_effectiveWords_of_effectiveDimension_eq_two
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (heffectiveDimension : layer.effectiveDimension = 2)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.ArePathExtremes left right ↔
      layer.effectiveLayer.ArePathExtremes
        (layer.effectiveWord left) (layer.effectiveWord right) := by
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  have hleftLength := (layer.isVertex_length left hleft).trans hdimension
  have hrightLength := (layer.isVertex_length right hright).trans hdimension
  rcases List.length_eq_three.mp hleftLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp hrightLength with ⟨u, v, w, rfl⟩
  by_cases haZero : a = 0
  · subst a
    have hbPositive : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro hbZero
      subst b
      by_cases hcPositive : 0 < c <;>
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          hcPositive] at heffectiveDimension
    have hcPositive : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro hcZero
      subst c
      simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
        hbPositive] at heffectiveDimension
    have hxZero : x = 0 := by
      have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three
        layer [x, y, z] 0 hdimension (by omega) hleft
      have : x ≤ 0 := by
        simpa [coordinate, capacity, hcapacities] using hbound
      omega
    have huZero : u = 0 := by
      have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three
        layer [u, v, w] 0 hdimension (by omega) hright
      have : u ≤ 0 := by
        simpa [coordinate, capacity, hcapacities] using hbound
      omega
    have hpermutedCapacities :
        (layer.permute .view120).capacities = [b, c, 0] := by
      simp [permute, OrderedPlanarView.permuteWord, hcapacities,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
    have hleftPermuted :=
      isVertex_permuteWord layer .view120 [x, y, z] hdimension hleft
    have hrightPermuted :=
      isVertex_permuteWord layer .view120 [u, v, w] hdimension hright
    have hpermutation :=
      arePathExtremes_permuteWord_iff layer .view120 [x, y, z] [u, v, w]
        hdimension hleft hright
    have hcanonical :=
      arePathExtremes_iff_effectiveWords_of_trailing_zero
        (layer.permute .view120) (OrderedPlanarView.permuteWord .view120 [x, y, z])
        (OrderedPlanarView.permuteWord .view120 [u, v, w]) b c hpermutedCapacities
        hbPositive hcPositive hleftPermuted hrightPermuted
    have hcombined := hpermutation.symm.trans hcanonical
    have hbNonzero : b ≠ 0 := Nat.ne_of_gt hbPositive
    have hcNonzero : c ≠ 0 := Nat.ne_of_gt hcPositive
    simpa [permute, OrderedPlanarView.permuteWord, effectiveLayer,
      effectiveWord, eraseZeroCoordinates, hcapacities, hbPositive,
      hcPositive, hbNonzero, hcNonzero, hxZero, huZero,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] using hcombined
  · have haPositive : 0 < a := Nat.pos_of_ne_zero haZero
    by_cases hbZero : b = 0
    · subst b
      have hcPositive : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro hcZero
        subst c
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          haPositive] at heffectiveDimension
      have hyZero : y = 0 := by
        have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three
          layer [x, y, z] 1 hdimension (by omega) hleft
        have : y ≤ 0 := by
          simpa [coordinate, capacity, hcapacities] using hbound
        omega
      have hvZero : v = 0 := by
        have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three
          layer [u, v, w] 1 hdimension (by omega) hright
        have : v ≤ 0 := by
          simpa [coordinate, capacity, hcapacities] using hbound
        omega
      have hpermutedCapacities :
          (layer.permute .view021).capacities = [a, c, 0] := by
        simp [permute, OrderedPlanarView.permuteWord, hcapacities,
          OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
      have hleftPermuted :=
        isVertex_permuteWord layer .view021 [x, y, z] hdimension hleft
      have hrightPermuted :=
        isVertex_permuteWord layer .view021 [u, v, w] hdimension hright
      have hpermutation :=
        arePathExtremes_permuteWord_iff layer .view021 [x, y, z] [u, v, w]
          hdimension hleft hright
      have hcanonical :=
        arePathExtremes_iff_effectiveWords_of_trailing_zero
          (layer.permute .view021) (OrderedPlanarView.permuteWord .view021 [x, y, z])
          (OrderedPlanarView.permuteWord .view021 [u, v, w]) a c hpermutedCapacities
          haPositive hcPositive hleftPermuted hrightPermuted
      have hcombined := hpermutation.symm.trans hcanonical
      have haNonzero : a ≠ 0 := Nat.ne_of_gt haPositive
      have hcNonzero : c ≠ 0 := Nat.ne_of_gt hcPositive
      simpa [permute, OrderedPlanarView.permuteWord, effectiveLayer,
        effectiveWord, eraseZeroCoordinates, hcapacities, haPositive,
        hcPositive, haNonzero, hcNonzero, hyZero, hvZero,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] using hcombined
    · have hbPositive : 0 < b := Nat.pos_of_ne_zero hbZero
      have hcZero : c = 0 := by
        by_contra hcZero
        have hcPositive : 0 < c := Nat.pos_of_ne_zero hcZero
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          haPositive, hbPositive, hcPositive] at heffectiveDimension
      subst c
      exact arePathExtremes_iff_effectiveWords_of_trailing_zero
        layer [x, y, z] [u, v, w] a b hcapacities haPositive hbPositive
        hleft hright

theorem displayed_planar_degeneracy_classification
    (layer : BoundedCompositionLayer) (witness : Vertex)
    (hwitness : layer.IsVertex witness)
    (hdimension : layer.dimension = 3) :
    layer.IsSingleton ∨
      layer.IsNontrivialPathLayer ∨
      (layer.effectiveLayer.PositiveCapacities ∧
        layer.effectiveLayer.ProperRank ∧
        layer.effectiveDimension = 3) := by
  have heffectiveWitness := layer.isVertex_effectiveWord witness hwitness
  have hpositive := layer.effectiveLayer_positiveCapacities
  have heffectiveDimensionLe : layer.effectiveDimension ≤ 3 := by
    calc
      layer.effectiveDimension =
          (layer.capacities.filter fun capacity => decide (0 < capacity)).length := rfl
      _ ≤ layer.capacities.length := List.length_filter_le _ _
      _ = 3 := hdimension
  by_cases hproper : layer.ProperRank
  · have heffectiveProper := (layer.effectiveLayer_properRank_iff).2 hproper
    by_cases hsmall : layer.effectiveDimension ≤ 1
    · left
      apply layer.isSingleton_of_effectiveLayer_isSingleton witness hwitness
      exact layer.effectiveLayer.isSingleton_of_dimension_le_one_of_isVertex
        (layer.effectiveWord witness) hsmall heffectiveWitness
    · have hdimensionCases :
          layer.effectiveDimension = 2 ∨ layer.effectiveDimension = 3 := by
        omega
      rcases hdimensionCases with htwo | hthree
      · exact Or.inr (Or.inl
          (isNontrivialPathLayer_of_effectiveDimension_eq_two
            layer hdimension htwo hproper))
      · exact Or.inr (Or.inr ⟨hpositive, heffectiveProper, hthree⟩)
  · left
    have hnotEffectiveProper : ¬layer.effectiveLayer.ProperRank := by
      simpa [layer.effectiveLayer_properRank_iff] using hproper
    rw [ProperRank] at hnotEffectiveProper
    have hrankLe :
        layer.effectiveLayer.rank ≤ layer.effectiveLayer.totalCapacity := by
      rw [isVertex_iff_forall₂] at heffectiveWitness
      have hsumLe := forall₂_sum_le heffectiveWitness.1
      simpa [totalCapacity, heffectiveWitness.2] using hsumLe
    have hextreme : layer.effectiveLayer.rank = 0 ∨
        layer.effectiveLayer.rank = layer.effectiveLayer.totalCapacity := by
      omega
    apply layer.isSingleton_of_effectiveLayer_isSingleton witness hwitness
    rcases hextreme with hzero | htotal
    · exact layer.effectiveLayer.isSingleton_of_rank_eq_zero hzero
    · exact layer.effectiveLayer.isSingleton_of_rank_eq_totalCapacity htotal

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
