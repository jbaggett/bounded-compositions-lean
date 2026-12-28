/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCuts
import BrualdiLean.RealizationGraph.TraversalT2.PlanarDegeneracy
import Mathlib.Tactic

/-!
# Kernel-checked Boolean predicates for the small-graph certificate

The final finite sweep uses the predicates in this file.  Their soundness is proved in the
kernel; the only `native_decide` in the route occurs in `SmallGraphs.lean`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer (Vertex)

/-! ## Spanning-path orders -/

/-- Executable consecutive-adjacency check. -/
def consecutiveAdjacentB (layer : BoundedCompositionLayer) : List Vertex → Bool
  | [] => true
  | [_] => true
  | first :: second :: tail =>
      layer.adjacentB first second &&
        consecutiveAdjacentB layer (second :: tail)

theorem consecutiveAdjacentB_eq_true_iff
    (layer : BoundedCompositionLayer) (order : List Vertex) :
    consecutiveAdjacentB layer order = true ↔
      ListConsecutive layer.Adjacent order := by
  induction order with
  | nil => simp [consecutiveAdjacentB, ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [consecutiveAdjacentB, ListConsecutive]
      | cons second rest =>
          simp [consecutiveAdjacentB, ListConsecutive, ih,
            BoundedCompositionLayer.adjacentB_eq_true_iff]

/-- Boolean validation of a proposed spanning-path ordering. -/
def spanningPathOrderB (layer : BoundedCompositionLayer)
    (start finish : Vertex) (order : List Vertex) : Bool :=
  decide (start ∈ layer.vertices) &&
  decide (finish ∈ layer.vertices) &&
  decide (order.head? = some start) &&
  decide (order.getLast? = some finish) &&
  decide order.Nodup &&
  consecutiveAdjacentB layer order &&
  decide (order.length = layer.vertices.length) &&
  order.all fun vertex => decide (vertex ∈ layer.vertices)

theorem spanningPathOrderB_sound
    (layer : BoundedCompositionLayer) (start finish : Vertex)
    (order : List Vertex)
    (hcheck : spanningPathOrderB layer start finish order = true) :
    layer.SpanningPathOrder start finish order := by
  simp only [spanningPathOrderB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨hstart, hfinish⟩, hhead⟩, hlast⟩, hnodup⟩,
      hconsecutive⟩, hlength⟩, hinclusion⟩
  have hsubset : order.toFinset ⊆ layer.vertices.toFinset := by
    intro vertex hvertex
    rw [List.mem_toFinset] at hvertex ⊢
    exact hinclusion vertex hvertex
  have hcard : layer.vertices.toFinset.card ≤ order.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup,
      List.toFinset_card_of_nodup layer.vertices_nodup, hlength]
  have hset : order.toFinset = layer.vertices.toFinset :=
    Finset.eq_of_subset_of_card_le hsubset hcard
  refine ⟨hstart, hfinish, hhead, hlast, hnodup,
    (consecutiveAdjacentB_eq_true_iff layer order).1 hconsecutive, ?_⟩
  intro vertex
  rw [← List.mem_toFinset, hset, List.mem_toFinset]

/-! ## Blocked pairs and exceptional presentations -/

/-- Complete executable test for a corridor pair. -/
def corridorB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  decide (layer.dimension = 3) &&
  decide (left ∈ layer.vertices) &&
  decide (right ∈ layer.vertices) &&
  decide (left ≠ right) &&
  orderedPlanarViews.any fun view =>
    decide (layer.coordinate left view.rowCoordinate =
      layer.coordinate right view.rowCoordinate) &&
    decide (layer.rowLower view <
      layer.coordinate left view.rowCoordinate) &&
    decide (layer.coordinate left view.rowCoordinate < layer.rowUpper view) &&
    decide (layer.rowLength view
      (layer.coordinate left view.rowCoordinate) = 2) &&
    (layer.rowVertices view
      (layer.coordinate left view.rowCoordinate)).all fun vertex =>
        decide (vertex = left ∨ vertex = right)

theorem corridorB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    corridorB layer left right = true ↔ layer.Corridor left right := by
  constructor
  · intro hcheck
    simp only [corridorB, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.all_eq_true] at hcheck
    rcases hcheck with
      ⟨⟨⟨⟨hdimension, hleft⟩, hright⟩, hne⟩, view, hview,
        ⟨⟨⟨⟨hrow, hlower⟩, hupper⟩, hlength⟩, hcomplete⟩⟩
    refine ⟨hdimension, hleft, hright, hne, view, hview, hrow,
      hlower, hupper, hlength, ?_⟩
    intro vertex
    constructor
    · intro hmember
      exact hcomplete vertex hmember
    · intro hchoice
      rcases hchoice with hchoice | hchoice
      · subst vertex
        exact (BoundedCompositionLayer.mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) left).2 ⟨hleft, rfl⟩
      · subst vertex
        exact (BoundedCompositionLayer.mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) right).2
          ⟨hright, hrow.symm⟩
  · rintro ⟨hdimension, hleft, hright, hne, view, hview, hrow,
      hlower, hupper, hlength, hcomplete⟩
    simp only [corridorB, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨hdimension, hleft⟩, hright⟩, hne⟩, view, hview,
      ⟨⟨⟨⟨hrow, hlower⟩, hupper⟩, hlength⟩, ?_⟩⟩
    intro vertex hmember
    exact (hcomplete vertex).1 hmember

/-- Complete executable test for either kind of blocked pair. -/
def badStarB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  corridorB layer left right ||
    (decide (layer.vertices.length ≤ 10) &&
      layer.smallFactorStarB left right)

@[simp] theorem badStarB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    badStarB layer left right = true ↔ layer.BadStar left right := by
  constructor
  · intro hcheck
    simp only [badStarB, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hcheck
    rcases hcheck with hcorridor | ⟨_, hsmall⟩
    · exact Or.inl ((corridorB_eq_true_iff layer left right).1 hcorridor)
    · exact Or.inr
        ((BoundedCompositionLayer.smallFactorStarB_eq_true_iff
          layer left right).1 hsmall)
  · intro hbad
    rcases hbad with hcorridor | hsmall
    · simp [badStarB, (corridorB_eq_true_iff layer left right).2 hcorridor]
    · have hlength :=
        BoundedCompositionLayer.vertices_length_le_ten_of_smallFactorStar
          layer left right hsmall
      simp [badStarB, hlength,
        (BoundedCompositionLayer.smallFactorStarB_eq_true_iff
          layer left right).2 hsmall]

/-- Search the actual vertices for an exceptional pair. -/
def hasExceptionalPairB (layer : BoundedCompositionLayer) : Bool :=
  decide (layer.vertices.length ≤ 10) &&
    layer.vertices.any fun left =>
      layer.vertices.any fun right => layer.smallFactorStarB left right

@[simp] theorem hasExceptionalPairB_eq_true_iff
    (layer : BoundedCompositionLayer) :
    hasExceptionalPairB layer = true ↔ HasExceptionalPair layer := by
  constructor
  · intro hcheck
    simp only [hasExceptionalPairB, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hcheck
    rcases hcheck with ⟨_, left, hleft, right, hright, hstar⟩
    exact ⟨left, right,
      (BoundedCompositionLayer.smallFactorStarB_eq_true_iff
        layer left right).1 hstar⟩
  · rintro ⟨left, right, hstar⟩
    have hleft := hstar.2.1
    have hright := hstar.2.2.1
    have hlength :=
      BoundedCompositionLayer.vertices_length_le_ten_of_smallFactorStar
        layer left right hstar
    simp only [hasExceptionalPairB, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    exact ⟨hlength, left, hleft, right, hright,
      (BoundedCompositionLayer.smallFactorStarB_eq_true_iff
        layer left right).2 hstar⟩

@[simp] theorem hasExceptionalPairB_eq_false_iff
    (layer : BoundedCompositionLayer) :
    hasExceptionalPairB layer = false ↔ ¬ HasExceptionalPair layer := by
  constructor
  · intro hfalse hexceptional
    have htrue := hasExceptionalPairB_eq_true_iff layer |>.2 hexceptional
    rw [hfalse] at htrue
    contradiction
  · intro hnot
    exact Bool.eq_false_of_not_eq_true fun htrue =>
      hnot ((hasExceptionalPairB_eq_true_iff layer).1 htrue)

/-! ## Cut and peel availability -/

/-- All real cuts of a concrete layer. -/
def allCuts (layer : BoundedCompositionLayer) : List (LayerCut layer) :=
  (List.finRange layer.dimension).flatMap
    fun coordinate : Fin layer.dimension =>
    (List.finRange (layer.capacity coordinate.val)).map
      fun cut : Fin (layer.capacity coordinate.val) =>
      { coordinate := coordinate.val
        coordinate_lt_dimension := coordinate.isLt
        cut := cut.val
        cut_lt_capacity := cut.isLt }

/-- Boolean form of the three alternatives in `DistantCase`. -/
def distantCaseB {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) : Bool :=
  decide (layer.coordinate u cut.coordinate + 3 ≤
    layer.coordinate v cut.coordinate) &&
  ((decide (cut.cut = layer.coordinate u cut.coordinate + 3) &&
      decide (layer.coordinate u cut.coordinate + 7 ≤
        layer.coordinate v cut.coordinate)) ||
    (decide (cut.cut = layer.coordinate u cut.coordinate) &&
      (decide (layer.t0 cut.coordinate <
        layer.coordinate u cut.coordinate) &&
        (decide (layer.coordinate u cut.coordinate + 4 ≤
          layer.coordinate v cut.coordinate) ||
          !hasExceptionalPairB cut.upperLayer))) ||
    (decide (cut.cut + 1 = layer.coordinate v cut.coordinate) &&
      (decide (layer.coordinate v cut.coordinate < layer.t1 cut.coordinate) &&
        (decide (layer.coordinate u cut.coordinate + 4 ≤
          layer.coordinate v cut.coordinate) ||
          !hasExceptionalPairB cut.lowerLayer))))

theorem distantCaseB_eq_true_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) :
    distantCaseB cut u v = true ↔ DistantCase cut u v := by
  simp [distantCaseB, DistantCase] <;> tauto

/-- Search every cut and both namings of the endpoint pair. -/
def cutStepB (layer : BoundedCompositionLayer) (u v : Vertex) : Bool :=
  (allCuts layer).any fun cut =>
    distantCaseB cut u v || distantCaseB cut v u

theorem cutStepB_sound
    (layer : BoundedCompositionLayer) (u v : Vertex)
    (hcheck : cutStepB layer u v = true) :
    CutStepAvailable layer u v := by
  simp only [cutStepB, List.any_eq_true, Bool.or_eq_true] at hcheck
  rcases hcheck with ⟨cut, _, hcase⟩
  exact ⟨cut, hcase.imp
    ((distantCaseB_eq_true_iff cut u v).1)
    ((distantCaseB_eq_true_iff cut v u).1)⟩

/-- Check whether one real cut supplies an allowed peel. -/
def peelAtB {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) : Bool :=
  ((decide (cut.cut + 2 = layer.t1 cut.coordinate) &&
      (decide (layer.coordinate u cut.coordinate + 3 ≤
        layer.t1 cut.coordinate) &&
        decide (layer.coordinate v cut.coordinate + 3 ≤
          layer.t1 cut.coordinate))) &&
      !badStarB cut.lowerLayer u v) ||
    ((decide (cut.cut = layer.t0 cut.coordinate + 1) &&
      (decide (layer.t0 cut.coordinate + 3 ≤
        layer.coordinate u cut.coordinate) &&
        decide (layer.t0 cut.coordinate + 3 ≤
          layer.coordinate v cut.coordinate))) &&
      !badStarB cut.upperLayer
        (cut.translateUpper u) (cut.translateUpper v))

@[simp] theorem badStarB_eq_false_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    badStarB layer left right = false ↔ ¬ layer.BadStar left right := by
  constructor
  · intro hfalse hbad
    have htrue := (badStarB_eq_true_iff layer left right).2 hbad
    rw [hfalse] at htrue
    contradiction
  · intro hnot
    exact Bool.eq_false_of_not_eq_true fun htrue =>
      hnot ((badStarB_eq_true_iff layer left right).1 htrue)

theorem peelAtB_eq_true_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) :
    peelAtB cut u v = true ↔
      (TopPeel cut u v ∧ ¬ cut.lowerLayer.BadStar u v) ∨
      (BottomPeel cut u v ∧
        ¬ cut.upperLayer.BadStar
          (cut.translateUpper u) (cut.translateUpper v)) := by
  simp [peelAtB, TopPeel, BottomPeel]

/-- Search every real cut for a top or bottom peel. -/
def peelStepB (layer : BoundedCompositionLayer) (u v : Vertex) : Bool :=
  (allCuts layer).any fun cut => peelAtB cut u v

theorem peelStepB_sound
    (layer : BoundedCompositionLayer) (u v : Vertex)
    (hcheck : peelStepB layer u v = true) :
    PeelStepAvailable layer u v := by
  simp only [peelStepB, List.any_eq_true] at hcheck
  rcases hcheck with ⟨cut, _, hpeel⟩
  exact ⟨cut, (peelAtB_eq_true_iff cut u v).1 hpeel⟩

/-! ## The finite family of small presentations -/

def capacitiesOneToSix : List Nat := [1, 2, 3, 4, 5, 6]

/-- The actively trimmed proper three-bin presentations with capacities in `1..6`. -/
def smallPresentations : List BoundedCompositionLayer :=
  capacitiesOneToSix.flatMap fun a =>
    capacitiesOneToSix.flatMap fun b =>
      capacitiesOneToSix.flatMap fun c =>
        ((List.range (a + b + c + 1)).map fun rank =>
          ({ capacities := [a, b, c], rank := rank } :
            BoundedCompositionLayer)).filter fun layer =>
              decide layer.IsActivelyTrimmed &&
                decide (0 < layer.rank ∧ layer.rank < layer.totalCapacity)

theorem mem_smallPresentations
    (layer : BoundedCompositionLayer)
    (htrim : layer.IsActivelyTrimmed)
    (hthree : ProperThreeBin layer)
    (hcap : ∀ i, i < 3 → layer.capacity i ≤ 6) :
    layer ∈ smallPresentations := by
  rcases layer with ⟨capacities, rank⟩
  have hdimension : capacities.length = 3 := hthree.2.2
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hdimension
  have haPositive : 0 < a := by
    simpa [BoundedCompositionLayer.dimension,
      BoundedCompositionLayer.capacity] using
      hthree.1 ⟨0, by simp [BoundedCompositionLayer.dimension]⟩
  have hbPositive : 0 < b := by
    simpa [BoundedCompositionLayer.dimension,
      BoundedCompositionLayer.capacity] using
      hthree.1 ⟨1, by simp [BoundedCompositionLayer.dimension]⟩
  have hcPositive : 0 < c := by
    simpa [BoundedCompositionLayer.dimension,
      BoundedCompositionLayer.capacity] using
      hthree.1 ⟨2, by simp [BoundedCompositionLayer.dimension]⟩
  have haBound : a ≤ 6 := by
    simpa [BoundedCompositionLayer.capacity] using hcap 0 (by omega)
  have hbBound : b ≤ 6 := by
    simpa [BoundedCompositionLayer.capacity] using hcap 1 (by omega)
  have hcBound : c ≤ 6 := by
    simpa [BoundedCompositionLayer.capacity] using hcap 2 (by omega)
  have ha : a ∈ capacitiesOneToSix := by
    simp [capacitiesOneToSix]
    omega
  have hb : b ∈ capacitiesOneToSix := by
    simp [capacitiesOneToSix]
    omega
  have hc : c ∈ capacitiesOneToSix := by
    simp [capacitiesOneToSix]
    omega
  have hrank : rank ∈ List.range (a + b + c + 1) := by
    rw [List.mem_range]
    have hproper := hthree.2.1.2
    simp [BoundedCompositionLayer.totalCapacity] at hproper
    omega
  simp only [smallPresentations, List.mem_flatMap]
  refine ⟨a, ha, b, hb, c, hc, ?_⟩
  rw [List.mem_filter]
  constructor
  · rw [List.mem_map]
    exact ⟨rank, hrank, rfl⟩
  · simpa only [Bool.and_eq_true, decide_eq_true_eq,
      BoundedCompositionLayer.ProperRank] using
      And.intro htrim hthree.2.1

end PeelRoute

end BrualdiInterchange.TraversalT2
