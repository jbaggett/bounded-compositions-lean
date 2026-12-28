/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Checker
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.SmallGraphsData
import Mathlib.Tactic

/-!
# Lemma 6.7 on the small graphs reached by the induction

The stored paths are indexed only on symmetry representatives.  The lookup below tries all six
coordinate permutations, with and without global complementation, maps a stored path back, and
then validates that mapped path on the presentation where it is used.  Thus the certificate needs
no theorem about the symmetry maps.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer (Vertex)

/-! ## Computable symmetry lookup -/

/-- A coordinate permutation and the positions that undo it. -/
structure CoordinatePermutation where
  forward : List Nat
  inverse : List Nat
deriving DecidableEq, Repr

/-- The six permutations of three coordinates. -/
def coordinatePermutations : List CoordinatePermutation := [
  { forward := [0, 1, 2], inverse := [0, 1, 2] },
  { forward := [0, 2, 1], inverse := [0, 2, 1] },
  { forward := [1, 0, 2], inverse := [1, 0, 2] },
  { forward := [1, 2, 0], inverse := [2, 0, 1] },
  { forward := [2, 0, 1], inverse := [1, 2, 0] },
  { forward := [2, 1, 0], inverse := [2, 1, 0] }
]

/-- Six coordinate permutations, each without and with complementation. -/
def smallGraphSymmetries : List (CoordinatePermutation × Bool) :=
  coordinatePermutations.flatMap fun permutation =>
    [(permutation, false), (permutation, true)]

/-- Image presentation under a coordinate permutation and optional complement. -/
def mapLayer (layer : BoundedCompositionLayer)
    (permutation : CoordinatePermutation) (complement : Bool) :
    BoundedCompositionLayer where
  capacities := permutation.forward.map fun coordinate =>
    layer.capacity coordinate
  rank := if complement then layer.totalCapacity - layer.rank else layer.rank

/-- Image of one word under the same symmetry. -/
def mapWord (layer : BoundedCompositionLayer)
    (permutation : CoordinatePermutation) (complement : Bool)
    (word : Vertex) : Vertex :=
  permutation.forward.map fun coordinate =>
    if complement then
      layer.capacity coordinate - layer.coordinate word coordinate
    else
      layer.coordinate word coordinate

/-- Map a word in the image coordinates back to the original coordinate order. -/
def unmapWord (layer : BoundedCompositionLayer)
    (permutation : CoordinatePermutation) (complement : Bool)
    (word : Vertex) : Vertex :=
  (List.range 3).map fun coordinate =>
    let imageCoordinate := permutation.inverse.getD coordinate 0
    if complement then
      layer.capacity coordinate - word.getD imageCoordinate 0
    else
      word.getD imageCoordinate 0

/-- Find an oriented stored path in one representative presentation. -/
def findEntryPath (entries : List SmallPathEntry)
    (start finish : Vertex) : Option (List Vertex) :=
  entries.findSome? fun entry =>
    if entry.start = start ∧ entry.finish = finish then
      some entry.order
    else if entry.start = finish ∧ entry.finish = start then
      some entry.order.reverse
    else
      none

/-- Find a stored path after a presentation has been moved to a representative. -/
def findStoredPath (layer : BoundedCompositionLayer)
    (start finish : Vertex) : Option (List Vertex) :=
  smallPathGroups.findSome? fun group =>
    if group.capacities = layer.capacities ∧ group.rank = layer.rank then
      findEntryPath group.entries start finish
    else
      none

/-- Try all twelve symmetries and map the first stored representative path back. -/
def lookupSmallPath (layer : BoundedCompositionLayer)
    (start finish : Vertex) : Option (List Vertex) :=
  smallGraphSymmetries.findSome? fun symmetry =>
    let permutation := symmetry.1
    let complement := symmetry.2
    let imageLayer := mapLayer layer permutation complement
    let imageStart := mapWord layer permutation complement start
    let imageFinish := mapWord layer permutation complement finish
    match findStoredPath imageLayer imageStart imageFinish with
    | none => none
    | some order =>
        some (order.map fun word =>
          unmapWord layer permutation complement word)

/-! ## The checked sweep -/

/-- Validate the path returned by the symmetry-compressed lookup, if one is found. -/
def lookedUpPathB (layer : BoundedCompositionLayer)
    (start finish : Vertex) : Bool :=
  match lookupSmallPath layer start finish with
  | none => false
  | some order => spanningPathOrderB layer start finish order

/-- The disjunction needed for one ordered pair of vertices. -/
def smallGraphPairB (layer : BoundedCompositionLayer)
    (start finish : Vertex) : Bool :=
  decide (start = finish) ||
  badStarB layer start finish ||
  cutStepB layer start finish ||
  peelStepB layer start finish ||
  lookedUpPathB layer start finish

/-- Sweep every ordered pair in every actively trimmed small presentation. -/
def smallGraphsSweepB : Bool :=
  smallPresentations.all fun layer =>
    layer.vertices.all fun start =>
      layer.vertices.all fun finish => smallGraphPairB layer start finish

theorem hasSpanningPath_of_smallGraphPairB
    (layer : BoundedCompositionLayer) (start finish : Vertex)
    (hpair : smallGraphPairB layer start finish = true)
    (hne : start ≠ finish) (hnotBad : ¬ layer.BadStar start finish)
    (hnotCut : ¬ CutStepAvailable layer start finish)
    (hnotPeel : ¬ PeelStepAvailable layer start finish) :
    layer.HasSpanningPath start finish := by
  have hequalFalse : decide (start = finish) = false := by
    simp [hne]
  have hbadFalse : badStarB layer start finish = false :=
    (badStarB_eq_false_iff layer start finish).2 hnotBad
  have hcutFalse : cutStepB layer start finish = false :=
    Bool.eq_false_of_not_eq_true fun htrue =>
      hnotCut (cutStepB_sound layer start finish htrue)
  have hpeelFalse : peelStepB layer start finish = false :=
    Bool.eq_false_of_not_eq_true fun htrue =>
      hnotPeel (peelStepB_sound layer start finish htrue)
  simp only [smallGraphPairB, hequalFalse, hbadFalse, hcutFalse,
    hpeelFalse, Bool.false_or] at hpair
  unfold lookedUpPathB at hpair
  cases hlookup : lookupSmallPath layer start finish with
  | none => simp [hlookup] at hpair
  | some order =>
      exact ⟨order, spanningPathOrderB_sound layer start finish order
        (by simpa [hlookup] using hpair)⟩

theorem smallGraphsReached_of_sweep
    (hsweepChecked : smallGraphsSweepB = true) :
    SmallGraphsReachedStatement := by
  intro layer start finish htrim hthree hcap hstart hfinish hne
    hnotBad hnotCut hnotPeel
  have hlayer : layer ∈ smallPresentations :=
    mem_smallPresentations layer htrim hthree hcap
  simp only [smallGraphsSweepB, List.all_eq_true] at hsweepChecked
  exact hasSpanningPath_of_smallGraphPairB layer start finish
    (hsweepChecked layer hlayer start hstart finish hfinish)
    hne hnotBad hnotCut hnotPeel

/-- The sole native certificate in the PeelRoute development. -/
theorem smallGraphsSweep_checked : smallGraphsSweepB = true := by
  native_decide

theorem smallGraphsReached : SmallGraphsReachedStatement :=
  smallGraphsReached_of_sweep smallGraphsSweep_checked

end PeelRoute

end BrualdiInterchange.TraversalT2
