/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCornerWitnesses
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinLocality
import Mathlib.Tactic

/-! # Traversal T2: common-presentation reflection for SmallFactor*

The finite check in this file ranges over one actively trimmed presentation,
not over two independent literal witnesses.  Capacities and rank are the
shared key; all six row profiles and every endpoint position are recomputed
from that one layer.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A deliberately roomy finite carrier for active order-at-most-ten planar
presentations.  Completeness below places every relevant normalization in
this carrier; the executable filter retains only the active small shapes. -/
structure SmallActivePresentation where
  capacity0 : Fin 10
  capacity1 : Fin 10
  capacity2 : Fin 10
  rank : Fin 19
deriving DecidableEq, Fintype

def SmallActivePresentation.layer
    (presentation : SmallActivePresentation) : BoundedCompositionLayer :=
  { capacities := [presentation.capacity0.val, presentation.capacity1.val,
      presentation.capacity2.val],
    rank := presentation.rank.val }

/-- All coordinate minima and upper slacks have been removed. -/
def IsActivelyTrimmed (layer : BoundedCompositionLayer) : Prop :=
  layer.dimension = 3 ∧
    layer.rowLower .view012 = 0 ∧
    layer.rowUpper .view012 = layer.capacity 0 ∧
    layer.rowLower .view102 = 0 ∧
    layer.rowUpper .view102 = layer.capacity 1 ∧
    layer.rowLower .view201 = 0 ∧
    layer.rowUpper .view201 = layer.capacity 2

instance (layer : BoundedCompositionLayer) : Decidable layer.IsActivelyTrimmed := by
  unfold IsActivelyTrimmed
  infer_instance

/-- The computable part of `Corridor`.  The omitted complete-row clause is
automatic from the vertex assumptions and row length two, but only the easy
forward implication is needed by reflection. -/
def corridorCandidateB (layer : BoundedCompositionLayer)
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
      (layer.coordinate left view.rowCoordinate) = 2)

/-- Executable superset of equality/Corridor/SmallFactor* rejection. -/
def ecsCandidateB (layer : BoundedCompositionLayer)
    (terminal interface : Vertex) : Bool :=
  decide (terminal = interface) ||
    layer.corridorCandidateB terminal interface ||
    layer.smallFactorStarB terminal interface

/-- Two vertices lie on the same coordinate-zero extreme interface. -/
def commonZeroExtremeB (layer : BoundedCompositionLayer)
    (first second : Vertex) : Bool :=
  (decide (layer.coordinate first 0 = 0) &&
      decide (layer.coordinate second 0 = 0)) ||
    (decide (layer.coordinate first 0 = layer.capacity 0) &&
      decide (layer.coordinate second 0 = layer.capacity 0))

/-- The one-presentation rejection-window check. -/
def pairwiseCloseInCoordinateOneB (layer : BoundedCompositionLayer)
    (words : List Vertex) : Bool :=
  words.all fun first => words.all fun second =>
    decide (layer.coordinate first 1 ≤ layer.coordinate second 1 + 1 ∧
      layer.coordinate second 1 ≤ layer.coordinate first 1 + 1)

def zeroExtremeRejections (layer : BoundedCompositionLayer)
    (terminal : Vertex) : List Vertex :=
  layer.vertices.filter fun interface =>
    decide (layer.coordinate interface 0 = 0) &&
      layer.ecsCandidateB terminal interface

def maxExtremeRejections (layer : BoundedCompositionLayer)
    (terminal : Vertex) : List Vertex :=
  layer.vertices.filter fun interface =>
    decide (layer.coordinate interface 0 = layer.capacity 0) &&
      layer.ecsCandidateB terminal interface

def SmallActivePresentation.hasCloseExtremeRejections
    (presentation : SmallActivePresentation) : Bool :=
  let layer := presentation.layer
  if decide (0 < presentation.capacity0.val) &&
      decide (0 < presentation.capacity1.val) &&
      decide (0 < presentation.capacity2.val) &&
      decide (0 < presentation.rank.val ∧
        presentation.rank.val < presentation.capacity0.val +
          presentation.capacity1.val + presentation.capacity2.val) &&
      decide layer.IsActivelyTrimmed && decide (layer.vertices.length ≤ 10) then
    layer.vertices.all fun terminal =>
      layer.pairwiseCloseInCoordinateOneB
          (layer.zeroExtremeRejections terminal) &&
        layer.pairwiseCloseInCoordinateOneB
          (layer.maxExtremeRejections terminal)
  else true

def smallActivePresentations : List SmallActivePresentation :=
  (List.finRange 10).flatMap fun capacity0 =>
    (List.finRange 10).flatMap fun capacity1 =>
      (List.finRange 10).flatMap fun capacity2 =>
        (List.finRange 19).map fun rank =>
          ⟨capacity0, capacity1, capacity2, rank⟩

/-- Constructor used to print the exact 64-row active carrier compactly. -/
def smallPresentation (capacity0 capacity1 capacity2 rank : Nat) :
    SmallActivePresentation :=
  ⟨⟨capacity0 % 10, Nat.mod_lt _ (by omega)⟩,
    ⟨capacity1 % 10, Nat.mod_lt _ (by omega)⟩,
    ⟨capacity2 % 10, Nat.mod_lt _ (by omega)⟩,
    ⟨rank % 19, Nat.mod_lt _ (by omega)⟩⟩

/-- The exact 64 active trimmed presentations of order at most ten. -/
def eligibleSmallActivePresentations : List SmallActivePresentation := [
  smallPresentation 1 1 1 1, smallPresentation 1 1 1 2,
  smallPresentation 1 1 2 2, smallPresentation 1 2 1 2,
  smallPresentation 1 2 2 2, smallPresentation 1 2 2 3,
  smallPresentation 1 2 3 3, smallPresentation 1 3 2 3,
  smallPresentation 1 3 3 3, smallPresentation 1 3 3 4,
  smallPresentation 1 3 4 4, smallPresentation 1 4 3 4,
  smallPresentation 1 4 4 4, smallPresentation 1 4 4 5,
  smallPresentation 1 4 5 5, smallPresentation 1 5 4 5,
  smallPresentation 2 1 1 2, smallPresentation 2 1 2 2,
  smallPresentation 2 1 2 3, smallPresentation 2 1 3 3,
  smallPresentation 2 2 1 2, smallPresentation 2 2 1 3,
  smallPresentation 2 2 2 2, smallPresentation 2 2 2 3,
  smallPresentation 2 2 2 4, smallPresentation 2 2 3 3,
  smallPresentation 2 2 3 4, smallPresentation 2 2 4 4,
  smallPresentation 2 3 1 3, smallPresentation 2 3 2 3,
  smallPresentation 2 3 2 4, smallPresentation 2 3 3 3,
  smallPresentation 2 3 3 4, smallPresentation 2 3 3 5,
  smallPresentation 2 4 2 4,
  smallPresentation 3 1 2 3, smallPresentation 3 1 3 3,
  smallPresentation 3 1 3 4, smallPresentation 3 1 4 4,
  smallPresentation 3 2 1 3, smallPresentation 3 2 2 3,
  smallPresentation 3 2 2 4, smallPresentation 3 2 3 3,
  smallPresentation 3 2 3 4, smallPresentation 3 2 3 5,
  smallPresentation 3 3 1 3, smallPresentation 3 3 1 4,
  smallPresentation 3 3 2 3, smallPresentation 3 3 2 4,
  smallPresentation 3 3 2 5, smallPresentation 3 3 3 3,
  smallPresentation 3 3 3 6, smallPresentation 3 4 1 4,
  smallPresentation 4 1 3 4, smallPresentation 4 1 4 4,
  smallPresentation 4 1 4 5, smallPresentation 4 1 5 5,
  smallPresentation 4 2 2 4, smallPresentation 4 3 1 4,
  smallPresentation 4 4 1 4, smallPresentation 4 4 1 5,
  smallPresentation 4 5 1 5,
  smallPresentation 5 1 4 5, smallPresentation 5 4 1 5]

def computedEligibleSmallActivePresentations : List SmallActivePresentation :=
  smallActivePresentations.filter fun presentation =>
    let layer := presentation.layer
    decide (0 < presentation.capacity0.val) &&
      decide (0 < presentation.capacity1.val) &&
      decide (0 < presentation.capacity2.val) &&
      decide (0 < presentation.rank.val ∧
        presentation.rank.val < presentation.capacity0.val +
          presentation.capacity1.val + presentation.capacity2.val) &&
      decide layer.IsActivelyTrimmed && decide (layer.vertices.length ≤ 10)

def smallActivePresentationReflectionB : Bool :=
  eligibleSmallActivePresentations.all
    SmallActivePresentation.hasCloseExtremeRejections

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- The ordinary-decide certificate evaluates all 64 shared presentations.
/-- Kernel-checked certificate for the 64 eligible shared presentations. -/
theorem smallActivePresentationReflectionB_eq_true :
    smallActivePresentationReflectionB = true := by
  decide

theorem SmallActivePresentation.mem_smallActivePresentations
    (presentation : SmallActivePresentation) :
    presentation ∈ smallActivePresentations := by
  rcases presentation with ⟨capacity0, capacity1, capacity2, rank⟩
  simp [smallActivePresentations]

theorem rowLength_internal_ge_two_of_activelyTrimmed
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hpositive : layer.PositiveCapacities)
    (hactive : layer.IsActivelyTrimmed)
    (hlower : layer.rowLower view < row)
    (hupper : row < layer.rowUpper view) :
    2 ≤ layer.rowLength view row := by
  have hactive' := hactive
  rcases hactive with ⟨hdimension, _, _, _, _, _, _⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  simp [capacity, hcapacities] at ha hb hc
  cases view <;>
    simp [IsActivelyTrimmed, rowLower, rowUpper, rowLength, columnLower,
      columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hactive' hlower hupper ⊢ <;>
    split_ifs <;> omega

private theorem reflection_length_le_of_injective_into
    {α β : Type} (source : List α) (target : List β) (map : α → β)
    (hsource : source.Nodup)
    (hinjective : ∀ first ∈ source, ∀ second ∈ source,
      map first = map second → first = second)
    (hinto : ∀ item ∈ source, map item ∈ target) :
    source.length ≤ target.length := by
  classical
  have hmapNodup : (source.map map).Nodup := by
    rw [List.nodup_map_iff_inj_on hsource]
    exact hinjective
  have hsubset : (source.map map).toFinset ⊆ target.toFinset := by
    intro item hitem
    simp only [List.mem_toFinset, List.mem_map] at hitem ⊢
    rcases hitem with ⟨sourceItem, hsourceItem, rfl⟩
    exact hinto sourceItem hsourceItem
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map] at hcard
  exact hcard.trans (List.toFinset_card_le target)

/-- Every fully active coordinate contributes two distinct row endpoints per
unit of capacity.  This is the analytic compression from the roomy bound nine
to the exact order-at-most-ten bound five. -/
theorem twice_capacity_le_vertices_length_of_activelyTrimmed
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities)
    (hactive : layer.IsActivelyTrimmed) :
    2 * layer.capacity view.rowCoordinate ≤ layer.vertices.length := by
  let cap := layer.capacity view.rowCoordinate
  let source : List (Sum Nat Nat) :=
    (List.range cap).map Sum.inl ++
      (List.range cap).map fun row => Sum.inr (row + 1)
  let targetLayer := layer.permute view
  let realize : Sum Nat Nat → Vertex
    | .inl row => view.restoreWord (targetLayer.rowLowerEndpoint row)
    | .inr row => view.restoreWord (targetLayer.rowUpperEndpoint row)
  rcases hactive with ⟨hdimension, hl0, hu0, hl1, hu1, hl2, hu2⟩
  have hactive : layer.IsActivelyTrimmed :=
    ⟨hdimension, hl0, hu0, hl1, hu1, hl2, hu2⟩
  have hbounds : layer.rowLower view = 0 ∧
      layer.rowUpper view = layer.capacity view.rowCoordinate := by
    cases view <;>
      simp [rowLower, rowUpper, capacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hl0 hu0 hl1 hu1 hl2 hu2 ⊢ <;>
      omega
  have hlowerNeUpper : ∀ lower upper,
      Sum.inl lower ∈ source → Sum.inr upper ∈ source →
        realize (Sum.inl lower) ≠ realize (Sum.inr upper) := by
    intro lower upper hlowerMem hupperMem hequal
    have hlowerBound : lower < cap := by simpa [source] using hlowerMem
    have hupperBounds : 0 < upper ∧ upper ≤ cap := by
      simp [source] at hupperMem
      omega
    have hpermuted := congrArg view.permuteWord hequal
    have hlowerLength : (targetLayer.rowLowerEndpoint lower).length = 3 := by
      simp [rowLowerEndpoint]
    have hupperLength : (targetLayer.rowUpperEndpoint upper).length = 3 := by
      simp [rowUpperEndpoint]
    rw [view.permuteWord_restoreWord _ hlowerLength,
      view.permuteWord_restoreWord _ hupperLength] at hpermuted
    have hrows := congrArg (fun word => targetLayer.coordinate word 0) hpermuted
    have hrow : lower = upper := by simpa using hrows
    subst upper
    have hinternal := rowLength_internal_ge_two_of_activelyTrimmed
      layer view lower hpositive hactive (by omega) (by omega)
    have hcolumns := congrArg (fun word => targetLayer.coordinate word 1) hpermuted
    have htargetLength : 2 ≤ targetLayer.rowLength .view012 lower := by
      simpa [targetLayer] using hinternal
    have htargetBounds : targetLayer.rowLower .view012 ≤ lower ∧
        lower ≤ targetLayer.rowUpper .view012 := by
      simp [targetLayer, hbounds]
      omega
    simp only [coordinate_rowLowerEndpoint_one,
      coordinate_rowUpperEndpoint_one] at hcolumns
    simp [rowLength, htargetBounds, hcolumns] at htargetLength
  have hlength := reflection_length_le_of_injective_into
      source layer.vertices realize (by
        simp only [source, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro first _ second _ hequal
          exact Sum.inl.inj hequal
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro first _ second _ hequal
          have := Sum.inr.inj hequal
          omega
        · simp) (by
        intro first hfirst second hsecond hequal
        have hpermuted := congrArg view.permuteWord hequal
        cases first with
        | inl first =>
            cases second with
            | inl second =>
                have hfirstLength :
                    (targetLayer.rowLowerEndpoint first).length = 3 := by
                  simp [rowLowerEndpoint]
                have hsecondLength :
                    (targetLayer.rowLowerEndpoint second).length = 3 := by
                  simp [rowLowerEndpoint]
                rw [view.permuteWord_restoreWord _ hfirstLength,
                  view.permuteWord_restoreWord _ hsecondLength] at hpermuted
                have hrows := congrArg (fun word => targetLayer.coordinate word 0)
                  hpermuted
                simpa using hrows
            | inr second =>
                exact False.elim
                  (hlowerNeUpper first second hfirst hsecond hequal)
        | inr first =>
            cases second with
            | inl second =>
                exact False.elim
                  (hlowerNeUpper second first hsecond hfirst hequal.symm)
            | inr second =>
                have hfirstLength :
                    (targetLayer.rowUpperEndpoint first).length = 3 := by
                  simp [rowUpperEndpoint]
                have hsecondLength :
                    (targetLayer.rowUpperEndpoint second).length = 3 := by
                  simp [rowUpperEndpoint]
                rw [view.permuteWord_restoreWord _ hfirstLength,
                  view.permuteWord_restoreWord _ hsecondLength] at hpermuted
                have hrows := congrArg (fun word => targetLayer.coordinate word 0)
                  hpermuted
                simpa using hrows) (by
        intro item hitem
        cases item with
        | inl row =>
            apply isVertex_restoreWord layer view _ hdimension
            apply rowLowerEndpoint_isVertex targetLayer row (by simp [targetLayer])
            · simpa [targetLayer, hbounds.1]
            · simp [source] at hitem
              simpa [targetLayer, hbounds.2] using (show row ≤ cap by omega)
        | inr row =>
            apply isVertex_restoreWord layer view _ hdimension
            apply rowUpperEndpoint_isVertex targetLayer row (by simp [targetLayer])
            · simp [source] at hitem
              simpa [targetLayer, hbounds.1] using (show 0 ≤ row by omega)
            · simp [source] at hitem
              simpa [targetLayer, hbounds.2] using (show row ≤ cap by omega))
  simp [source] at hlength
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- The bounded interval split covers the one shared presentation only.
/-- Symbolic completeness of the printed 64-row carrier.  The capacities and
rank are split only after positivity, active trimming, and the order bound
have been established for the one shared presentation. -/
theorem SmallActivePresentation.mem_eligibleSmallActivePresentations
    (presentation : SmallActivePresentation)
    (hpositive : presentation.layer.PositiveCapacities)
    (_hproper : presentation.layer.ProperRank)
    (hactive : presentation.layer.IsActivelyTrimmed)
    (horder : presentation.layer.vertices.length ≤ 10) :
    presentation ∈ eligibleSmallActivePresentations := by
  have htwice0 := twice_capacity_le_vertices_length_of_activelyTrimmed
    presentation.layer .view012 hpositive hactive
  have htwice1 := twice_capacity_le_vertices_length_of_activelyTrimmed
    presentation.layer .view102 hpositive hactive
  have htwice2 := twice_capacity_le_vertices_length_of_activelyTrimmed
    presentation.layer .view201 hpositive hactive
  have hbound0 : presentation.capacity0.val ≤ 5 := by
    have htwice : 2 * presentation.capacity0.val ≤ 10 := by
      simpa [SmallActivePresentation.layer, capacity,
        OrderedPlanarView.rowCoordinate] using (show
          2 * presentation.layer.capacity OrderedPlanarView.view012.rowCoordinate ≤ 10 by
            omega)
    omega
  have hbound1 : presentation.capacity1.val ≤ 5 := by
    have htwice : 2 * presentation.capacity1.val ≤ 10 := by
      simpa [SmallActivePresentation.layer, capacity,
        OrderedPlanarView.rowCoordinate] using (show
          2 * presentation.layer.capacity OrderedPlanarView.view102.rowCoordinate ≤ 10 by
            omega)
    omega
  have hbound2 : presentation.capacity2.val ≤ 5 := by
    have htwice : 2 * presentation.capacity2.val ≤ 10 := by
      simpa [SmallActivePresentation.layer, capacity,
        OrderedPlanarView.rowCoordinate] using (show
          2 * presentation.layer.capacity OrderedPlanarView.view201.rowCoordinate ≤ 10 by
            omega)
    omega
  rcases presentation with
    ⟨⟨capacity0, hcapacity0⟩, ⟨capacity1, hcapacity1⟩,
      ⟨capacity2, hcapacity2⟩, ⟨rank, hrank⟩⟩
  change ({ capacities := [capacity0, capacity1, capacity2], rank := rank } :
      BoundedCompositionLayer).vertices.length ≤ 10 at horder
  have hp0 := hpositive ⟨0, by simp [SmallActivePresentation.layer, dimension]⟩
  have hp1 := hpositive ⟨1, by simp [SmallActivePresentation.layer, dimension]⟩
  have hp2 := hpositive ⟨2, by simp [SmallActivePresentation.layer, dimension]⟩
  simp [SmallActivePresentation.layer, capacity] at hp0 hp1 hp2
  simp [SmallActivePresentation.layer, IsActivelyTrimmed, dimension,
    rowLower, rowUpper, capacity, totalCapacity,
    OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hactive
  simp [SmallActivePresentation.layer] at hbound0 hbound1 hbound2
  have hrankBound : rank ≤ 10 := by omega
  interval_cases capacity0 <;> interval_cases capacity1 <;>
    interval_cases capacity2 <;> interval_cases rank
  all_goals try omega
  all_goals norm_num [eligibleSmallActivePresentations, smallPresentation]
  all_goals revert horder; decide

theorem corridorCandidateB_eq_true_of_corridor
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hcorridor : layer.Corridor left right) :
    layer.corridorCandidateB left right = true := by
  rcases hcorridor with
    ⟨hdimension, hleft, hright, hne, view, hview, hrow,
      hlower, hupper, hlength, _⟩
  simp only [corridorCandidateB, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true]
  refine ⟨⟨⟨⟨hdimension, hleft⟩, hright⟩, hne⟩, view, hview, ?_⟩
  exact ⟨⟨⟨hrow, hlower⟩, hupper⟩, hlength⟩

theorem ecsCandidateB_eq_true_of_eq_or_badStar
    (layer : BoundedCompositionLayer) (terminal interface : Vertex)
    (hrejected : terminal = interface ∨ layer.BadStar terminal interface) :
    layer.ecsCandidateB terminal interface = true := by
  rcases hrejected with hequal | hbad
  · simp [ecsCandidateB, hequal]
  · rcases hbad with hcorridor | hsmall
    · simp [ecsCandidateB,
        corridorCandidateB_eq_true_of_corridor layer terminal interface hcorridor]
    · simp [ecsCandidateB, smallFactorStarB_eq_true_iff, hsmall]

/-- Soundness extraction from the one-presentation Boolean certificate. -/
theorem close_extreme_rejections_of_smallActivePresentation
    (presentation : SmallActivePresentation)
    (hpositive : presentation.layer.PositiveCapacities)
    (hproper : presentation.layer.ProperRank)
    (hactive : presentation.layer.IsActivelyTrimmed)
    (horder : presentation.layer.vertices.length ≤ 10)
    (terminal first second : Vertex)
    (hterminal : presentation.layer.IsVertex terminal)
    (hfirst : presentation.layer.IsVertex first)
    (hsecond : presentation.layer.IsVertex second)
    (hextreme :
      (presentation.layer.coordinate first 0 = 0 ∧
          presentation.layer.coordinate second 0 = 0) ∨
        (presentation.layer.coordinate first 0 = presentation.layer.capacity 0 ∧
          presentation.layer.coordinate second 0 = presentation.layer.capacity 0))
    (hfirstRejected : terminal = first ∨
      presentation.layer.BadStar terminal first)
    (hsecondRejected : terminal = second ∨
      presentation.layer.BadStar terminal second) :
    presentation.layer.coordinate first 1 ≤
        presentation.layer.coordinate second 1 + 1 ∧
      presentation.layer.coordinate second 1 ≤
        presentation.layer.coordinate first 1 + 1 := by
  have hp0 := hpositive ⟨0, by simp [SmallActivePresentation.layer, dimension]⟩
  have hp1 := hpositive ⟨1, by simp [SmallActivePresentation.layer, dimension]⟩
  have hp2 := hpositive ⟨2, by simp [SmallActivePresentation.layer, dimension]⟩
  simp [SmallActivePresentation.layer, capacity] at hp0 hp1 hp2
  have hproper' : 0 < presentation.rank.val ∧
      presentation.rank.val < presentation.capacity0.val +
        presentation.capacity1.val + presentation.capacity2.val := by
    simp [ProperRank, totalCapacity, SmallActivePresentation.layer] at hproper
    omega
  have heligible :
      (decide (0 < presentation.capacity0.val) &&
        decide (0 < presentation.capacity1.val) &&
        decide (0 < presentation.capacity2.val) &&
        decide (0 < presentation.rank.val ∧
          presentation.rank.val < presentation.capacity0.val +
            presentation.capacity1.val + presentation.capacity2.val) &&
        decide presentation.layer.IsActivelyTrimmed &&
        decide (presentation.layer.vertices.length ≤ 10)) = true := by
    simp [hp0, hp1, hp2, hproper', hactive, horder]
  have hall : ∀ current ∈ eligibleSmallActivePresentations,
      current.hasCloseExtremeRejections = true := by
    simpa [smallActivePresentationReflectionB, List.all_eq_true] using
      smallActivePresentationReflectionB_eq_true
  have heligibleMem : presentation ∈ eligibleSmallActivePresentations :=
    presentation.mem_eligibleSmallActivePresentations hpositive hproper
      hactive horder
  have hpresentation := hall presentation heligibleMem
  simp only [SmallActivePresentation.hasCloseExtremeRejections] at hpresentation
  rw [if_pos heligible] at hpresentation
  simp only [List.all_eq_true, Bool.and_eq_true] at hpresentation
  have hresult := hpresentation terminal hterminal
  have hfirstB := ecsCandidateB_eq_true_of_eq_or_badStar
    presentation.layer terminal first hfirstRejected
  have hsecondB := ecsCandidateB_eq_true_of_eq_or_badStar
    presentation.layer terminal second hsecondRejected
  change first ∈ presentation.layer.vertices at hfirst
  change second ∈ presentation.layer.vertices at hsecond
  have hzeroResult := hresult.1
  have hmaxResult := hresult.2
  simp only [pairwiseCloseInCoordinateOneB, List.all_eq_true] at hzeroResult hmaxResult
  rcases hextreme with hzero | hmax
  · have hfirstMem : first ∈ presentation.layer.zeroExtremeRejections terminal := by
      rw [zeroExtremeRejections, List.mem_filter]
      exact ⟨hfirst, by simp [hzero.1, hfirstB]⟩
    have hsecondMem : second ∈ presentation.layer.zeroExtremeRejections terminal := by
      rw [zeroExtremeRejections, List.mem_filter]
      exact ⟨hsecond, by simp [hzero.2, hsecondB]⟩
    have hclose := hzeroResult first hfirstMem second hsecondMem
    exact of_decide_eq_true hclose
  · have hfirstMem : first ∈ presentation.layer.maxExtremeRejections terminal := by
      rw [maxExtremeRejections, List.mem_filter]
      exact ⟨hfirst, by simp [hmax.1, hfirstB]⟩
    have hsecondMem : second ∈ presentation.layer.maxExtremeRejections terminal := by
      rw [maxExtremeRejections, List.mem_filter]
      exact ⟨hsecond, by simp [hmax.2, hsecondB]⟩
    have hclose := hmaxResult first hfirstMem second hsecondMem
    exact of_decide_eq_true hclose

private theorem length_le_of_injective_into
    {α β : Type}
    (source : List α) (target : List β) (map : α → β)
    (hsource : source.Nodup)
    (hinjective : ∀ first ∈ source, ∀ second ∈ source,
      map first = map second → first = second)
    (hinto : ∀ item ∈ source, map item ∈ target) :
    source.length ≤ target.length := by
  classical
  have hmapNodup : (source.map map).Nodup := by
    rw [List.nodup_map_iff_inj_on hsource]
    exact hinjective
  have hsubset : (source.map map).toFinset ⊆ target.toFinset := by
    intro item hitem
    simp only [List.mem_toFinset, List.mem_map] at hitem ⊢
    rcases hitem with ⟨sourceItem, hsourceItem, rfl⟩
    exact hinto sourceItem hsourceItem
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map] at hcard
  exact hcard.trans (List.toFinset_card_le target)

/-- A row profile is not extra witness data: it is precisely another finite
enumeration of the vertices of its layer. -/
theorem vertices_length_eq_profileVertices_length
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    layer.vertices.length = (profileVertices (layer.rowProfile view)).length := by
  classical
  have hmapNodup :
      (layer.vertices.map (layer.rowPosition view)).Nodup := by
    rw [List.nodup_map_iff_inj_on layer.vertices_nodup]
    intro first hfirst second hsecond hequal
    exact rowPosition_injective_on_vertices layer view first second hdimension
      hfirst hsecond hequal
  have hsets :
      (layer.vertices.map (layer.rowPosition view)).toFinset =
        (profileVertices (layer.rowProfile view)).toFinset := by
    ext position
    constructor
    · simp only [List.mem_toFinset, List.mem_map]
      rintro ⟨word, hword, rfl⟩
      exact rowPosition_mem_profileVertices layer view word hdimension hword
    · simp only [List.mem_toFinset, List.mem_map]
      intro hposition
      obtain ⟨word, hword, hequal⟩ :=
        exists_vertex_at_rowPosition layer view position hdimension hposition
      exact ⟨word, hword, hequal⟩
  calc
    layer.vertices.length =
        (layer.vertices.map (layer.rowPosition view)).length := by simp
    _ = (layer.vertices.map (layer.rowPosition view)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hmapNodup]
    _ = (profileVertices (layer.rowProfile view)).toFinset.card := by rw [hsets]
    _ = (profileVertices (layer.rowProfile view)).length := by
      rw [List.toFinset_card_of_nodup (profileVertices_nodup _)]

/-- Every SmallFactor* witness forces the whole layer to have order at most
ten.  Only this one witness is opened; no second literal/view is expanded. -/
theorem vertices_length_le_ten_of_smallFactorStar
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsmall : layer.SmallFactorStar left right) :
    layer.vertices.length ≤ 10 := by
  rcases hsmall with ⟨hdimension, _, _, _, _, view, _, literal,
    hliteral, hprofile, _⟩
  rw [vertices_length_eq_profileVertices_length layer view hdimension,
    hprofile]
  simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil,
    or_false] at hliteral
  rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals decide

/-- If one coordinate is fully active, its capacity is strictly smaller than
the layer order. -/
theorem capacity_lt_vertices_length_of_active_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view = 0)
    (hupper : layer.rowUpper view = layer.capacity view.rowCoordinate) :
    layer.capacity view.rowCoordinate < layer.vertices.length := by
  let source := List.range (layer.capacity view.rowCoordinate + 1)
  let targetLayer := layer.permute view
  let realize := fun row =>
    view.restoreWord (targetLayer.rowLowerEndpoint row)
  have hlength := length_le_of_injective_into source layer.vertices realize
      (List.nodup_range) (by
        intro first hfirst second hsecond hequal
        have hfirstBound := List.mem_range.mp hfirst
        have hsecondBound := List.mem_range.mp hsecond
        have hpermuted := congrArg view.permuteWord hequal
        have hfirstLength : (targetLayer.rowLowerEndpoint first).length = 3 := by
          simp [rowLowerEndpoint]
        have hsecondLength : (targetLayer.rowLowerEndpoint second).length = 3 := by
          simp [rowLowerEndpoint]
        rw [view.permuteWord_restoreWord _ hfirstLength,
          view.permuteWord_restoreWord _ hsecondLength] at hpermuted
        have hrows := congrArg (fun word => targetLayer.coordinate word 0) hpermuted
        simpa using hrows) (by
        intro row hrow
        have hrowBound := List.mem_range.mp hrow
        apply isVertex_restoreWord layer view _ hdimension
        apply rowLowerEndpoint_isVertex targetLayer row (by simp [targetLayer])
        · simpa [targetLayer, hlower]
        · simpa [targetLayer, hupper] using (show row ≤
            layer.capacity view.rowCoordinate by omega))
  simpa [source] using hlength

/-! ## Individual obstruction transport into the common presentation -/

/-- The simultaneous lower trim transports `SmallFactorStar` itself, not
merely the `BadStar` union. -/
theorem smallFactorStar_trimPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.trimPlanar.SmallFactorStar (layer.trimPlanarWord left)
        (layer.trimPlanarWord right) ↔
      layer.SmallFactorStar left right := by
  let layer0 := layer.trimCoordinate 0
  let left0 := layer.trimCoordinateWord 0 left
  let right0 := layer.trimCoordinateWord 0 right
  let layer1 := layer0.trimCoordinate 1
  let left1 := layer0.trimCoordinateWord 1 left0
  let right1 := layer0.trimCoordinateWord 1 right0
  have hp0 := trimCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hl0 := isVertex_trimCoordinateWord layer 0 left hdimension (by omega) hleft
  have hh0 := isVertex_trimCoordinateWord layer 0 right hdimension (by omega) hright
  have hp1 := trimCoordinate_positiveCapacities layer0 1 hp0 hr0 hd0 (by omega)
  have hr1 := trimCoordinate_properRank layer0 1 hp0 hr0 hd0 (by omega)
  have hd1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hd0
  have hl1 := isVertex_trimCoordinateWord layer0 1 left0 hd0 (by omega) hl0
  have hh1 := isVertex_trimCoordinateWord layer0 1 right0 hd0 (by omega) hh0
  change (layer1.trimCoordinate 2).SmallFactorStar
      (layer1.trimCoordinateWord 2 left1)
      (layer1.trimCoordinateWord 2 right1) ↔ layer.SmallFactorStar left right
  rw [smallFactorStar_trimCoordinateWord_iff layer1 2 left1 right1 hp1 hr1
      hd1 (by omega) hl1 hh1]
  rw [smallFactorStar_trimCoordinateWord_iff layer0 1 left0 right0 hp0 hr0
      hd0 (by omega) hl0 hh0]
  exact smallFactorStar_trimCoordinateWord_iff layer 0 left right hpositive
    hproper hdimension (by omega) hleft hright

/-- One upper-slack clipping step transports `SmallFactorStar` itself. -/
theorem smallFactorStar_clipCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.clipCoordinate coordinate).SmallFactorStar
        (layer.clipCoordinateWord coordinate left)
        (layer.clipCoordinateWord coordinate right) ↔
      layer.SmallFactorStar left right := by
  let complement := layer.globalComplement
  let leftComplement := layer.complementWord left
  let rightComplement := layer.complementWord right
  let trimmed := complement.trimCoordinate coordinate
  let leftTrimmed := complement.trimCoordinateWord coordinate leftComplement
  let rightTrimmed := complement.trimCoordinateWord coordinate rightComplement
  have hlc : complement.IsVertex leftComplement :=
    isVertex_complementWord layer left hdimension hleft
  have hrc : complement.IsVertex rightComplement :=
    isVertex_complementWord layer right hdimension hright
  have hpc : complement.PositiveCapacities :=
    globalComplement_positiveCapacities layer hpositive
  have hprc : complement.ProperRank := globalComplement_properRank layer hproper
  have hdc : complement.dimension = 3 := by simpa [complement]
  have hlt : trimmed.IsVertex leftTrimmed :=
    isVertex_trimCoordinateWord complement coordinate leftComplement hdc
      hcoordinate hlc
  have hrt : trimmed.IsVertex rightTrimmed :=
    isVertex_trimCoordinateWord complement coordinate rightComplement hdc
      hcoordinate hrc
  have hdt : trimmed.dimension = 3 := by
    simpa [trimmed, trimCoordinate_dimension] using hdc
  simp only [clipCoordinate, clipCoordinateWord]
  change trimmed.globalComplement.SmallFactorStar
      (trimmed.complementWord leftTrimmed)
      (trimmed.complementWord rightTrimmed) ↔ layer.SmallFactorStar left right
  rw [smallFactorStar_complementWord_iff trimmed leftTrimmed rightTrimmed
      hdt hlt hrt]
  rw [smallFactorStar_trimCoordinateWord_iff complement coordinate
      leftComplement rightComplement hpc hprc hdc hcoordinate hlc hrc]
  exact smallFactorStar_complementWord_iff layer left right hdimension hleft hright

/-- The simultaneous upper clip transports `SmallFactorStar` itself. -/
theorem smallFactorStar_clipPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.clipPlanar.SmallFactorStar (layer.clipPlanarWord left)
        (layer.clipPlanarWord right) ↔
      layer.SmallFactorStar left right := by
  let layer0 := layer.clipCoordinate 0
  let left0 := layer.clipCoordinateWord 0 left
  let right0 := layer.clipCoordinateWord 0 right
  let layer1 := layer0.clipCoordinate 1
  let left1 := layer0.clipCoordinateWord 1 left0
  let right1 := layer0.clipCoordinateWord 1 right0
  have hp0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := clipCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : layer0.dimension = 3 := by simpa [layer0] using hdimension
  have hl0 := isVertex_clipCoordinateWord layer 0 left hdimension (by omega) hleft
  have hh0 := isVertex_clipCoordinateWord layer 0 right hdimension (by omega) hright
  have hp1 := clipCoordinate_positiveCapacities layer0 1 hp0 hr0 hd0 (by omega)
  have hr1 := clipCoordinate_properRank layer0 1 hp0 hr0 hd0 (by omega)
  have hd1 : layer1.dimension = 3 := by simpa [layer1] using hd0
  have hl1 := isVertex_clipCoordinateWord layer0 1 left0 hd0 (by omega) hl0
  have hh1 := isVertex_clipCoordinateWord layer0 1 right0 hd0 (by omega) hh0
  simp only [clipPlanar, clipPlanarWord]
  change (layer1.clipCoordinate 2).SmallFactorStar
      (layer1.clipCoordinateWord 2 left1)
      (layer1.clipCoordinateWord 2 right1) ↔ layer.SmallFactorStar left right
  rw [smallFactorStar_clipCoordinateWord_iff layer1 2 left1 right1 hp1 hr1
      hd1 (by omega) hl1 hh1]
  rw [smallFactorStar_clipCoordinateWord_iff layer0 1 left0 right0 hp0 hr0
      hd0 (by omega) hl0 hh0]
  exact smallFactorStar_clipCoordinateWord_iff layer 0 left right hpositive
    hproper hdimension (by omega) hleft hright

/-- Every individual SmallFactor* witness lands in the same canonical active
normalization determined by the parent capacities and rank. -/
theorem smallFactorStar_normalizePlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.normalizePlanar.SmallFactorStar (layer.normalizePlanarWord left)
        (layer.normalizePlanarWord right) ↔
      layer.SmallFactorStar left right := by
  have hpTrim : layer.trimPlanar.PositiveCapacities := by
    apply trimCoordinate_positiveCapacities
      ((layer.trimCoordinate 0).trimCoordinate 1) 2
    · apply trimCoordinate_positiveCapacities (layer.trimCoordinate 0) 1
      · exact trimCoordinate_positiveCapacities layer 0 hpositive hproper
          hdimension (by omega)
      · exact trimCoordinate_properRank layer 0 hpositive hproper hdimension
          (by omega)
      · simpa [trimCoordinate_dimension] using hdimension
      · omega
    · apply trimCoordinate_properRank (layer.trimCoordinate 0) 1
      · exact trimCoordinate_positiveCapacities layer 0 hpositive hproper
          hdimension (by omega)
      · exact trimCoordinate_properRank layer 0 hpositive hproper hdimension
          (by omega)
      · simpa [trimCoordinate_dimension] using hdimension
      · omega
    · simpa [trimCoordinate_dimension] using hdimension
    · omega
  have hrTrim : layer.trimPlanar.ProperRank := by
    apply trimCoordinate_properRank
      ((layer.trimCoordinate 0).trimCoordinate 1) 2
    · apply trimCoordinate_positiveCapacities (layer.trimCoordinate 0) 1
      · exact trimCoordinate_positiveCapacities layer 0 hpositive hproper
          hdimension (by omega)
      · exact trimCoordinate_properRank layer 0 hpositive hproper hdimension
          (by omega)
      · simpa [trimCoordinate_dimension] using hdimension
      · omega
    · apply trimCoordinate_properRank (layer.trimCoordinate 0) 1
      · exact trimCoordinate_positiveCapacities layer 0 hpositive hproper
          hdimension (by omega)
      · exact trimCoordinate_properRank layer 0 hpositive hproper hdimension
          (by omega)
      · simpa [trimCoordinate_dimension] using hdimension
      · omega
    · simpa [trimCoordinate_dimension] using hdimension
    · omega
  have hdTrim : layer.trimPlanar.dimension = 3 := by
    simpa [trimPlanar, trimCoordinate_dimension] using hdimension
  have hlTrim := isVertex_trimPlanarWord layer left hdimension hleft
  have hrWordTrim := isVertex_trimPlanarWord layer right hdimension hright
  simp only [normalizePlanar, normalizePlanarWord]
  change layer.trimPlanar.clipPlanar.SmallFactorStar
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord left))
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord right)) ↔
    layer.SmallFactorStar left right
  rw [smallFactorStar_clipPlanarWord_iff layer.trimPlanar
      (layer.trimPlanarWord left) (layer.trimPlanarWord right)
      hpTrim hrTrim hdTrim hlTrim hrWordTrim]
  exact smallFactorStar_trimPlanarWord_iff layer left right hpositive hproper
    hdimension hleft hright

/-! ## Completeness and uniqueness of the shared presentation -/

theorem trimPlanar_positiveCapacities
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.trimPlanar.PositiveCapacities := by
  have hp0 := trimCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : (layer.trimCoordinate 0).dimension = 3 := by
    simpa [trimCoordinate_dimension] using hdimension
  have hp1 := trimCoordinate_positiveCapacities (layer.trimCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hr1 := trimCoordinate_properRank (layer.trimCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hd1 : ((layer.trimCoordinate 0).trimCoordinate 1).dimension = 3 := by
    simpa [trimCoordinate_dimension] using hdimension
  simpa [trimPlanar] using trimCoordinate_positiveCapacities
    ((layer.trimCoordinate 0).trimCoordinate 1) 2 hp1 hr1 hd1 (by omega)

theorem trimPlanar_properRank
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.trimPlanar.ProperRank := by
  have hp0 := trimCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : (layer.trimCoordinate 0).dimension = 3 := by
    simpa [trimCoordinate_dimension] using hdimension
  have hp1 := trimCoordinate_positiveCapacities (layer.trimCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hr1 := trimCoordinate_properRank (layer.trimCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hd1 : ((layer.trimCoordinate 0).trimCoordinate 1).dimension = 3 := by
    simpa [trimCoordinate_dimension] using hdimension
  simpa [trimPlanar] using trimCoordinate_properRank
    ((layer.trimCoordinate 0).trimCoordinate 1) 2 hp1 hr1 hd1 (by omega)

theorem clipPlanar_positiveCapacities
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.clipPlanar.PositiveCapacities := by
  have hp0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := clipCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : (layer.clipCoordinate 0).dimension = 3 := by simpa using hdimension
  have hp1 := clipCoordinate_positiveCapacities (layer.clipCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hr1 := clipCoordinate_properRank (layer.clipCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hd1 : ((layer.clipCoordinate 0).clipCoordinate 1).dimension = 3 := by
    simpa using hdimension
  simpa only [clipPlanar] using clipCoordinate_positiveCapacities
    ((layer.clipCoordinate 0).clipCoordinate 1) 2 hp1 hr1 hd1 (by omega)

theorem clipPlanar_properRank
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.clipPlanar.ProperRank := by
  have hp0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := clipCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : (layer.clipCoordinate 0).dimension = 3 := by simpa using hdimension
  have hp1 := clipCoordinate_positiveCapacities (layer.clipCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hr1 := clipCoordinate_properRank (layer.clipCoordinate 0) 1
    hp0 hr0 hd0 (by omega)
  have hd1 : ((layer.clipCoordinate 0).clipCoordinate 1).dimension = 3 := by
    simpa using hdimension
  simpa only [clipPlanar] using clipCoordinate_properRank
    ((layer.clipCoordinate 0).clipCoordinate 1) 2 hp1 hr1 hd1 (by omega)

theorem normalizePlanar_positiveCapacities
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.normalizePlanar.PositiveCapacities := by
  rw [normalizePlanar]
  exact clipPlanar_positiveCapacities layer.trimPlanar
    (trimPlanar_positiveCapacities layer hpositive hproper hdimension)
    (trimPlanar_properRank layer hpositive hproper hdimension)
    (by simpa [trimPlanar, trimCoordinate_dimension] using hdimension)

theorem normalizePlanar_properRank
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.normalizePlanar.ProperRank := by
  rw [normalizePlanar]
  exact clipPlanar_properRank layer.trimPlanar
    (trimPlanar_positiveCapacities layer hpositive hproper hdimension)
    (trimPlanar_properRank layer hpositive hproper hdimension)
    (by simpa [trimPlanar, trimCoordinate_dimension] using hdimension)

/-- Closed form of the shared active normalization. -/
theorem normalizePlanar_three_reflection (a b c rank : Nat)
    (htotal : rank ≤ a + b + c) :
    let lower0 := rank - (b + c)
    let lower1 := rank - (a + c)
    let lower2 := rank - (a + b)
    let normalizedRank := rank - lower0 - lower1 - lower2
    ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).normalizePlanar =
      { capacities :=
          [min (a - lower0) normalizedRank,
            min (b - lower1) normalizedRank,
            min (c - lower2) normalizedRank],
        rank := normalizedRank } := by
  dsimp
  rw [normalizePlanar, trimPlanar_three _ _ _ _ htotal, clipPlanar_three]
  omega

set_option maxHeartbeats 1000000 in
-- The closed form has finitely many minimum branches in three coordinates.
/-- Full trim followed by upper clipping is genuinely active in every one of
the three displayed coordinates. -/
theorem normalizePlanar_isActivelyTrimmed
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    layer.normalizePlanar.IsActivelyTrimmed := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  have ha := hpositive ⟨0, by simp [dimension]⟩
  have hb := hpositive ⟨1, by simp [dimension]⟩
  have hc := hpositive ⟨2, by simp [dimension]⟩
  simp [capacity] at ha hb hc
  rw [ProperRank] at hproper
  simp [totalCapacity] at hproper
  rw [normalizePlanar_three_reflection a b c rank (by omega)]
  simp only [IsActivelyTrimmed, dimension, rowLower, rowUpper, capacity,
    totalCapacity, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  simp [min_def] at ha hb hc ⊢
  split_ifs <;> omega

/-- A SmallFactor* half of order at most ten has one and only one active
normalized presentation in the finite capacity/rank carrier. -/
theorem exists_unique_smallActivePresentation_of_smallFactorStar
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsmall : layer.SmallFactorStar left right) :
    ∃! presentation : SmallActivePresentation,
      layer.normalizePlanar = presentation.layer := by
  let normalized := layer.normalizePlanar
  have hsmallNormalized : normalized.SmallFactorStar
      (layer.normalizePlanarWord left) (layer.normalizePlanarWord right) :=
    (smallFactorStar_normalizePlanarWord_iff layer left right hpositive hproper
      hdimension hleft hright).2 hsmall
  have horder : normalized.vertices.length ≤ 10 :=
    vertices_length_le_ten_of_smallFactorStar normalized _ _ hsmallNormalized
  have hactive : normalized.IsActivelyTrimmed :=
    normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension
  rcases hactive with ⟨hd, hl0, hu0, hl1, hu1, hl2, hu2⟩
  have hc0 := capacity_lt_vertices_length_of_active_row normalized .view012 hd
    hl0 (by simpa [OrderedPlanarView.rowCoordinate] using hu0)
  have hc1 := capacity_lt_vertices_length_of_active_row normalized .view102 hd
    hl1 (by simpa [OrderedPlanarView.rowCoordinate] using hu1)
  have hc2 := capacity_lt_vertices_length_of_active_row normalized .view201 hd
    hl2 (by simpa [OrderedPlanarView.rowCoordinate] using hu2)
  rcases List.length_eq_three.mp hd with ⟨a, b, c, hcapacities⟩
  have hcapacity0 : normalized.capacity 0 < 10 := by
    simpa [OrderedPlanarView.rowCoordinate] using (show
      normalized.capacity OrderedPlanarView.view012.rowCoordinate < 10 by omega)
  have hcapacity1 : normalized.capacity 1 < 10 := by
    simpa [OrderedPlanarView.rowCoordinate] using (show
      normalized.capacity OrderedPlanarView.view102.rowCoordinate < 10 by omega)
  have hcapacity2 : normalized.capacity 2 < 10 := by
    simpa [OrderedPlanarView.rowCoordinate] using (show
      normalized.capacity OrderedPlanarView.view201.rowCoordinate < 10 by omega)
  have ha : a < 10 := by simpa [capacity, hcapacities] using hcapacity0
  have hb : b < 10 := by simpa [capacity, hcapacities] using hcapacity1
  have hc : c < 10 := by simpa [capacity, hcapacities] using hcapacity2
  have hrank : normalized.rank < 19 := by
    simp [rowLower, totalCapacity, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hl0
    omega
  let presentation : SmallActivePresentation :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨normalized.rank, hrank⟩⟩
  have hpresentation : normalized = presentation.layer := by
    rcases normalized with ⟨normalizedCapacities, normalizedRank⟩
    change normalizedCapacities = [a, b, c] at hcapacities
    simp [presentation, SmallActivePresentation.layer, hcapacities]
  refine ⟨presentation, hpresentation, ?_⟩
  intro other hother
  have hequal : presentation.layer = other.layer := hpresentation.symm.trans hother
  rcases presentation with ⟨p0, p1, p2, pr⟩
  rcases other with ⟨q0, q1, q2, qr⟩
  simp only [SmallActivePresentation.layer,
    BoundedCompositionLayer.mk.injEq] at hequal
  rcases hequal with ⟨hcaps, hr⟩
  simp only [List.cons.injEq] at hcaps
  rcases hcaps with ⟨h0, h1, h2, _⟩
  congr
  all_goals apply Fin.ext
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact hr.symm

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
