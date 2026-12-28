/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarProperCut
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorCrossWitness
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton
import Mathlib.Tactic

/-! # Traversal T2: higher-dimensional and unified assembly

This module contains the conditional assembly above the planar theorem.  The
four-dimensional boundary-avoidance proposition remains an explicit input to
the four-dimensional induction, exactly as in `Boundary.lean`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A graph isomorphism transports a concrete spanning-path ordering. -/
theorem LayerGraphIso.spanningPathOrder
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (left right : Vertex) (order : List Vertex)
    (horder : source.SpanningPathOrder left right order) :
    target.SpanningPathOrder (iso.map left) (iso.map right)
      (order.map iso.map) := by
  rcases horder with
    ⟨hleft, hright, hhead, hlast, hnodup, hconsecutive, hspans⟩
  refine ⟨iso.map_vertex left hleft, iso.map_vertex right hright,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (Option.map iso.map) hhead
  · simpa using congrArg (Option.map iso.map) hlast
  · apply hnodup.map_on
    intro first hfirst second hsecond hequal
    have hfirstVertex := (hspans first).mp hfirst
    have hsecondVertex := (hspans second).mp hsecond
    have := congrArg iso.inv hequal
    simpa [iso.left_inv first hfirstVertex,
      iso.left_inv second hsecondVertex] using this
  · apply listConsecutive_map_t2
    · intro first second hadjacent
      exact (iso.adjacent_iff first second hadjacent.1
        hadjacent.2.1).mpr hadjacent
    · exact hconsecutive
  · intro vertex
    constructor
    · intro hvertex
      rcases List.mem_map.mp hvertex with ⟨original, horiginal, rfl⟩
      exact iso.map_vertex original ((hspans original).mp horiginal)
    · intro hvertex
      apply List.mem_map.mpr
      exact ⟨iso.inv vertex,
        (hspans (iso.inv vertex)).mpr (iso.inv_vertex vertex hvertex),
        iso.right_inv vertex hvertex⟩

/-- A graph isomorphism transports prescribed-endpoint spanning paths. -/
theorem LayerGraphIso.hasSpanningPath
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (left right : Vertex)
    (hpath : source.HasSpanningPath left right) :
    target.HasSpanningPath (iso.map left) (iso.map right) := by
  rcases hpath with ⟨order, horder⟩
  exact ⟨order.map iso.map, iso.spanningPathOrder left right order horder⟩

/-- Delete one displayed coordinate, using `Fin.succAbove` to retain the
relative order of all other coordinates. -/
def deleteCoordinateLayer {n : Nat} (layer : BoundedCompositionLayer)
    (_hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1)) :
    BoundedCompositionLayer where
  capacities := List.ofFn fun index : Fin n =>
    layer.capacity (pivot.succAbove index)
  rank := layer.rank

/-- Delete the same coordinate from a concrete word. -/
def deleteCoordinateWord {n : Nat} (layer : BoundedCompositionLayer)
    (_hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) : Vertex :=
  List.ofFn fun index : Fin n =>
    layer.coordinate word (pivot.succAbove index)

/-- Reinsert a zero at the deleted coordinate. -/
def insertZeroCoordinateWord {n : Nat} (layer : BoundedCompositionLayer)
    (_hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) : Vertex :=
  List.ofFn (Fin.insertNth pivot 0 fun index : Fin n =>
    layer.coordinate word index)

private theorem coordinate_eq_getElem
    (layer : BoundedCompositionLayer) (word : Vertex) (index : Nat)
    (hindex : index < word.length) :
    layer.coordinate word index = word[index] := by
  exact List.getD_eq_getElem word 0 hindex

private theorem capacity_eq_getElem
    (layer : BoundedCompositionLayer) (index : Nat)
    (hindex : index < layer.capacities.length) :
    layer.capacity index = layer.capacities[index] := by
  exact List.getD_eq_getElem layer.capacities 0 hindex

@[simp] theorem coordinate_capacities
    (layer : BoundedCompositionLayer) (index : Nat) :
    layer.coordinate layer.capacities index = layer.capacity index := by
  rfl

@[simp] theorem coordinate_ofFn
    {n : Nat} (layer : BoundedCompositionLayer)
    (entries : Fin n → Nat) (index : Fin n) :
    layer.coordinate (List.ofFn entries) index = entries index := by
  rw [coordinate_eq_getElem layer (List.ofFn entries) index (by simp)]
  simp

@[simp] theorem deleteCoordinateLayer_dimension
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1)) :
    (deleteCoordinateLayer layer hdimension pivot).dimension = n := by
  simp [deleteCoordinateLayer, dimension]

@[simp] theorem deleteCoordinateWord_length
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) :
    (deleteCoordinateWord layer hdimension pivot word).length = n := by
  simp [deleteCoordinateWord]

@[simp] theorem insertZeroCoordinateWord_length
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) :
    (insertZeroCoordinateWord layer hdimension pivot word).length = n + 1 := by
  simp [insertZeroCoordinateWord]

@[simp] theorem coordinate_deleteCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (index : Fin n) :
    (deleteCoordinateLayer layer hdimension pivot).coordinate
        (deleteCoordinateWord layer hdimension pivot word) index =
      layer.coordinate word (pivot.succAbove index) := by
  rw [coordinate_eq_getElem]
  · simp [deleteCoordinateWord]
  · simp [deleteCoordinateWord]

@[simp] theorem coordinate_deleteCoordinateLayer
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (index : Nat) :
    (deleteCoordinateLayer layer hdimension pivot).coordinate word index =
      layer.coordinate word index := by
  rfl

@[simp] theorem capacity_deleteCoordinateLayer
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (index : Fin n) :
    (deleteCoordinateLayer layer hdimension pivot).capacity index =
      layer.capacity (pivot.succAbove index) := by
  rw [capacity_eq_getElem]
  · simp [deleteCoordinateLayer]
  · simp [deleteCoordinateLayer]

@[simp] theorem coordinate_insertZeroCoordinateWord_same
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) :
    layer.coordinate
        (insertZeroCoordinateWord layer hdimension pivot word) pivot = 0 := by
  rw [coordinate_eq_getElem layer
    (insertZeroCoordinateWord layer hdimension pivot word) pivot
    (by
      simpa only [insertZeroCoordinateWord, List.length_ofFn] using
        pivot.isLt)]
  simp only [insertZeroCoordinateWord, List.getElem_ofFn,
    Fin.insertNth_apply_same]

@[simp] theorem coordinate_insertZeroCoordinateWord_succAbove
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (index : Fin n) :
    layer.coordinate
        (insertZeroCoordinateWord layer hdimension pivot word)
        (pivot.succAbove index) =
      layer.coordinate word index := by
  rw [coordinate_eq_getElem layer
    (insertZeroCoordinateWord layer hdimension pivot word)
    (pivot.succAbove index)
    (by
      simpa only [insertZeroCoordinateWord, List.length_ofFn] using
        (pivot.succAbove index).isLt)]
  simp only [insertZeroCoordinateWord, List.getElem_ofFn]
  convert Fin.insertNth_apply_succAbove (α := fun _ => Nat) pivot 0
    (fun index : Fin n => layer.coordinate word index) index using 1

/-- The executable transfer predicate, restated with `Fin` witnesses. -/
theorem unitTransfer_iff_fin
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n) (source target : Vertex) :
    layer.UnitTransfer source target ↔
      ∃ gain loss : Fin n,
        gain ≠ loss ∧
        layer.coordinate target gain =
          layer.coordinate source gain + 1 ∧
        layer.coordinate source loss =
          layer.coordinate target loss + 1 ∧
        ∀ current : Fin n,
          current = gain ∨ current = loss ∨
            layer.coordinate source current =
              layer.coordinate target current := by
  constructor
  · intro htransfer
    simp only [UnitTransfer, unitTransferB, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htransfer
    obtain ⟨gain, hgain, loss, hloss,
      ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
    have hgainBound : gain < n := by
      simpa [hdimension] using hgain
    have hlossBound : loss < n := by
      simpa [hdimension] using hloss
    refine ⟨⟨gain, hgainBound⟩, ⟨loss, hlossBound⟩,
      fun hequal => hne (congrArg Fin.val hequal),
      hgainEq, hlossEq, ?_⟩
    intro current
    have hold := hother current.1 (by simp [hdimension])
    simpa only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, or_assoc]
      using hold
  · rintro ⟨gain, loss, hne, hgainEq, hlossEq, hother⟩
    simp only [UnitTransfer, unitTransferB, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨gain.1, by simp [hdimension], loss.1, by simp [hdimension],
      ⟨⟨?_, hgainEq⟩, hlossEq⟩, ?_⟩
    · exact fun hequal => hne (Fin.ext hequal)
    · intro current hcurrent
      have hcurrentBound : current < n := by
        simpa [hdimension] using hcurrent
      simpa only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
        or_assoc] using
        hother ⟨current, hcurrentBound⟩

/-- Inserting the same zero coordinate in two words preserves and reflects
one-directed unit transfers. -/
theorem unitTransfer_insertZeroCoordinateWord_iff
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (source target : Vertex) :
    layer.UnitTransfer
        (insertZeroCoordinateWord layer hdimension pivot source)
        (insertZeroCoordinateWord layer hdimension pivot target) ↔
      (deleteCoordinateLayer layer hdimension pivot).UnitTransfer
        source target := by
  rw [unitTransfer_iff_fin layer hdimension,
    unitTransfer_iff_fin (deleteCoordinateLayer layer hdimension pivot)
      (deleteCoordinateLayer_dimension layer hdimension pivot)]
  constructor
  · rintro ⟨gain, loss, hne, hgainEq, hlossEq, hother⟩
    have hgainPivot : gain ≠ pivot := by
      intro hequal
      subst gain
      simp at hgainEq
    have hlossPivot : loss ≠ pivot := by
      intro hequal
      subst loss
      simp at hlossEq
    rcases (Fin.eq_self_or_eq_succAbove pivot gain).resolve_left
      hgainPivot with ⟨smallGain, hsmallGain⟩
    rcases (Fin.eq_self_or_eq_succAbove pivot loss).resolve_left
      hlossPivot with ⟨smallLoss, hsmallLoss⟩
    subst gain
    subst loss
    refine ⟨smallGain, smallLoss, ?_, by simpa using hgainEq,
      by simpa using hlossEq, ?_⟩
    · intro hequal
      exact hne (congrArg pivot.succAbove hequal)
    · intro current
      rcases hother (pivot.succAbove current) with
        hgain | hloss | hequal
      · exact Or.inl (Fin.succAbove_right_injective hgain)
      · exact Or.inr (Or.inl (Fin.succAbove_right_injective hloss))
      · exact Or.inr (Or.inr (by simpa using hequal))
  · rintro ⟨gain, loss, hne, hgainEq, hlossEq, hother⟩
    refine ⟨pivot.succAbove gain, pivot.succAbove loss,
      fun hequal => hne (Fin.succAbove_right_injective hequal),
      by simpa using hgainEq, by simpa using hlossEq, ?_⟩
    intro current
    rcases Fin.eq_self_or_eq_succAbove pivot current with
      rfl | ⟨current, rfl⟩
    · exact Or.inr (Or.inr (by simp))
    ·
      rcases hother current with hgain | hloss | hequal
      · exact Or.inl (congrArg pivot.succAbove hgain)
      · exact Or.inr (Or.inl (congrArg pivot.succAbove hloss))
      · exact Or.inr (Or.inr (by simpa using hequal))

/-- The coordinatewise bound supplied by vertex membership, in arbitrary
displayed dimension. -/
theorem coordinate_le_capacity_of_isVertex
    (layer : BoundedCompositionLayer) (word : Vertex)
    (index : Fin layer.dimension) (hword : layer.IsVertex word) :
    layer.coordinate word index ≤ layer.capacity index := by
  have hlength := layer.isVertex_length word hword
  have hbounded := (layer.isVertex_iff_forall₂ word).mp hword |>.1
  have hwordIndex : index.1 < word.length := by omega
  have hcapacityIndex : index.1 < layer.capacities.length := index.2
  have hentry := hbounded.get hwordIndex hcapacityIndex
  rw [coordinate_eq_getElem layer word index hwordIndex,
    capacity_eq_getElem layer index hcapacityIndex]
  exact hentry

theorem coordinate_eq_zero_of_isVertex_of_capacity_eq_zero
    (layer : BoundedCompositionLayer) (word : Vertex)
    (index : Fin layer.dimension) (hword : layer.IsVertex word)
    (hcapacity : layer.capacity index = 0) :
    layer.coordinate word index = 0 := by
  have hbound := coordinate_le_capacity_of_isVertex layer word index hword
  omega

private theorem ofFn_coordinate_eq
    (layer : BoundedCompositionLayer) (word : Vertex) (n : Nat)
    (hlength : word.length = n) :
    List.ofFn (fun index : Fin n => layer.coordinate word index) = word := by
  apply List.ext_getElem
  · simpa using hlength.symm
  · intro index hleft hright
    rw [List.getElem_ofFn,
      coordinate_eq_getElem layer word index (by omega)]

private theorem ofFn_capacity_eq
    (layer : BoundedCompositionLayer) (n : Nat)
    (hdimension : layer.dimension = n) :
    List.ofFn (fun index : Fin n => layer.capacity index) =
      layer.capacities := by
  apply List.ext_getElem
  · simpa [dimension] using hdimension.symm
  · intro index hleft hright
    rw [List.getElem_ofFn,
      capacity_eq_getElem layer index (by omega)]

theorem sum_deleteCoordinateWord_add
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (hlength : word.length = n + 1) :
    (deleteCoordinateWord layer hdimension pivot word).sum +
        layer.coordinate word pivot =
      word.sum := by
  rw [deleteCoordinateWord, List.sum_ofFn]
  have hsum := Fin.sum_univ_succAbove
    (fun index : Fin (n + 1) => layer.coordinate word index) pivot
  calc
    ∑ i, layer.coordinate word ↑(pivot.succAbove i) +
          layer.coordinate word pivot =
        layer.coordinate word pivot +
          ∑ i, layer.coordinate word ↑(pivot.succAbove i) := add_comm _ _
    _ = ∑ i : Fin (n + 1), layer.coordinate word i := hsum.symm
    _ = word.sum := by
      simpa only [List.sum_ofFn] using
        congrArg List.sum
          (ofFn_coordinate_eq layer word (n + 1) hlength)

theorem sum_insertZeroCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (hlength : word.length = n) :
    (insertZeroCoordinateWord layer hdimension pivot word).sum =
      word.sum := by
  rw [insertZeroCoordinateWord, List.sum_ofFn,
    Fin.sum_univ_succAbove _ pivot]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    zero_add]
  rw [← List.sum_ofFn,
    ofFn_coordinate_eq layer word n hlength]

theorem isVertex_deleteCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (word : Vertex) (hword : layer.IsVertex word) :
    (deleteCoordinateLayer layer hdimension pivot).IsVertex
      (deleteCoordinateWord layer hdimension pivot word) := by
  rw [isVertex_iff_forall₂]
  constructor
  · rw [List.forall₂_iff_get]
    constructor
    · simp [deleteCoordinateWord, deleteCoordinateLayer]
    · intro index hwordIndex hcapacityIndex
      let current : Fin n := ⟨index, by
        simpa [deleteCoordinateWord] using hwordIndex⟩
      have hwordLength := layer.isVertex_length word hword
      have hcapacitiesLength :
          layer.capacities.length = n + 1 := by
        simpa [dimension] using hdimension
      have hbound := coordinate_le_capacity_of_isVertex layer word
        ⟨(pivot.succAbove current).1, by
          simpa [hwordLength, hdimension] using
            (pivot.succAbove current).isLt⟩ hword
      simpa only [deleteCoordinateWord, deleteCoordinateLayer,
        List.get_ofFn, Fin.cast_mk] using hbound
  ·
    have hpivotZero :
        layer.coordinate word pivot = 0 := by
      exact coordinate_eq_zero_of_isVertex_of_capacity_eq_zero
        layer word ⟨pivot.1, by omega⟩ hword hcapacity
    have hsum := sum_deleteCoordinateWord_add layer hdimension pivot word
      ((layer.isVertex_length word hword).trans hdimension)
    rw [hpivotZero, add_zero] at hsum
    exact hsum.trans ((layer.isVertex_iff_forall₂ word).mp hword |>.2)

theorem isVertex_insertZeroCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (word : Vertex)
    (hword : (deleteCoordinateLayer layer hdimension pivot).IsVertex word) :
    layer.IsVertex (insertZeroCoordinateWord layer hdimension pivot word) := by
  rw [isVertex_iff_forall₂]
  constructor
  · rw [List.forall₂_iff_get]
    constructor
    · simpa [insertZeroCoordinateWord, dimension] using hdimension.symm
    · intro index hwordIndex hcapacityIndex
      have hdimension' : layer.capacities.length = n + 1 := by
        simpa [dimension] using hdimension
      let current : Fin (n + 1) := ⟨index, by
        rw [← hdimension']
        exact hcapacityIndex⟩
      have hcoordinateBound :
          layer.coordinate
              (insertZeroCoordinateWord layer hdimension pivot word) current ≤
            layer.capacity current := by
        rcases Fin.eq_self_or_eq_succAbove pivot current with
          hequal | ⟨small, hequal⟩
        · simpa only [hequal, coordinate_insertZeroCoordinateWord_same]
            using Nat.zero_le (layer.capacity pivot)
        · have hbound := coordinate_le_capacity_of_isVertex
            (deleteCoordinateLayer layer hdimension pivot) word
            ⟨small.1, by simp⟩ hword
          change
            (deleteCoordinateLayer layer hdimension pivot).coordinate
                word small ≤
              (deleteCoordinateLayer layer hdimension pivot).capacity small
            at hbound
          simpa only [hequal, coordinate_insertZeroCoordinateWord_succAbove,
            coordinate_deleteCoordinateLayer,
            capacity_deleteCoordinateLayer] using hbound
      rw [coordinate_eq_getElem layer
          (insertZeroCoordinateWord layer hdimension pivot word)
          index hwordIndex,
        capacity_eq_getElem layer index hcapacityIndex] at hcoordinateBound
      simpa only [current, List.get_eq_getElem] using hcoordinateBound
  · have hlength :
        word.length = n := by
      simpa using
        (deleteCoordinateLayer layer hdimension pivot).isVertex_length word hword
    rw [sum_insertZeroCoordinateWord layer hdimension pivot word hlength]
    exact (isVertex_iff_forall₂
      (deleteCoordinateLayer layer hdimension pivot) word).mp hword |>.2

theorem insert_deleteCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (word : Vertex) (hword : layer.IsVertex word) :
    insertZeroCoordinateWord layer hdimension pivot
        (deleteCoordinateWord layer hdimension pivot word) =
      word := by
  have hpivotZero : layer.coordinate word pivot = 0 := by
    exact coordinate_eq_zero_of_isVertex_of_capacity_eq_zero
      layer word ⟨pivot.1, by omega⟩ hword hcapacity
  apply List.ext_getElem
  · simpa [hdimension] using
      (layer.isVertex_length word hword).symm
  · intro index hinsert hparent
    rw [← coordinate_eq_getElem layer
        (insertZeroCoordinateWord layer hdimension pivot
          (deleteCoordinateWord layer hdimension pivot word))
        index hinsert,
      ← coordinate_eq_getElem layer word index hparent]
    let current : Fin (n + 1) := ⟨index, by simpa using hinsert⟩
    change
      layer.coordinate
          (insertZeroCoordinateWord layer hdimension pivot
            (deleteCoordinateWord layer hdimension pivot word)) current =
        layer.coordinate word current
    rcases Fin.eq_self_or_eq_succAbove pivot current with
      hequal | ⟨small, hequal⟩
    · simpa only [hequal, coordinate_insertZeroCoordinateWord_same]
        using hpivotZero.symm
    · simpa only [hequal, coordinate_insertZeroCoordinateWord_succAbove,
        coordinate_deleteCoordinateLayer] using
        coordinate_deleteCoordinateWord layer hdimension pivot word small

theorem delete_insertZeroCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (hlength : word.length = n) :
    deleteCoordinateWord layer hdimension pivot
        (insertZeroCoordinateWord layer hdimension pivot word) =
      word := by
  apply List.ext_getElem
  · simpa using hlength.symm
  · intro index hdelete hword
    rw [← coordinate_eq_getElem
        (deleteCoordinateLayer layer hdimension pivot)
        (deleteCoordinateWord layer hdimension pivot
          (insertZeroCoordinateWord layer hdimension pivot word))
        index hdelete,
      ← coordinate_eq_getElem layer word index hword]
    let current : Fin n := ⟨index, by simpa [hlength] using hword⟩
    change
      (deleteCoordinateLayer layer hdimension pivot).coordinate
          (deleteCoordinateWord layer hdimension pivot
            (insertZeroCoordinateWord layer hdimension pivot word)) current =
        layer.coordinate word current
    rw [coordinate_deleteCoordinateWord layer hdimension pivot
        (insertZeroCoordinateWord layer hdimension pivot word) current,
      coordinate_insertZeroCoordinateWord_succAbove layer hdimension pivot
        word current]

theorem deleteCoordinateLayer_positiveCapacities
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hpositiveAway : ∀ index : Fin n,
      0 < layer.capacity (pivot.succAbove index)) :
    (deleteCoordinateLayer layer hdimension pivot).PositiveCapacities := by
  intro index
  let small : Fin n := ⟨index.1, by simpa using index.isLt⟩
  change 0 <
    (deleteCoordinateLayer layer hdimension pivot).capacity small
  simpa using hpositiveAway small

theorem deleteCoordinateLayer_totalCapacity
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0) :
    (deleteCoordinateLayer layer hdimension pivot).totalCapacity =
      layer.totalCapacity := by
  have hlength : layer.capacities.length = n + 1 := by
    simpa [dimension] using hdimension
  have hsum := sum_deleteCoordinateWord_add layer hdimension pivot
    layer.capacities hlength
  change
    (List.ofFn fun index : Fin n =>
      layer.capacity (pivot.succAbove index)).sum +
        layer.capacity pivot =
      layer.capacities.sum at hsum
  rw [hcapacity, add_zero] at hsum
  exact hsum

theorem deleteCoordinateLayer_totalCapacity_add
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1)) :
    (deleteCoordinateLayer layer hdimension pivot).totalCapacity +
        layer.capacity pivot =
      layer.totalCapacity := by
  have hlength : layer.capacities.length = n + 1 := by
    simpa [dimension] using hdimension
  have hsum := sum_deleteCoordinateWord_add layer hdimension pivot
    layer.capacities hlength
  change
    (List.ofFn fun index : Fin n =>
      layer.capacity (pivot.succAbove index)).sum +
        layer.capacity pivot =
      layer.capacities.sum at hsum
  exact hsum

theorem deleteCoordinateLayer_properRank
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (hproper : layer.ProperRank) :
    (deleteCoordinateLayer layer hdimension pivot).ProperRank := by
  rw [ProperRank] at hproper ⊢
  change 0 < layer.rank ∧
    layer.rank < (deleteCoordinateLayer layer hdimension pivot).totalCapacity
  rw [deleteCoordinateLayer_totalCapacity layer hdimension pivot hcapacity]
  exact hproper

/-- Removing a displayed zero-capacity coordinate is a graph isomorphism. -/
def deleteZeroCoordinateGraphIso
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0) :
    LayerGraphIso layer (deleteCoordinateLayer layer hdimension pivot) where
  map := deleteCoordinateWord layer hdimension pivot
  inv := insertZeroCoordinateWord layer hdimension pivot
  map_vertex := fun word hword =>
    isVertex_deleteCoordinateWord layer hdimension pivot hcapacity word hword
  inv_vertex := fun word hword =>
    isVertex_insertZeroCoordinateWord layer hdimension pivot hcapacity word hword
  left_inv := fun word hword =>
    insert_deleteCoordinateWord layer hdimension pivot hcapacity word hword
  right_inv := by
    intro word hword
    exact delete_insertZeroCoordinateWord layer hdimension pivot word
      (by simpa using
        (deleteCoordinateLayer layer hdimension pivot).isVertex_length word hword)
  adjacent_iff := by
    intro left right hleft hright
    have hleftInsert :=
      insert_deleteCoordinateWord layer hdimension pivot hcapacity left hleft
    have hrightInsert :=
      insert_deleteCoordinateWord layer hdimension pivot hcapacity right hright
    constructor
    · intro hadjacent
      refine ⟨hleft, hright, ?_⟩
      rcases hadjacent.2.2 with hforward | hbackward
      · left
        rw [← hleftInsert, ← hrightInsert]
        exact (unitTransfer_insertZeroCoordinateWord_iff layer hdimension
          pivot _ _).mpr hforward
      · right
        rw [← hleftInsert, ← hrightInsert]
        exact (unitTransfer_insertZeroCoordinateWord_iff layer hdimension
          pivot _ _).mpr hbackward
    · intro hadjacent
      have hleftMap :=
        isVertex_deleteCoordinateWord layer hdimension pivot hcapacity left hleft
      have hrightMap :=
        isVertex_deleteCoordinateWord layer hdimension pivot hcapacity right hright
      refine ⟨hleftMap, hrightMap, ?_⟩
      rcases hadjacent.2.2 with hforward | hbackward
      · left
        apply (unitTransfer_insertZeroCoordinateWord_iff layer hdimension
          pivot _ _).mp
        simpa [hleftInsert, hrightInsert] using hforward
      · right
        apply (unitTransfer_insertZeroCoordinateWord_iff layer hdimension
          pivot _ _).mp
        simpa [hleftInsert, hrightInsert] using hbackward

/-- Pull a spanning path back across deletion of a zero coordinate. -/
theorem hasSpanningPath_of_deleteCoordinate
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (left right : Vertex) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right)
    (hpath :
      (deleteCoordinateLayer layer hdimension pivot).HasSpanningPath
        (deleteCoordinateWord layer hdimension pivot left)
        (deleteCoordinateWord layer hdimension pivot right)) :
    layer.HasSpanningPath left right := by
  let iso :=
    deleteZeroCoordinateGraphIso layer hdimension pivot hcapacity
  have hpulled := iso.symm.hasSpanningPath
    (deleteCoordinateWord layer hdimension pivot left)
    (deleteCoordinateWord layer hdimension pivot right) hpath
  change layer.HasSpanningPath
    (insertZeroCoordinateWord layer hdimension pivot
      (deleteCoordinateWord layer hdimension pivot left))
    (insertZeroCoordinateWord layer hdimension pivot
      (deleteCoordinateWord layer hdimension pivot right)) at hpulled
  simpa only [
    insert_deleteCoordinateWord layer hdimension pivot hcapacity left hleft,
    insert_deleteCoordinateWord layer hdimension pivot hcapacity right hright]
    using hpulled

theorem properRank_of_not_isSingleton_of_isVertex
    (layer : BoundedCompositionLayer) (witness : Vertex)
    (hwitness : layer.IsVertex witness) (hnotSingleton : ¬ layer.IsSingleton) :
    layer.ProperRank := by
  have hrankLe : layer.rank ≤ layer.totalCapacity := by
    have hdata := (layer.isVertex_iff_forall₂ witness).mp hwitness
    have hsumLe := forall₂_sum_le hdata.1
    simpa [totalCapacity, hdata.2] using hsumLe
  rw [ProperRank]
  constructor
  · by_contra hnotPositive
    have hrankZero : layer.rank = 0 := by omega
    exact hnotSingleton (layer.isSingleton_of_rank_eq_zero hrankZero)
  · by_contra hnotStrict
    have hrankFull : layer.rank = layer.totalCapacity := by omega
    exact hnotSingleton
      (layer.isSingleton_of_rank_eq_totalCapacity hrankFull)

/-- In dimension four, deleting the sole zero coordinate gives exactly the
effective layer (with the inherited coordinate order). -/
theorem effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (pivot : Fin 4) (hcapacity : layer.capacity pivot = 0)
    (hpositiveAway : ∀ index : Fin 3,
      0 < layer.capacity (pivot.succAbove index)) :
    layer.effectiveLayer =
      deleteCoordinateLayer layer hdimension pivot := by
  rcases List.length_eq_four.mp hdimension with
    ⟨a, b, c, d, hcapacities⟩
  have hzero := hpositiveAway 0
  have hone := hpositiveAway 1
  have htwo := hpositiveAway 2
  fin_cases pivot <;>
    norm_num [Fin.succAbove] at hzero hone htwo <;>
    simp_all [effectiveLayer, deleteCoordinateLayer, capacity, hcapacities,
      Fin.succAbove]

theorem effectiveWord_eq_deleteCoordinateWord_of_dimension_four
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (pivot : Fin 4) (hcapacity : layer.capacity pivot = 0)
    (hpositiveAway : ∀ index : Fin 3,
      0 < layer.capacity (pivot.succAbove index))
    (word : Vertex) (hlength : word.length = 4) :
    layer.effectiveWord word =
      deleteCoordinateWord layer hdimension pivot word := by
  rcases List.length_eq_four.mp hdimension with
    ⟨a, b, c, d, hcapacities⟩
  rcases List.length_eq_four.mp hlength with
    ⟨w, x, y, z, rfl⟩
  have hzero := hpositiveAway 0
  have hone := hpositiveAway 1
  have htwo := hpositiveAway 2
  fin_cases pivot <;>
    norm_num [Fin.succAbove] at hzero hone htwo <;>
    simp_all [effectiveWord, deleteCoordinateWord, eraseZeroCoordinates,
      capacity, hcapacities, BoundedCompositionLayer.coordinate,
      Fin.succAbove]
  all_goals
    simp [Nat.ne_of_gt hzero, Nat.ne_of_gt hone, Nat.ne_of_gt htwo]

/-- Insert an arbitrary value at a deleted coordinate. -/
def insertCoordinateWord {n : Nat} (layer : BoundedCompositionLayer)
    (_hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) : Vertex :=
  List.ofFn (Fin.insertNth pivot value fun index : Fin n =>
    layer.coordinate word index)

@[simp] theorem insertCoordinateWord_length
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) :
    (insertCoordinateWord layer hdimension pivot value word).length = n + 1 := by
  simp [insertCoordinateWord]

@[simp] theorem coordinate_insertCoordinateWord_same
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) :
    layer.coordinate (insertCoordinateWord layer hdimension pivot value word)
      pivot = value := by
  rw [coordinate_eq_getElem layer
    (insertCoordinateWord layer hdimension pivot value word) pivot
    (by
      simpa only [insertCoordinateWord, List.length_ofFn] using
        pivot.isLt)]
  simp only [insertCoordinateWord, List.getElem_ofFn,
    Fin.insertNth_apply_same]

@[simp] theorem coordinate_insertCoordinateWord_succAbove
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) (index : Fin n) :
    layer.coordinate (insertCoordinateWord layer hdimension pivot value word)
        (pivot.succAbove index) =
      layer.coordinate word index := by
  rw [coordinate_eq_getElem layer
    (insertCoordinateWord layer hdimension pivot value word)
    (pivot.succAbove index)
    (by
      simpa only [insertCoordinateWord, List.length_ofFn] using
        (pivot.succAbove index).isLt)]
  simp only [insertCoordinateWord, List.getElem_ofFn]
  convert Fin.insertNth_apply_succAbove (α := fun _ => Nat) pivot value
    (fun index : Fin n => layer.coordinate word index) index using 1

theorem sum_insertCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) (hlength : word.length = n) :
    (insertCoordinateWord layer hdimension pivot value word).sum =
      value + word.sum := by
  rw [insertCoordinateWord, List.sum_ofFn,
    Fin.sum_univ_succAbove _ pivot]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← List.sum_ofFn,
    ofFn_coordinate_eq layer word n hlength]

/-- Add one unit in one coordinate of a fixed-length word. -/
def addOneWord {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (index : Fin n) : Vertex :=
  List.ofFn fun current : Fin n =>
    layer.coordinate word current + if current = index then 1 else 0

/-- Add one unit in each of two distinct coordinates. -/
def addTwoWord {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (first second : Fin n) : Vertex :=
  List.ofFn fun current : Fin n =>
    layer.coordinate word current +
      if current = first ∨ current = second then 1 else 0

@[simp] theorem addOneWord_length
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (index : Fin n) :
    (addOneWord layer word index).length = n := by
  simp [addOneWord]

@[simp] theorem addTwoWord_length
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (first second : Fin n) :
    (addTwoWord layer word first second).length = n := by
  simp [addTwoWord]

@[simp] theorem coordinate_addOneWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (index current : Fin n) :
    layer.coordinate (addOneWord layer word index) current =
      layer.coordinate word current + if current = index then 1 else 0 := by
  simp [BoundedCompositionLayer.coordinate, addOneWord]

@[simp] theorem coordinate_addTwoWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (first second current : Fin n) :
    layer.coordinate (addTwoWord layer word first second) current =
      layer.coordinate word current +
        if current = first ∨ current = second then 1 else 0 := by
  simp [BoundedCompositionLayer.coordinate, addTwoWord]

theorem sum_addOneWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (index : Fin n) (hlength : word.length = n) :
    (addOneWord layer word index).sum = word.sum + 1 := by
  rw [addOneWord, List.sum_ofFn, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← List.sum_ofFn,
    ofFn_coordinate_eq layer word n hlength]

theorem sum_addTwoWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (word : Vertex) (first second : Fin n) (hne : first ≠ second)
    (hlength : word.length = n) :
    (addTwoWord layer word first second).sum = word.sum + 2 := by
  rw [addTwoWord, List.sum_ofFn, Finset.sum_add_distrib]
  have hindicator :
      (∑ current : Fin n,
        if current = first ∨ current = second then 1 else 0) = 2 := by
    classical
    calc
      (∑ current : Fin n,
          if current = first ∨ current = second then 1 else 0) =
          ∑ current : Fin n,
            ((if current = first then 1 else 0) +
              (if current = second then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro current _
        by_cases hfirst : current = first
        · subst current
          simp [hne]
        · by_cases hsecond : current = second
          · subst current
            simp [hne.symm]
          · simp [hfirst, hsecond]
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp
  rw [hindicator, ← List.sum_ofFn,
    ofFn_coordinate_eq layer word n hlength]

/-- Every rank between zero and the total capacity has a bounded word. -/
theorem exists_boundedWord_of_le_sum
    (capacities : List Nat) (rank : Nat) (hrank : rank ≤ capacities.sum) :
    ∃ word : List Nat,
      List.Forall₂ (· ≤ ·) word capacities ∧ word.sum = rank := by
  induction capacities generalizing rank with
  | nil =>
      have hrankZero : rank = 0 := by simpa using hrank
      subst rank
      exact ⟨[], by simp⟩
  | cons capacity capacities ih =>
      by_cases hsmall : rank ≤ capacity
      · let tail := capacities.map fun _ => 0
        refine ⟨rank :: tail, ?_, ?_⟩
        · exact List.Forall₂.cons hsmall (map_zero_forall₂ capacities)
        · simp [tail]
      · have hremainder : rank - capacity ≤ capacities.sum := by
          simp only [List.sum_cons] at hrank
          omega
        rcases ih (rank - capacity) hremainder with
          ⟨tail, htailBound, htailSum⟩
        refine ⟨capacity :: tail, List.Forall₂.cons (le_refl _) htailBound, ?_⟩
        simp only [List.sum_cons, htailSum]
        omega

theorem exists_isVertex_of_rank_le_totalCapacity
    (layer : BoundedCompositionLayer)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    ∃ word : Vertex, layer.IsVertex word := by
  rcases exists_boundedWord_of_le_sum layer.capacities layer.rank
    (by simpa [totalCapacity] using hrank) with
    ⟨word, hbounded, hsum⟩
  exact ⟨word, (layer.isVertex_iff_forall₂ word).2 ⟨hbounded, hsum⟩⟩

/-- Reduce three selected positive capacities by one.  This is the residual
box used in the explicit three-edge incidence matching. -/
def threeReducedLayer {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third : Fin n) (rank : Nat) :
    BoundedCompositionLayer where
  capacities := List.ofFn fun current : Fin n =>
    layer.capacity current -
      if current = first ∨ current = second ∨ current = third then 1 else 0
  rank := rank

@[simp] theorem threeReducedLayer_dimension
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third : Fin n) (rank : Nat) :
    (threeReducedLayer layer hdimension first second third rank).dimension = n := by
  simp [threeReducedLayer, dimension]

@[simp] theorem threeReducedLayer_capacity
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third current : Fin n) (rank : Nat) :
    (threeReducedLayer layer hdimension first second third rank).capacity current =
      layer.capacity current -
        if current = first ∨ current = second ∨ current = third then 1 else 0 := by
  simp [threeReducedLayer, BoundedCompositionLayer.capacity]

private theorem three_indicator_sum
    {n : Nat} (first second third : Fin n)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    (∑ current : Fin n,
      if current = first ∨ current = second ∨ current = third then 1 else 0) = 3 := by
  classical
  calc
    (∑ current : Fin n,
        if current = first ∨ current = second ∨ current = third then 1 else 0) =
        ∑ current : Fin n,
          ((if current = first then 1 else 0) +
            (if current = second then 1 else 0) +
              (if current = third then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro current _
      by_cases hfirst : current = first
      · subst current
        simp [hfirstSecond, hfirstThird]
      · by_cases hsecond : current = second
        · subst current
          simp [hfirstSecond.symm, hsecondThird]
        · by_cases hthird : current = third
          · subst current
            simp [hfirstThird.symm, hsecondThird.symm]
          · simp [hfirst, hsecond, hthird]
    _ = 3 := by
      simp only [Finset.sum_add_distrib]
      simp

theorem threeReducedLayer_totalCapacity_add_three
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third : Fin n)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hfirstPositive : 0 < layer.capacity first)
    (hsecondPositive : 0 < layer.capacity second)
    (hthirdPositive : 0 < layer.capacity third)
    (rank : Nat) :
    (threeReducedLayer layer hdimension first second third rank).totalCapacity + 3 =
      layer.totalCapacity := by
  have hpointwise : ∀ current : Fin n,
      (layer.capacity current -
        if current = first ∨ current = second ∨ current = third then 1 else 0) +
        (if current = first ∨ current = second ∨ current = third then 1 else 0) =
      layer.capacity current := by
    intro current
    split_ifs with hselected
    · rcases hselected with hselected | hselected | hselected
      · subst current; omega
      · subst current; omega
      · subst current; omega
    · simp
  have hsumPointwise :
      (∑ current : Fin n,
        (layer.capacity current -
          if current = first ∨ current = second ∨ current = third then 1 else 0)) +
        (∑ current : Fin n,
          if current = first ∨ current = second ∨ current = third then 1 else 0) =
      ∑ current : Fin n, layer.capacity current := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun current _ => hpointwise current
  rw [three_indicator_sum first second third hfirstSecond hfirstThird
    hsecondThird] at hsumPointwise
  change
    (List.ofFn fun current : Fin n =>
      layer.capacity current -
        if current = first ∨ current = second ∨ current = third then 1 else 0).sum + 3 =
      layer.totalCapacity
  rw [List.sum_ofFn]
  calc
    (∑ current : Fin n,
      (layer.capacity current -
        if current = first ∨ current = second ∨ current = third then 1 else 0)) + 3 =
        ∑ current : Fin n, layer.capacity current := hsumPointwise
    _ = layer.totalCapacity := by
      simpa only [totalCapacity, List.sum_ofFn] using
        congrArg List.sum (ofFn_capacity_eq layer n hdimension)

theorem threeReduced_word_bounds
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third : Fin n) (rank : Nat) (word : Vertex)
    (hword :
      (threeReducedLayer layer hdimension first second third rank).IsVertex word) :
    ∀ current : Fin n,
      layer.coordinate word current ≤
        layer.capacity current -
          if current = first ∨ current = second ∨ current = third then 1 else 0 := by
  intro current
  have hbound := coordinate_le_capacity_of_isVertex
    (threeReducedLayer layer hdimension first second third rank) word
      ⟨current.1, by simp⟩ hword
  change
    layer.coordinate word current ≤
      (threeReducedLayer layer hdimension first second third rank).capacity
        current at hbound
  simpa using hbound

theorem threeReducedWord_forall₂
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third : Fin n) (rank : Nat) (word : Vertex)
    (hword :
      (threeReducedLayer layer hdimension first second third rank).IsVertex word) :
    List.Forall₂ (· ≤ ·) word layer.capacities := by
  rw [List.forall₂_iff_get]
  constructor
  · rw [(threeReducedLayer layer hdimension first second third rank).isVertex_length
      word hword, threeReducedLayer_dimension, ← hdimension]
    rfl
  · intro index hwordIndex hcapacityIndex
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hdimension' : layer.capacities.length = n := by
      simpa [dimension] using hdimension
    let current : Fin n := ⟨index, by
      rw [← hdimension']
      exact hcapacityIndex⟩
    have hbound := threeReduced_word_bounds layer hdimension first second third
      rank word hword current
    have hdesired :
        layer.coordinate word current ≤ layer.capacity current := by
      split_ifs at hbound <;> omega
    rw [← coordinate_eq_getElem layer word index hwordIndex,
      ← capacity_eq_getElem layer index hcapacityIndex]
    simpa only [current] using hdesired

theorem addOneWord_forall₂
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third selected : Fin n)
    (hselected : selected = first ∨ selected = second ∨ selected = third)
    (hfirstPositive : 0 < layer.capacity first)
    (hsecondPositive : 0 < layer.capacity second)
    (hthirdPositive : 0 < layer.capacity third)
    (rank : Nat) (word : Vertex)
    (hword :
      (threeReducedLayer layer hdimension first second third rank).IsVertex word) :
    List.Forall₂ (· ≤ ·) (addOneWord layer word selected) layer.capacities := by
  rw [List.forall₂_iff_get]
  constructor
  · simpa [addOneWord, dimension] using hdimension.symm
  · intro index hwordIndex hcapacityIndex
    rw [List.get_eq_getElem, List.get_eq_getElem]
    let current : Fin n := ⟨index, by
      simpa [addOneWord] using hwordIndex⟩
    have hbound := threeReduced_word_bounds layer hdimension first second third
      rank word hword current
    have hselectedPositive : 0 < layer.capacity selected := by
      rcases hselected with hselected | hselected | hselected
      · simpa [hselected] using hfirstPositive
      · simpa [hselected] using hsecondPositive
      · simpa [hselected] using hthirdPositive
    have hdesired : layer.coordinate word current +
        (if current = selected then 1 else 0) ≤ layer.capacity current := by
      split_ifs with hequal
      · rw [hequal] at hbound ⊢
        simp only [if_pos hselected] at hbound
        omega
      · split_ifs at hbound <;> omega
    rw [← coordinate_eq_getElem layer
        (addOneWord layer word selected) index hwordIndex,
      ← capacity_eq_getElem layer index hcapacityIndex]
    change
      layer.coordinate (addOneWord layer word selected) current ≤
        layer.capacity current
    simpa using hdesired

theorem addTwoWord_forall₂
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n)
    (first second third selectedFirst selectedSecond : Fin n)
    (hselectedFirst :
      selectedFirst = first ∨ selectedFirst = second ∨ selectedFirst = third)
    (hselectedSecond :
      selectedSecond = first ∨ selectedSecond = second ∨ selectedSecond = third)
    (hselectedNe : selectedFirst ≠ selectedSecond)
    (hfirstPositive : 0 < layer.capacity first)
    (hsecondPositive : 0 < layer.capacity second)
    (hthirdPositive : 0 < layer.capacity third)
    (rank : Nat) (word : Vertex)
    (hword :
      (threeReducedLayer layer hdimension first second third rank).IsVertex word) :
    List.Forall₂ (· ≤ ·)
      (addTwoWord layer word selectedFirst selectedSecond) layer.capacities := by
  rw [List.forall₂_iff_get]
  constructor
  · simpa [addTwoWord, dimension] using hdimension.symm
  · intro index hwordIndex hcapacityIndex
    rw [List.get_eq_getElem, List.get_eq_getElem]
    let current : Fin n := ⟨index, by
      simpa [addTwoWord] using hwordIndex⟩
    have hbound := threeReduced_word_bounds layer hdimension first second third
      rank word hword current
    have hfirstSelectedPositive : 0 < layer.capacity selectedFirst := by
      rcases hselectedFirst with hselectedFirst | hselectedFirst | hselectedFirst
      · simpa [hselectedFirst] using hfirstPositive
      · simpa [hselectedFirst] using hsecondPositive
      · simpa [hselectedFirst] using hthirdPositive
    have hsecondSelectedPositive : 0 < layer.capacity selectedSecond := by
      rcases hselectedSecond with hselectedSecond | hselectedSecond | hselectedSecond
      · simpa [hselectedSecond] using hfirstPositive
      · simpa [hselectedSecond] using hsecondPositive
      · simpa [hselectedSecond] using hthirdPositive
    have hdesired : layer.coordinate word current +
        (if current = selectedFirst ∨ current = selectedSecond then 1 else 0) ≤
      layer.capacity current := by
      split_ifs with hequal
      · rcases hequal with hequal | hequal
        · rw [hequal] at hbound ⊢
          simp only [if_pos hselectedFirst] at hbound
          omega
        · rw [hequal] at hbound ⊢
          simp only [if_pos hselectedSecond] at hbound
          omega
      · split_ifs at hbound <;> omega
    rw [← coordinate_eq_getElem layer
        (addTwoWord layer word selectedFirst selectedSecond)
        index hwordIndex,
      ← capacity_eq_getElem layer index hcapacityIndex]
    change
      layer.coordinate
          (addTwoWord layer word selectedFirst selectedSecond) current ≤
        layer.capacity current
    simpa using hdesired

theorem isVertex_insertCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex)
    (hvalue : value ≤ layer.capacity pivot)
    (hbounded : List.Forall₂ (· ≤ ·) word
      (deleteCoordinateLayer layer hdimension pivot).capacities)
    (hsum : value + word.sum = layer.rank) :
    layer.IsVertex (insertCoordinateWord layer hdimension pivot value word) := by
  rw [isVertex_iff_forall₂]
  constructor
  · rw [List.forall₂_iff_get]
    constructor
    · simpa [insertCoordinateWord, dimension] using hdimension.symm
    · intro index hwordIndex hcapacityIndex
      have hdimension' : layer.capacities.length = n + 1 := by
        simpa [dimension] using hdimension
      let current : Fin (n + 1) := ⟨index, by
        rw [← hdimension']
        exact hcapacityIndex⟩
      have hcoordinateBound :
          layer.coordinate
              (insertCoordinateWord layer hdimension pivot value word)
              current ≤
            layer.capacity current := by
        rcases Fin.eq_self_or_eq_succAbove pivot current with
          hequal | ⟨small, hequal⟩
        · simpa only [hequal, coordinate_insertCoordinateWord_same]
            using hvalue
        · have hsmallWord : small.1 < word.length := by
            have := hbounded.length_eq
            simp [deleteCoordinateLayer] at this
            omega
          have hsmallCap :
              small.1 <
                (deleteCoordinateLayer layer hdimension pivot).capacities.length := by
            simp [deleteCoordinateLayer]
          have hentry := hbounded.get hsmallWord hsmallCap
          have hentry' :
              layer.coordinate word small ≤
                layer.capacity (pivot.succAbove small) := by
            rw [coordinate_eq_getElem layer word small hsmallWord]
            rw [List.get_eq_getElem] at hentry
            simpa only [deleteCoordinateLayer, List.get_ofFn, Fin.cast_mk]
              using hentry
          simpa only [hequal, coordinate_insertCoordinateWord_succAbove]
            using hentry'
      rw [coordinate_eq_getElem layer
          (insertCoordinateWord layer hdimension pivot value word)
          index hwordIndex,
        capacity_eq_getElem layer index hcapacityIndex] at hcoordinateBound
      simpa only [current, List.get_eq_getElem] using hcoordinateBound
  · have hlength : word.length = n := by
      have := hbounded.length_eq
      simpa [deleteCoordinateLayer] using this
    simpa [sum_insertCoordinateWord layer hdimension pivot value word hlength]
      using hsum

theorem unitTransfer_insertCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (lower upper : Vertex) (donor : Fin n)
    (hdonor : layer.coordinate lower donor =
      layer.coordinate upper donor + 1)
    (hother : ∀ current : Fin n, current ≠ donor →
      layer.coordinate lower current = layer.coordinate upper current) :
    layer.UnitTransfer
      (insertCoordinateWord layer hdimension pivot value lower)
      (insertCoordinateWord layer hdimension pivot (value + 1) upper) := by
  rw [unitTransfer_iff_fin layer hdimension]
  refine ⟨pivot, pivot.succAbove donor, Fin.ne_succAbove pivot donor,
    by simp, by simpa using hdonor, ?_⟩
  intro current
  rcases Fin.eq_self_or_eq_succAbove pivot current with
    rfl | ⟨current, rfl⟩
  · exact Or.inl rfl
  ·
    by_cases hequal : current = donor
    · exact Or.inr (Or.inl (congrArg pivot.succAbove hequal))
    · exact Or.inr (Or.inr (by simpa using hother current hequal))

/-- Three pairwise-disjoint crossing edges at a nonextreme interface. -/
structure ThreeCrossingEdgeMenu {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) where
  lower0 : Vertex
  upper0 : Vertex
  lower1 : Vertex
  upper1 : Vertex
  lower2 : Vertex
  upper2 : Vertex
  crossing0 : cut.CrossingEdge lower0 upper0
  crossing1 : cut.CrossingEdge lower1 upper1
  crossing2 : cut.CrossingEdge lower2 upper2
  lower01 : lower0 ≠ lower1
  lower02 : lower0 ≠ lower2
  lower12 : lower1 ≠ lower2
  upper01 : upper0 ≠ upper1
  upper02 : upper0 ≠ upper2
  upper12 : upper1 ≠ upper2

noncomputable def exists_threeCrossingEdgeMenu
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1)
    (hpositive : layer.PositiveCapacities)
    (cut : LayerCut layer) (hn : 3 ≤ n)
    (hqLower : 2 ≤ layer.rank - cut.cut)
    (hqUpper :
      layer.rank - cut.cut + 1 ≤
        (deleteCoordinateLayer layer hdimension
          ⟨cut.coordinate, by
            rw [← hdimension]
            exact cut.coordinate_lt_dimension⟩).totalCapacity) :
    ThreeCrossingEdgeMenu cut := by
  let pivot : Fin (n + 1) := ⟨cut.coordinate, by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension⟩
  let residual := deleteCoordinateLayer layer hdimension pivot
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  let third : Fin n := ⟨2, by omega⟩
  have hfirstSecond : first ≠ second := by
    simp [first, second]
  have hfirstThird : first ≠ third := by
    simp [first, third]
  have hsecondThird : second ≠ third := by
    simp [second, third]
  have hresidualDimension : residual.dimension = n := by
    simp [residual]
  have hfirstPositive : 0 < residual.capacity first := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove first).1, by
        rw [hdimension]
        exact (pivot.succAbove first).isLt⟩
  have hsecondPositive : 0 < residual.capacity second := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove second).1, by
        rw [hdimension]
        exact (pivot.succAbove second).isLt⟩
  have hthirdPositive : 0 < residual.capacity third := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove third).1, by
        rw [hdimension]
        exact (pivot.succAbove third).isLt⟩
  let q := layer.rank - cut.cut
  let core := threeReducedLayer residual hresidualDimension
    first second third (q - 2)
  have hcoreTotal :
      core.totalCapacity + 3 = residual.totalCapacity := by
    exact threeReducedLayer_totalCapacity_add_three residual
      hresidualDimension first second third hfirstSecond hfirstThird
      hsecondThird hfirstPositive hsecondPositive hthirdPositive (q - 2)
  have hcoreRank : core.rank ≤ core.totalCapacity := by
    change q - 2 ≤ core.totalCapacity
    have : q + 1 ≤ residual.totalCapacity := by
      simpa [q, residual, pivot] using hqUpper
    omega
  let base := Classical.choose
    (exists_isVertex_of_rank_le_totalCapacity core hcoreRank)
  have hbase : core.IsVertex base :=
    Classical.choose_spec
      (exists_isVertex_of_rank_le_totalCapacity core hcoreRank)
  have hbaseLength : base.length = n := by
    simpa [core] using core.isVertex_length base hbase
  have hbaseSum : base.sum = q - 2 := by
    exact (core.isVertex_iff_forall₂ base).mp hbase |>.2
  let lowerResidual0 := addTwoWord residual base first second
  let upperResidual0 := addOneWord residual base first
  let lowerResidual1 := addTwoWord residual base second third
  let upperResidual1 := addOneWord residual base second
  let lowerResidual2 := addTwoWord residual base third first
  let upperResidual2 := addOneWord residual base third
  have hlowerResidual0Bound :
      List.Forall₂ (· ≤ ·) lowerResidual0 residual.capacities := by
    exact addTwoWord_forall₂ residual hresidualDimension first second third
      first second (Or.inl rfl) (Or.inr (Or.inl rfl)) hfirstSecond
      hfirstPositive hsecondPositive hthirdPositive (q - 2) base
      (by simpa [core] using hbase)
  have hlowerResidual1Bound :
      List.Forall₂ (· ≤ ·) lowerResidual1 residual.capacities := by
    exact addTwoWord_forall₂ residual hresidualDimension first second third
      second third (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      hsecondThird hfirstPositive hsecondPositive hthirdPositive (q - 2)
      base (by simpa [core] using hbase)
  have hlowerResidual2Bound :
      List.Forall₂ (· ≤ ·) lowerResidual2 residual.capacities := by
    exact addTwoWord_forall₂ residual hresidualDimension first second third
      third first (Or.inr (Or.inr rfl)) (Or.inl rfl)
      hfirstThird.symm hfirstPositive hsecondPositive hthirdPositive
      (q - 2) base (by simpa [core] using hbase)
  have hupperResidual0Bound :
      List.Forall₂ (· ≤ ·) upperResidual0 residual.capacities := by
    exact addOneWord_forall₂ residual hresidualDimension first second third
      first (Or.inl rfl) hfirstPositive hsecondPositive hthirdPositive
      (q - 2) base (by simpa [core] using hbase)
  have hupperResidual1Bound :
      List.Forall₂ (· ≤ ·) upperResidual1 residual.capacities := by
    exact addOneWord_forall₂ residual hresidualDimension first second third
      second (Or.inr (Or.inl rfl)) hfirstPositive hsecondPositive
      hthirdPositive (q - 2) base (by simpa [core] using hbase)
  have hupperResidual2Bound :
      List.Forall₂ (· ≤ ·) upperResidual2 residual.capacities := by
    exact addOneWord_forall₂ residual hresidualDimension first second third
      third (Or.inr (Or.inr rfl)) hfirstPositive hsecondPositive
      hthirdPositive (q - 2) base (by simpa [core] using hbase)
  have hlowerResidual0Sum : lowerResidual0.sum = q := by
    change (addTwoWord residual base first second).sum = q
    rw [sum_addTwoWord residual base first second
      hfirstSecond hbaseLength, hbaseSum]
    omega
  have hlowerResidual1Sum : lowerResidual1.sum = q := by
    change (addTwoWord residual base second third).sum = q
    rw [sum_addTwoWord residual base second third
      hsecondThird hbaseLength, hbaseSum]
    omega
  have hlowerResidual2Sum : lowerResidual2.sum = q := by
    change (addTwoWord residual base third first).sum = q
    rw [sum_addTwoWord residual base third first
      hfirstThird.symm hbaseLength, hbaseSum]
    omega
  have hupperResidual0Sum : upperResidual0.sum = q - 1 := by
    change (addOneWord residual base first).sum = q - 1
    rw [sum_addOneWord residual base first hbaseLength,
      hbaseSum]
    omega
  have hupperResidual1Sum : upperResidual1.sum = q - 1 := by
    change (addOneWord residual base second).sum = q - 1
    rw [sum_addOneWord residual base second hbaseLength,
      hbaseSum]
    omega
  have hupperResidual2Sum : upperResidual2.sum = q - 1 := by
    change (addOneWord residual base third).sum = q - 1
    rw [sum_addOneWord residual base third hbaseLength,
      hbaseSum]
    omega
  let lower0 :=
    insertCoordinateWord layer hdimension pivot cut.cut lowerResidual0
  let upper0 :=
    insertCoordinateWord layer hdimension pivot (cut.cut + 1) upperResidual0
  let lower1 :=
    insertCoordinateWord layer hdimension pivot cut.cut lowerResidual1
  let upper1 :=
    insertCoordinateWord layer hdimension pivot (cut.cut + 1) upperResidual1
  let lower2 :=
    insertCoordinateWord layer hdimension pivot cut.cut lowerResidual2
  let upper2 :=
    insertCoordinateWord layer hdimension pivot (cut.cut + 1) upperResidual2
  have hcutLe : cut.cut ≤ layer.capacity pivot := by
    simpa [pivot] using Nat.le_of_lt cut.cut_lt_capacity
  have hcutSuccLe : cut.cut + 1 ≤ layer.capacity pivot := by
    simpa [pivot] using cut.cut_lt_capacity
  have hqIdentity : cut.cut + q = layer.rank := by
    have : cut.cut ≤ layer.rank := by
      have : 2 ≤ q := by simpa [q] using hqLower
      omega
    simp [q, Nat.add_sub_of_le this]
  have hlower0Vertex : layer.IsVertex lower0 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual0 hcutLe hlowerResidual0Bound
    omega
  have hlower1Vertex : layer.IsVertex lower1 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual1 hcutLe hlowerResidual1Bound
    omega
  have hlower2Vertex : layer.IsVertex lower2 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual2 hcutLe hlowerResidual2Bound
    omega
  have hupper0Vertex : layer.IsVertex upper0 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
      upperResidual0 hcutSuccLe hupperResidual0Bound
    omega
  have hupper1Vertex : layer.IsVertex upper1 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
      upperResidual1 hcutSuccLe hupperResidual1Bound
    omega
  have hupper2Vertex : layer.IsVertex upper2 := by
    apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
      upperResidual2 hcutSuccLe hupperResidual2Bound
    omega
  have htransfer0 : layer.UnitTransfer lower0 upper0 := by
    apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual0 upperResidual0 second
    · change residual.coordinate (addTwoWord residual base first second) second =
        residual.coordinate (addOneWord residual base first) second + 1
      simp [hfirstSecond, hfirstSecond.symm]
    · intro current hcurrent
      change residual.coordinate (addTwoWord residual base first second) current =
        residual.coordinate (addOneWord residual base first) current
      simp [hfirstSecond, hfirstSecond.symm, hcurrent]
  have htransfer1 : layer.UnitTransfer lower1 upper1 := by
    apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual1 upperResidual1 third
    · change residual.coordinate (addTwoWord residual base second third) third =
        residual.coordinate (addOneWord residual base second) third + 1
      simp [hsecondThird, hsecondThird.symm]
    · intro current hcurrent
      change residual.coordinate (addTwoWord residual base second third) current =
        residual.coordinate (addOneWord residual base second) current
      simp [hsecondThird, hsecondThird.symm, hcurrent]
  have htransfer2 : layer.UnitTransfer lower2 upper2 := by
    apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
      lowerResidual2 upperResidual2 first
    · change residual.coordinate (addTwoWord residual base third first) first =
        residual.coordinate (addOneWord residual base third) first + 1
      simp [hfirstThird, hfirstThird.symm]
    · intro current hcurrent
      change residual.coordinate (addTwoWord residual base third first) current =
        residual.coordinate (addOneWord residual base third) current
      simp [hfirstThird, hfirstThird.symm, hcurrent]
  have hlower0Coordinate :
      layer.coordinate lower0 cut.coordinate = cut.cut := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot cut.cut lowerResidual0)
        pivot = cut.cut
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      cut.cut lowerResidual0
  have hupper0Coordinate :
      layer.coordinate upper0 cut.coordinate = cut.cut + 1 := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        upperResidual0) pivot = cut.cut + 1
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      (cut.cut + 1) upperResidual0
  have hlower1Coordinate :
      layer.coordinate lower1 cut.coordinate = cut.cut := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot cut.cut lowerResidual1)
        pivot = cut.cut
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      cut.cut lowerResidual1
  have hupper1Coordinate :
      layer.coordinate upper1 cut.coordinate = cut.cut + 1 := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        upperResidual1) pivot = cut.cut + 1
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      (cut.cut + 1) upperResidual1
  have hlower2Coordinate :
      layer.coordinate lower2 cut.coordinate = cut.cut := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot cut.cut lowerResidual2)
        pivot = cut.cut
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      cut.cut lowerResidual2
  have hupper2Coordinate :
      layer.coordinate upper2 cut.coordinate = cut.cut + 1 := by
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        upperResidual2) pivot = cut.cut + 1
    exact coordinate_insertCoordinateWord_same layer hdimension pivot
      (cut.cut + 1) upperResidual2
  refine {
    lower0 := lower0
    upper0 := upper0
    lower1 := lower1
    upper1 := upper1
    lower2 := lower2
    upper2 := upper2
    crossing0 := ⟨⟨hlower0Vertex, hupper0Vertex, Or.inl htransfer0⟩,
      hlower0Coordinate, hupper0Coordinate⟩
    crossing1 := ⟨⟨hlower1Vertex, hupper1Vertex, Or.inl htransfer1⟩,
      hlower1Coordinate, hupper1Coordinate⟩
    crossing2 := ⟨⟨hlower2Vertex, hupper2Vertex, Or.inl htransfer2⟩,
      hlower2Coordinate, hupper2Coordinate⟩
    lower01 := ?_
    lower02 := ?_
    lower12 := ?_
    upper01 := ?_
    upper02 := ?_
    upper12 := ?_
  }
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base first second) =
          insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base second third) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove first)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addTwoWord residual base first second) first =
        residual.coordinate (addTwoWord residual base second third) first
      at this
    simp [hfirstSecond, hfirstSecond.symm, hfirstThird] at this
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base first second) =
          insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base third first) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove second)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addTwoWord residual base first second) second =
        residual.coordinate (addTwoWord residual base third first) second
      at this
    simp [hfirstSecond, hfirstSecond.symm, hsecondThird,
      hsecondThird.symm] at this
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base second third) =
          insertCoordinateWord layer hdimension pivot cut.cut
            (addTwoWord residual base third first) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove second)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addTwoWord residual base second third) second =
        residual.coordinate (addTwoWord residual base third first) second
      at this
    simp [hfirstSecond, hfirstSecond.symm, hsecondThird,
      hsecondThird.symm] at this
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base first) =
          insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base second) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove first)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addOneWord residual base first) first =
        residual.coordinate (addOneWord residual base second) first at this
    simp [hfirstSecond] at this
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base first) =
          insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base third) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove first)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addOneWord residual base first) first =
        residual.coordinate (addOneWord residual base third) first at this
    simp [hfirstThird] at this
  · intro hequal
    have hexplicit :
        insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base second) =
          insertCoordinateWord layer hdimension pivot (cut.cut + 1)
            (addOneWord residual base third) := hequal
    have := congrArg (fun word =>
      layer.coordinate word (pivot.succAbove second)) hexplicit
    simp only [coordinate_insertCoordinateWord_succAbove] at this
    change
      residual.coordinate (addOneWord residual base second) second =
        residual.coordinate (addOneWord residual base third) second at this
    simp [hsecondThird] at this

theorem deleteCoordinateWord_forall₂
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (hword : layer.IsVertex word) :
    List.Forall₂ (· ≤ ·)
      (deleteCoordinateWord layer hdimension pivot word)
      (deleteCoordinateLayer layer hdimension pivot).capacities := by
  rw [List.forall₂_iff_get]
  constructor
  · simp [deleteCoordinateWord, deleteCoordinateLayer]
  · intro index hwordIndex hcapacityIndex
    rw [List.get_eq_getElem, List.get_eq_getElem]
    let current : Fin n := ⟨index, by
      simpa [deleteCoordinateWord] using hwordIndex⟩
    have hwordLength := layer.isVertex_length word hword
    have hcapacitiesLength :
        layer.capacities.length = n + 1 := by
      simpa [dimension] using hdimension
    have hbound := coordinate_le_capacity_of_isVertex layer word
      ⟨(pivot.succAbove current).1, by
        simpa [hwordLength, hdimension] using
          (pivot.succAbove current).isLt⟩ hword
    simpa only [deleteCoordinateWord, deleteCoordinateLayer,
      List.getElem_ofFn, coordinate_deleteCoordinateLayer] using hbound

theorem rank_sub_cut_le_residual_totalCapacity
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1)
    (cut : LayerCut layer) (lowerTerminal : Vertex)
    (hlower : cut.OnLowerSide lowerTerminal) :
    layer.rank - cut.cut ≤
      (deleteCoordinateLayer layer hdimension
        ⟨cut.coordinate, by
          rw [← hdimension]
          exact cut.coordinate_lt_dimension⟩).totalCapacity := by
  let pivot : Fin (n + 1) := ⟨cut.coordinate, by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension⟩
  let residual := deleteCoordinateLayer layer hdimension pivot
  let residualWord :=
    deleteCoordinateWord layer hdimension pivot lowerTerminal
  have hbounded : List.Forall₂ (· ≤ ·)
      residualWord residual.capacities := by
    exact deleteCoordinateWord_forall₂ layer hdimension pivot lowerTerminal
      hlower.1
  have hsumBound := forall₂_sum_le hbounded
  have hsumIdentity := sum_deleteCoordinateWord_add layer hdimension pivot
    lowerTerminal ((layer.isVertex_length lowerTerminal hlower.1).trans
      hdimension)
  change residualWord.sum + layer.coordinate lowerTerminal pivot =
    lowerTerminal.sum at hsumIdentity
  have hrank := (layer.isVertex_iff_forall₂ lowerTerminal).mp hlower.1 |>.2
  change residualWord.sum ≤ residual.totalCapacity at hsumBound
  have hcoordinate := hlower.2
  change layer.coordinate lowerTerminal pivot ≤ cut.cut at hcoordinate
  change layer.rank - cut.cut ≤ residual.totalCapacity
  omega

theorem ThreeCrossingEdgeMenu.exists_avoiding
    {layer : BoundedCompositionLayer} {cut : LayerCut layer}
    (menu : ThreeCrossingEdgeMenu cut)
    (lowerTerminal upperTerminal : Vertex) :
    ∃ lowerInterface upperInterface : Vertex,
      cut.CrossingEdge lowerInterface upperInterface ∧
      lowerInterface ≠ lowerTerminal ∧
      upperInterface ≠ upperTerminal := by
  by_cases hzero :
      menu.lower0 ≠ lowerTerminal ∧ menu.upper0 ≠ upperTerminal
  · exact ⟨menu.lower0, menu.upper0, menu.crossing0, hzero⟩
  by_cases hone :
      menu.lower1 ≠ lowerTerminal ∧ menu.upper1 ≠ upperTerminal
  · exact ⟨menu.lower1, menu.upper1, menu.crossing1, hone⟩
  refine ⟨menu.lower2, menu.upper2, menu.crossing2, ?_, ?_⟩
  · intro hequal
    have hlower0 : menu.lower0 ≠ lowerTerminal := by
      intro hterminal
      apply menu.lower02
      exact hterminal.trans hequal.symm
    have hlower1 : menu.lower1 ≠ lowerTerminal := by
      intro hterminal
      apply menu.lower12
      exact hterminal.trans hequal.symm
    have hupper0 : menu.upper0 = upperTerminal := by
      push_neg at hzero
      exact hzero hlower0
    have hupper1 : menu.upper1 = upperTerminal := by
      push_neg at hone
      exact hone hlower1
    exact menu.upper01 (hupper0.trans hupper1.symm)
  · intro hequal
    have hupper0 : menu.upper0 ≠ upperTerminal := by
      intro hterminal
      apply menu.upper02
      exact hterminal.trans hequal.symm
    have hupper1 : menu.upper1 ≠ upperTerminal := by
      intro hterminal
      apply menu.upper12
      exact hterminal.trans hequal.symm
    have hlower0 : menu.lower0 = lowerTerminal := by
      push_neg at hzero
      by_contra hne
      exact hupper0 (hzero hne)
    have hlower1 : menu.lower1 = lowerTerminal := by
      push_neg at hone
      by_contra hne
      exact hupper1 (hone hne)
    exact menu.lower01 (hlower0.trans hlower1.symm)

theorem exists_separating_coordinate_arbitrary
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ coordinate : Fin layer.dimension,
      layer.coordinate left coordinate ≠
        layer.coordinate right coordinate := by
  by_contra hnone
  push_neg at hnone
  apply hne
  apply List.ext_getElem
  · rw [layer.isVertex_length left hleft,
      layer.isVertex_length right hright]
  · intro index hleftIndex hrightIndex
    let coordinate : Fin layer.dimension := ⟨index, by
      simpa [layer.isVertex_length left hleft] using hleftIndex⟩
    have hequal := hnone coordinate
    rw [← coordinate_eq_getElem layer left index hleftIndex,
      ← coordinate_eq_getElem layer right index hrightIndex]
    simpa only [coordinate] using hequal

theorem exists_oriented_separating_cut_arbitrary
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ lowerTerminal upperTerminal : Vertex,
      ∃ cut : LayerCut layer,
        ((lowerTerminal = left ∧ upperTerminal = right) ∨
          (lowerTerminal = right ∧ upperTerminal = left)) ∧
        cut.cut = layer.coordinate lowerTerminal cut.coordinate ∧
        cut.Separates lowerTerminal upperTerminal := by
  rcases exists_separating_coordinate_arbitrary layer left right hleft hright
    hne with ⟨coordinate, hcoordinate⟩
  rcases lt_or_gt_of_ne hcoordinate with hforward | hbackward
  · have hupperBound :=
      coordinate_le_capacity_of_isVertex layer right coordinate hright
    let cut : LayerCut layer := {
      coordinate := coordinate
      coordinate_lt_dimension := coordinate.2
      cut := layer.coordinate left coordinate
      cut_lt_capacity := hforward.trans_le hupperBound
    }
    exact ⟨left, right, cut, Or.inl ⟨rfl, rfl⟩, rfl,
      ⟨⟨hleft, le_rfl⟩, ⟨hright, hforward⟩⟩⟩
  · have hlowerBound :=
      coordinate_le_capacity_of_isVertex layer left coordinate hleft
    let cut : LayerCut layer := {
      coordinate := coordinate
      coordinate_lt_dimension := coordinate.2
      cut := layer.coordinate right coordinate
      cut_lt_capacity := hbackward.trans_le hlowerBound
    }
    exact ⟨right, left, cut, Or.inr ⟨rfl, rfl⟩, rfl,
      ⟨⟨hright, le_rfl⟩, ⟨hleft, hbackward⟩⟩⟩

theorem exists_extremeCrossingEdge_avoiding
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1)
    (hpositive : layer.PositiveCapacities)
    (cut : LayerCut layer) (hn : 3 ≤ n)
    (lowerTerminal upperTerminal : Vertex)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (hextreme :
      layer.rank - cut.cut = 1 ∨
      layer.rank - cut.cut =
        (deleteCoordinateLayer layer hdimension
          ⟨cut.coordinate, by
            rw [← hdimension]
            exact cut.coordinate_lt_dimension⟩).totalCapacity) :
    ∃ lowerInterface upperInterface : Vertex,
      cut.CrossingEdge lowerInterface upperInterface ∧
      (cut.lowerLayer.IsSingleton ∨ lowerInterface ≠ lowerTerminal) ∧
      (cut.upperLayer.IsSingleton ∨
        cut.translateUpper upperInterface ≠
          cut.translateUpper upperTerminal) := by
  let pivot : Fin (n + 1) := ⟨cut.coordinate, by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension⟩
  let residual := deleteCoordinateLayer layer hdimension pivot
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  let third : Fin n := ⟨2, by omega⟩
  have hfirstSecond : first ≠ second := by simp [first, second]
  have hfirstThird : first ≠ third := by simp [first, third]
  have hsecondThird : second ≠ third := by simp [second, third]
  have hresidualDimension : residual.dimension = n := by simp [residual]
  have hfirstPositive : 0 < residual.capacity first := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove first).1, by
        rw [hdimension]
        exact (pivot.succAbove first).isLt⟩
  have hsecondPositive : 0 < residual.capacity second := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove second).1, by
        rw [hdimension]
        exact (pivot.succAbove second).isLt⟩
  have hthirdPositive : 0 < residual.capacity third := by
    simpa [residual, pivot] using hpositive
      ⟨(pivot.succAbove third).1, by
        rw [hdimension]
        exact (pivot.succAbove third).isLt⟩
  rcases hextreme with hbottom | htop
  · let core := threeReducedLayer residual hresidualDimension
      first second third 0
    rcases exists_isVertex_of_rank_le_totalCapacity core (Nat.zero_le _) with
      ⟨base, hbase⟩
    have hbaseLength : base.length = n := by
      simpa [core] using core.isVertex_length base hbase
    have hbaseSum : base.sum = 0 :=
      (core.isVertex_iff_forall₂ base).mp hbase |>.2
    let lowerResidual0 := addOneWord residual base first
    let lowerResidual1 := addOneWord residual base second
    have hbaseBound : List.Forall₂ (· ≤ ·) base residual.capacities :=
      threeReducedWord_forall₂ residual hresidualDimension first second third
        0 base (by simpa [core] using hbase)
    have hlowerResidual0Bound :
        List.Forall₂ (· ≤ ·) lowerResidual0 residual.capacities :=
      addOneWord_forall₂ residual hresidualDimension first second third first
        (Or.inl rfl) hfirstPositive hsecondPositive hthirdPositive 0 base
        (by simpa [core] using hbase)
    have hlowerResidual1Bound :
        List.Forall₂ (· ≤ ·) lowerResidual1 residual.capacities :=
      addOneWord_forall₂ residual hresidualDimension first second third second
        (Or.inr (Or.inl rfl)) hfirstPositive hsecondPositive hthirdPositive
        0 base (by simpa [core] using hbase)
    have hlowerResidual0Sum : lowerResidual0.sum = 1 := by
      change (addOneWord residual base first).sum = 1
      rw [sum_addOneWord residual base first hbaseLength,
        hbaseSum]
    have hlowerResidual1Sum : lowerResidual1.sum = 1 := by
      change (addOneWord residual base second).sum = 1
      rw [sum_addOneWord residual base second hbaseLength,
        hbaseSum]
    let lower0 :=
      insertCoordinateWord layer hdimension pivot cut.cut lowerResidual0
    let lower1 :=
      insertCoordinateWord layer hdimension pivot cut.cut lowerResidual1
    let upper :=
      insertCoordinateWord layer hdimension pivot (cut.cut + 1) base
    have hcutLe : cut.cut ≤ layer.capacity pivot := by
      simpa [pivot] using Nat.le_of_lt cut.cut_lt_capacity
    have hcutSuccLe : cut.cut + 1 ≤ layer.capacity pivot := by
      simpa [pivot] using cut.cut_lt_capacity
    have hlower0Vertex : layer.IsVertex lower0 := by
      apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
        lowerResidual0 hcutLe hlowerResidual0Bound
      omega
    have hlower1Vertex : layer.IsVertex lower1 := by
      apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
        lowerResidual1 hcutLe hlowerResidual1Bound
      omega
    have hupperVertex : layer.IsVertex upper := by
      apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        base hcutSuccLe hbaseBound
      omega
    have htransfer0 : layer.UnitTransfer lower0 upper := by
      apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
        lowerResidual0 base first
      · change residual.coordinate (addOneWord residual base first) first =
          residual.coordinate base first + 1
        simp
      · intro current hcurrent
        change residual.coordinate (addOneWord residual base first) current =
          residual.coordinate base current
        simp [hcurrent]
    have htransfer1 : layer.UnitTransfer lower1 upper := by
      apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
        lowerResidual1 base second
      · change residual.coordinate (addOneWord residual base second) second =
          residual.coordinate base second + 1
        simp
      · intro current hcurrent
        change residual.coordinate (addOneWord residual base second) current =
          residual.coordinate base current
        simp [hcurrent]
    have hlower0Coordinate :
        layer.coordinate lower0 cut.coordinate = cut.cut := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot cut.cut lowerResidual0)
          pivot = cut.cut
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        cut.cut lowerResidual0
    have hlower1Coordinate :
        layer.coordinate lower1 cut.coordinate = cut.cut := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot cut.cut lowerResidual1)
          pivot = cut.cut
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        cut.cut lowerResidual1
    have hupperCoordinate :
        layer.coordinate upper cut.coordinate = cut.cut + 1 := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot (cut.cut + 1) base)
          pivot = cut.cut + 1
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        (cut.cut + 1) base
    have hcrossing0 : cut.CrossingEdge lower0 upper :=
      ⟨⟨hlower0Vertex, hupperVertex, Or.inl htransfer0⟩,
        hlower0Coordinate, hupperCoordinate⟩
    have hcrossing1 : cut.CrossingEdge lower1 upper :=
      ⟨⟨hlower1Vertex, hupperVertex, Or.inl htransfer1⟩,
        hlower1Coordinate, hupperCoordinate⟩
    have hlowerNe : lower0 ≠ lower1 := by
      intro hequal
      have hexplicit :
          insertCoordinateWord layer hdimension pivot cut.cut
              (addOneWord residual base first) =
            insertCoordinateWord layer hdimension pivot cut.cut
              (addOneWord residual base second) := hequal
      have hcoordinate := congrArg (fun word =>
        layer.coordinate word (pivot.succAbove first)) hexplicit
      simp only [coordinate_insertCoordinateWord_succAbove] at hcoordinate
      change
        residual.coordinate (addOneWord residual base first) first =
          residual.coordinate (addOneWord residual base second) first
        at hcoordinate
      simp [hfirstSecond] at hcoordinate
    have hupperSingleton : cut.upperLayer.IsSingleton := by
      apply cut.upperLayer.isSingleton_of_rank_eq_zero
      change layer.rank - cut.cut - 1 = 0
      omega
    by_cases hchoice : lower0 ≠ lowerTerminal
    · exact ⟨lower0, upper, hcrossing0, Or.inr hchoice,
        Or.inl hupperSingleton⟩
    · have hchoice1 : lower1 ≠ lowerTerminal := by
        intro hequal
        exact hlowerNe ((not_ne_iff.mp hchoice).trans hequal.symm)
      exact ⟨lower1, upper, hcrossing1, Or.inr hchoice1,
        Or.inl hupperSingleton⟩
  · let core := threeReducedLayer residual hresidualDimension
      first second third
        ((threeReducedLayer residual hresidualDimension
          first second third 0).totalCapacity)
    have htopResidual :
        layer.rank - cut.cut = residual.totalCapacity := by
      simpa [residual, pivot] using htop
    have hcoreRank : core.rank = core.totalCapacity := by
      change
        (threeReducedLayer residual hresidualDimension
            first second third 0).totalCapacity =
          (threeReducedLayer residual hresidualDimension
            first second third 0).totalCapacity
      rfl
    rcases exists_isVertex_of_rank_le_totalCapacity core
      (Nat.le_of_eq hcoreRank) with ⟨base, hbase⟩
    have hbaseLength : base.length = n := by
      simpa [core] using core.isVertex_length base hbase
    have hbaseBoundCore :=
      (core.isVertex_iff_forall₂ base).mp hbase |>.1
    have hbaseSumCore :=
      (core.isVertex_iff_forall₂ base).mp hbase |>.2
    have hbaseEq : base = core.capacities :=
      eq_of_forall₂_sum_eq_sum hbaseBoundCore
        (by simpa [totalCapacity] using hbaseSumCore.trans hcoreRank)
    let upperResidual0 := addTwoWord residual base second third
    let upperResidual1 := addTwoWord residual base third first
    have hupperResidual0Bound :
        List.Forall₂ (· ≤ ·) upperResidual0 residual.capacities :=
      addTwoWord_forall₂ residual hresidualDimension first second third
        second third (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        hsecondThird hfirstPositive hsecondPositive hthirdPositive core.rank
        base (by
          change core.IsVertex base
          exact hbase)
    have hupperResidual1Bound :
        List.Forall₂ (· ≤ ·) upperResidual1 residual.capacities :=
      addTwoWord_forall₂ residual hresidualDimension first second third
        third first (Or.inr (Or.inr rfl)) (Or.inl rfl)
        hfirstThird.symm hfirstPositive hsecondPositive hthirdPositive
        core.rank base (by
          change core.IsVertex base
          exact hbase)
    have hcoreTotal :
        core.totalCapacity + 3 = residual.totalCapacity := by
      change
        (threeReducedLayer residual hresidualDimension first second third
          ((threeReducedLayer residual hresidualDimension
            first second third 0).totalCapacity)).totalCapacity + 3 =
          residual.totalCapacity
      exact
        threeReducedLayer_totalCapacity_add_three residual hresidualDimension
          first second third hfirstSecond hfirstThird hsecondThird
          hfirstPositive hsecondPositive hthirdPositive
          ((threeReducedLayer residual hresidualDimension
            first second third 0).totalCapacity)
    have hbaseSum : base.sum = core.totalCapacity := by
      omega
    have hupperResidual0Sum :
        upperResidual0.sum = residual.totalCapacity - 1 := by
      change (addTwoWord residual base second third).sum =
        residual.totalCapacity - 1
      rw [sum_addTwoWord residual base second third
        hsecondThird hbaseLength, hbaseSum]
      omega
    have hupperResidual1Sum :
        upperResidual1.sum = residual.totalCapacity - 1 := by
      change (addTwoWord residual base third first).sum =
        residual.totalCapacity - 1
      rw [sum_addTwoWord residual base third first
        hfirstThird.symm hbaseLength, hbaseSum]
      omega
    let lower :=
      insertCoordinateWord layer hdimension pivot cut.cut residual.capacities
    let upper0 :=
      insertCoordinateWord layer hdimension pivot (cut.cut + 1) upperResidual0
    let upper1 :=
      insertCoordinateWord layer hdimension pivot (cut.cut + 1) upperResidual1
    have hresidualSelfBound :
        List.Forall₂ (· ≤ ·) residual.capacities residual.capacities :=
      List.forall₂_refl residual.capacities
    have hcutLe : cut.cut ≤ layer.capacity pivot := by
      simpa [pivot] using Nat.le_of_lt cut.cut_lt_capacity
    have hcutSuccLe : cut.cut + 1 ≤ layer.capacity pivot := by
      simpa [pivot] using cut.cut_lt_capacity
    have hlowerVertex : layer.IsVertex lower := by
      apply isVertex_insertCoordinateWord layer hdimension pivot cut.cut
        residual.capacities hcutLe hresidualSelfBound
      change cut.cut + residual.totalCapacity = layer.rank
      omega
    have hupper0Vertex : layer.IsVertex upper0 := by
      apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        upperResidual0 hcutSuccLe hupperResidual0Bound
      omega
    have hupper1Vertex : layer.IsVertex upper1 := by
      apply isVertex_insertCoordinateWord layer hdimension pivot (cut.cut + 1)
        upperResidual1 hcutSuccLe hupperResidual1Bound
      omega
    have htransfer0 : layer.UnitTransfer lower upper0 := by
      apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
        residual.capacities upperResidual0 first
      · change residual.coordinate residual.capacities first =
          residual.coordinate (addTwoWord residual base second third) first + 1
        simp [hbaseEq, core, threeReducedLayer,
          hfirstSecond, hfirstThird]
        omega
      · intro current hcurrent
        change residual.coordinate residual.capacities current =
          residual.coordinate (addTwoWord residual base second third) current
        simp [hbaseEq, core, threeReducedLayer,
          hfirstSecond, hfirstThird, hsecondThird, hcurrent]
        by_cases hs : current = second
        · subst current
          simp
          omega
        by_cases ht : current = third
        · subst current
          simp [hs]
          omega
        simp [hs, ht]
    have htransfer1 : layer.UnitTransfer lower upper1 := by
      apply unitTransfer_insertCoordinateWord layer hdimension pivot cut.cut
        residual.capacities upperResidual1 second
      · change residual.coordinate residual.capacities second =
          residual.coordinate (addTwoWord residual base third first) second + 1
        simp [hbaseEq, core, threeReducedLayer,
          hfirstSecond, hfirstSecond.symm, hsecondThird]
        omega
      · intro current hcurrent
        change residual.coordinate residual.capacities current =
          residual.coordinate (addTwoWord residual base third first) current
        simp [hbaseEq, core, threeReducedLayer,
          hfirstSecond, hfirstThird, hsecondThird, hcurrent]
        by_cases hf : current = first
        · subst current
          simp
          omega
        by_cases ht : current = third
        · subst current
          simp [hf]
          omega
        simp [hf, ht]
    have hlowerCoordinate :
        layer.coordinate lower cut.coordinate = cut.cut := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot cut.cut
          residual.capacities) pivot = cut.cut
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        cut.cut residual.capacities
    have hupper0Coordinate :
        layer.coordinate upper0 cut.coordinate = cut.cut + 1 := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot (cut.cut + 1)
          upperResidual0) pivot = cut.cut + 1
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        (cut.cut + 1) upperResidual0
    have hupper1Coordinate :
        layer.coordinate upper1 cut.coordinate = cut.cut + 1 := by
      change layer.coordinate
        (insertCoordinateWord layer hdimension pivot (cut.cut + 1)
          upperResidual1) pivot = cut.cut + 1
      exact coordinate_insertCoordinateWord_same layer hdimension pivot
        (cut.cut + 1) upperResidual1
    have hcrossing0 : cut.CrossingEdge lower upper0 :=
      ⟨⟨hlowerVertex, hupper0Vertex, Or.inl htransfer0⟩,
        hlowerCoordinate, hupper0Coordinate⟩
    have hcrossing1 : cut.CrossingEdge lower upper1 :=
      ⟨⟨hlowerVertex, hupper1Vertex, Or.inl htransfer1⟩,
        hlowerCoordinate, hupper1Coordinate⟩
    have hupperNe : upper0 ≠ upper1 := by
      intro hequal
      have hexplicit :
          insertCoordinateWord layer hdimension pivot (cut.cut + 1)
              (addTwoWord residual base second third) =
            insertCoordinateWord layer hdimension pivot (cut.cut + 1)
              (addTwoWord residual base third first) := hequal
      have hcoordinate := congrArg (fun word =>
        layer.coordinate word (pivot.succAbove first)) hexplicit
      simp only [coordinate_insertCoordinateWord_succAbove] at hcoordinate
      change
        residual.coordinate (addTwoWord residual base second third) first =
          residual.coordinate (addTwoWord residual base third first) first
        at hcoordinate
      simp [hfirstSecond, hfirstThird] at hcoordinate
    have htranslateNe :
        cut.translateUpper upper0 ≠ cut.translateUpper upper1 := by
      intro hequal
      apply hupperNe
      have hu0Side : cut.OnUpperSide upper0 :=
        ⟨hupper0Vertex, by rw [hupper0Coordinate]; omega⟩
      have hu1Side : cut.OnUpperSide upper1 :=
        ⟨hupper1Vertex, by rw [hupper1Coordinate]; omega⟩
      calc
        upper0 = cut.liftUpper (cut.translateUpper upper0) :=
          (cut.liftUpper_translateUpper upper0
            (layer.isVertex_length upper0 hupper0Vertex) hu0Side.2).symm
        _ = cut.liftUpper (cut.translateUpper upper1) := congrArg _ hequal
        _ = upper1 := cut.liftUpper_translateUpper upper1
          (layer.isVertex_length upper1 hupper1Vertex) hu1Side.2
    have hlowerSingleton : cut.lowerLayer.IsSingleton := by
      apply cut.lowerLayer.isSingleton_of_rank_eq_totalCapacity
      rw [cut.lowerLayer_totalCapacity]
      have htotalAdd :=
        deleteCoordinateLayer_totalCapacity_add layer hdimension pivot
      change residual.totalCapacity + layer.capacity cut.coordinate =
        layer.totalCapacity at htotalAdd
      change layer.rank =
        layer.totalCapacity - layer.capacity cut.coordinate + cut.cut
      omega
    by_cases hchoice :
        cut.translateUpper upper0 ≠ cut.translateUpper upperTerminal
    · exact ⟨lower, upper0, hcrossing0, Or.inl hlowerSingleton,
        Or.inr hchoice⟩
    · have hchoice1 :
          cut.translateUpper upper1 ≠
            cut.translateUpper upperTerminal := by
        intro hequal
        exact htranslateNe ((not_ne_iff.mp hchoice).trans hequal.symm)
      exact ⟨lower, upper1, hcrossing1, Or.inl hlowerSingleton,
        Or.inr hchoice1⟩

theorem exists_crossingEdge_avoiding_equalities
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1)
    (hpositive : layer.PositiveCapacities)
    (cut : LayerCut layer) (hn : 3 ≤ n)
    (lowerTerminal upperTerminal : Vertex)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    ∃ lowerInterface upperInterface : Vertex,
      cut.CrossingEdge lowerInterface upperInterface ∧
      (cut.lowerLayer.IsSingleton ∨ lowerInterface ≠ lowerTerminal) ∧
      (cut.upperLayer.IsSingleton ∨
        cut.translateUpper upperInterface ≠
          cut.translateUpper upperTerminal) := by
  let pivot : Fin (n + 1) := ⟨cut.coordinate, by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension⟩
  let residual := deleteCoordinateLayer layer hdimension pivot
  let q := layer.rank - cut.cut
  have hqPositive : 1 ≤ q := by
    have hcutRank :=
      cut.cut_lt_rank_of_separates lowerTerminal upperTerminal hseparates
    simp [q]
    omega
  have hqUpper : q ≤ residual.totalCapacity := by
    exact rank_sub_cut_le_residual_totalCapacity layer hdimension cut
      lowerTerminal hseparates.1
  by_cases hbottom : q = 1
  · apply exists_extremeCrossingEdge_avoiding layer hdimension hpositive cut hn
      lowerTerminal upperTerminal hseparates
    exact Or.inl (by simpa [q] using hbottom)
  by_cases htop : q = residual.totalCapacity
  · apply exists_extremeCrossingEdge_avoiding layer hdimension hpositive cut hn
      lowerTerminal upperTerminal hseparates
    exact Or.inr (by simpa [q, residual, pivot] using htop)
  have hqLower : 2 ≤ q := by omega
  have hqStrictUpper : q + 1 ≤ residual.totalCapacity := by omega
  let menu := exists_threeCrossingEdgeMenu layer hdimension hpositive cut hn
    (by simpa [q] using hqLower)
    (by simpa [q, residual, pivot] using hqStrictUpper)
  rcases menu.exists_avoiding lowerTerminal upperTerminal with
    ⟨lowerInterface, upperInterface, hcrossing, hlowerNe, hupperNe⟩
  have htranslatedNe :
      cut.translateUpper upperInterface ≠
        cut.translateUpper upperTerminal := by
    intro hequal
    apply hupperNe
    have hinterfaceSide : cut.OnUpperSide upperInterface :=
      ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩
    calc
      upperInterface =
          cut.liftUpper (cut.translateUpper upperInterface) :=
        (cut.liftUpper_translateUpper upperInterface
          (layer.isVertex_length upperInterface hcrossing.1.2.1)
          hinterfaceSide.2).symm
      _ = cut.liftUpper (cut.translateUpper upperTerminal) :=
        congrArg _ hequal
      _ = upperTerminal :=
        cut.liftUpper_translateUpper upperTerminal
          (layer.isVertex_length upperTerminal hseparates.2.1)
          hseparates.2.2
  exact ⟨lowerInterface, upperInterface, hcrossing,
    Or.inr hlowerNe, Or.inr htranslatedNe⟩

theorem lowerLayer_positiveCapacities_of_cut_pos
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (hcut : 0 < cut.cut) :
    cut.lowerLayer.PositiveCapacities := by
  intro index
  by_cases hequal : index.1 = cut.coordinate
  · rw [hequal, cut.lowerLayer_capacity_self]
    exact hcut
  · rw [cut.lowerLayer_capacity_of_ne index.1 hequal]
    exact hpositive ⟨index.1, by
      simpa [cut.lowerLayer_dimension] using index.2⟩

theorem upperLayer_positiveCapacities_of_cut_not_boundary
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hpositive : layer.PositiveCapacities)
    (hcut : cut.cut + 1 < layer.capacity cut.coordinate) :
    cut.upperLayer.PositiveCapacities := by
  intro index
  by_cases hequal : index.1 = cut.coordinate
  · rw [hequal, cut.upperLayer_capacity_self]
    omega
  · rw [cut.upperLayer_capacity_of_ne index.1 hequal]
    exact hpositive ⟨index.1, by
      simpa [cut.upperLayer_dimension] using index.2⟩

theorem deleteCoordinateWord_ne
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (hcapacity : layer.capacity pivot = 0)
    (left right : Vertex) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) (hne : left ≠ right) :
    deleteCoordinateWord layer hdimension pivot left ≠
      deleteCoordinateWord layer hdimension pivot right := by
  intro hequal
  apply hne
  have := congrArg (insertZeroCoordinateWord layer hdimension pivot) hequal
  simpa [insert_deleteCoordinateWord layer hdimension pivot hcapacity left hleft,
    insert_deleteCoordinateWord layer hdimension pivot hcapacity right hright]
    using this

/-- Four-dimensional FEAS lifts to every displayed dimension at least four. -/
theorem higherDimensionalReduction :
    HigherDimensionalReductionStatement := by
  intro hfour layer
  generalize hdimensionValue : layer.dimension = dimensionValue
  induction dimensionValue using Nat.strong_induction_on generalizing layer with
  | h dimensionValue dimensionIH =>
      by_cases hfourDimension : dimensionValue = 4
      · intro left right hpositive hproper _ hleft hright hne
        exact hfour layer left right hpositive hproper
          (hdimensionValue.trans hfourDimension) hleft hright hne
      ·
        generalize hlength : layer.vertices.length = length
        induction length using Nat.strong_induction_on generalizing layer with
        | h length lengthIH =>
            intro left right hpositive hproper hdimensionLower hleft hright hne
            have hdimensionFive : 5 ≤ dimensionValue := by omega
            rcases exists_oriented_separating_cut_arbitrary layer left right
              hleft hright hne with
              ⟨lowerTerminal, upperTerminal, cut, horientation, _,
                hseparates⟩
            have hdimensionSucc :
                layer.dimension = (dimensionValue - 1) + 1 := by omega
            rcases exists_crossingEdge_avoiding_equalities layer hdimensionSucc
              hpositive cut (by omega) lowerTerminal upperTerminal hseparates with
              ⟨lowerInterface, upperInterface, hcrossing,
                hlowerChoice, hupperChoice⟩
            have hsmaller := cut.half_vertices_length_lt_of_separates
              lowerTerminal upperTerminal hseparates
            have hlowerTerminalVertex :
                cut.lowerLayer.IsVertex lowerTerminal :=
              cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1
            have hlowerInterfaceVertex :
                cut.lowerLayer.IsVertex lowerInterface :=
              cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
                ⟨hcrossing.1.1, by rw [hcrossing.2.1]⟩
            have hupperInterfaceVertex :
                cut.upperLayer.IsVertex
                  (cut.translateUpper upperInterface) :=
              cut.upperLayer_isVertex_translateUpper upperInterface
                ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩
            have hupperTerminalVertex :
                cut.upperLayer.IsVertex
                  (cut.translateUpper upperTerminal) :=
              cut.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
            have hlowerPath :
                cut.lowerLayer.HasSpanningPath lowerTerminal lowerInterface := by
              rcases hlowerChoice with hsingleton | hlowerNe
              · exact ⟨[lowerTerminal],
                  spanningPathOrder_of_singleton cut.lowerLayer
                    lowerTerminal lowerInterface hlowerTerminalVertex
                    hlowerInterfaceVertex hsingleton
                    (eq_of_isSingleton_of_isVertex cut.lowerLayer
                      lowerTerminal lowerInterface hsingleton
                      hlowerTerminalVertex hlowerInterfaceVertex)⟩
              · by_cases hcutZero : cut.cut = 0
                · let half := cut.lowerLayer
                  have hhalfDimension : half.dimension = dimensionValue := by
                    simpa [half] using cut.lowerLayer_dimension.trans
                      hdimensionValue
                  have hdimensionPredSucc :
                      dimensionValue = (dimensionValue - 1) + 1 := by
                    omega
                  have hhalfSuccDimension :
                      half.dimension = (dimensionValue - 1) + 1 :=
                    hhalfDimension.trans hdimensionPredSucc
                  let pivot : Fin ((dimensionValue - 1) + 1) :=
                    ⟨cut.coordinate, by
                      rw [← hdimensionPredSucc, ← hdimensionValue]
                      exact cut.coordinate_lt_dimension⟩
                  have hpivotZero : half.capacity pivot = 0 := by
                    change cut.lowerLayer.capacity cut.coordinate = 0
                    simpa [hcutZero] using cut.lowerLayer_capacity_self
                  have haway : ∀ index : Fin (dimensionValue - 1),
                      0 < half.capacity (pivot.succAbove index) := by
                    intro index
                    rw [cut.lowerLayer_capacity_of_ne]
                    · exact hpositive ⟨(pivot.succAbove index).1, by
                        rw [hdimensionValue]
                        have hindexBound :=
                          (pivot.succAbove index).isLt
                        omega⟩
                    · exact fun hequal =>
                        Fin.succAbove_ne pivot index
                          (Fin.ext hequal)
                  let reduced := deleteCoordinateLayer half
                    hhalfSuccDimension pivot
                  have hreducedPositive : reduced.PositiveCapacities := by
                    exact deleteCoordinateLayer_positiveCapacities half
                      hhalfSuccDimension pivot haway
                  have hhalfNotSingleton : ¬ half.IsSingleton := by
                    intro hhalfSingleton
                    exact hlowerNe
                      (eq_of_isSingleton_of_isVertex half
                        lowerTerminal lowerInterface hhalfSingleton
                        hlowerTerminalVertex hlowerInterfaceVertex).symm
                  have hhalfProper : half.ProperRank :=
                    properRank_of_not_isSingleton_of_isVertex half
                      lowerTerminal hlowerTerminalVertex hhalfNotSingleton
                  have hreducedProper : reduced.ProperRank :=
                    deleteCoordinateLayer_properRank half hhalfSuccDimension pivot
                      hpivotZero hhalfProper
                  have hreducedLeft :=
                    isVertex_deleteCoordinateWord half hhalfSuccDimension pivot
                      hpivotZero lowerTerminal hlowerTerminalVertex
                  have hreducedRight :=
                    isVertex_deleteCoordinateWord half hhalfSuccDimension pivot
                      hpivotZero lowerInterface hlowerInterfaceVertex
                  have hreducedNe :=
                    deleteCoordinateWord_ne half hhalfSuccDimension pivot hpivotZero
                      lowerTerminal lowerInterface hlowerTerminalVertex
                      hlowerInterfaceVertex hlowerNe.symm
                  have hreducedDimension :
                      reduced.dimension = dimensionValue - 1 := by
                    simp [reduced]
                  have hreducedPath := dimensionIH (dimensionValue - 1)
                    (by omega) reduced hreducedDimension
                    (deleteCoordinateWord half hhalfSuccDimension pivot
                      lowerTerminal)
                    (deleteCoordinateWord half hhalfSuccDimension pivot
                      lowerInterface)
                    hreducedPositive hreducedProper (by
                      omega) hreducedLeft hreducedRight hreducedNe
                  exact hasSpanningPath_of_deleteCoordinate half
                    hhalfSuccDimension
                    pivot hpivotZero lowerTerminal lowerInterface
                    hlowerTerminalVertex hlowerInterfaceVertex hreducedPath
                · have hlowerPositive :=
                    lowerLayer_positiveCapacities_of_cut_pos layer cut
                      hpositive (Nat.pos_of_ne_zero hcutZero)
                  have hlowerProper :=
                    properRank_of_not_isSingleton_of_isVertex cut.lowerLayer
                      lowerTerminal hlowerTerminalVertex
                      (by
                        intro hsingleton
                        exact hlowerNe
                          (eq_of_isSingleton_of_isVertex cut.lowerLayer
                            lowerTerminal lowerInterface hsingleton
                            hlowerTerminalVertex hlowerInterfaceVertex).symm)
                  exact lengthIH cut.lowerLayer.vertices.length (by omega)
                    cut.lowerLayer
                    (by simpa [cut.lowerLayer_dimension] using hdimensionValue)
                    rfl lowerTerminal lowerInterface
                    hlowerPositive hlowerProper (by
                      simpa [cut.lowerLayer_dimension] using hdimensionLower)
                    hlowerTerminalVertex hlowerInterfaceVertex hlowerNe.symm
            have hupperPath :
                cut.upperLayer.HasSpanningPath
                  (cut.translateUpper upperInterface)
                  (cut.translateUpper upperTerminal) := by
              rcases hupperChoice with hsingleton | hupperNe
              · exact ⟨[cut.translateUpper upperInterface],
                  spanningPathOrder_of_singleton cut.upperLayer
                    (cut.translateUpper upperInterface)
                    (cut.translateUpper upperTerminal)
                    hupperInterfaceVertex hupperTerminalVertex hsingleton
                    (eq_of_isSingleton_of_isVertex cut.upperLayer
                      (cut.translateUpper upperInterface)
                      (cut.translateUpper upperTerminal) hsingleton
                      hupperInterfaceVertex hupperTerminalVertex)⟩
              · by_cases hcutTop :
                    cut.cut + 1 = layer.capacity cut.coordinate
                · let half := cut.upperLayer
                  have hhalfDimension : half.dimension = dimensionValue := by
                    simpa [half] using cut.upperLayer_dimension.trans
                      hdimensionValue
                  have hdimensionPredSucc :
                      dimensionValue = (dimensionValue - 1) + 1 := by
                    omega
                  have hhalfSuccDimension :
                      half.dimension = (dimensionValue - 1) + 1 :=
                    hhalfDimension.trans hdimensionPredSucc
                  let pivot : Fin ((dimensionValue - 1) + 1) :=
                    ⟨cut.coordinate, by
                      rw [← hdimensionPredSucc, ← hdimensionValue]
                      exact cut.coordinate_lt_dimension⟩
                  have hpivotZero : half.capacity pivot = 0 := by
                    change cut.upperLayer.capacity cut.coordinate = 0
                    rw [cut.upperLayer_capacity_self]
                    omega
                  have haway : ∀ index : Fin (dimensionValue - 1),
                      0 < half.capacity (pivot.succAbove index) := by
                    intro index
                    rw [cut.upperLayer_capacity_of_ne]
                    · exact hpositive ⟨(pivot.succAbove index).1, by
                        rw [hdimensionValue]
                        have hindexBound :=
                          (pivot.succAbove index).isLt
                        omega⟩
                    · exact fun hequal =>
                        Fin.succAbove_ne pivot index
                          (Fin.ext hequal)
                  let reduced := deleteCoordinateLayer half
                    hhalfSuccDimension pivot
                  have hreducedPositive : reduced.PositiveCapacities := by
                    exact deleteCoordinateLayer_positiveCapacities half
                      hhalfSuccDimension pivot haway
                  have hhalfNotSingleton : ¬ half.IsSingleton := by
                    intro hhalfSingleton
                    exact hupperNe
                      (eq_of_isSingleton_of_isVertex half
                        (cut.translateUpper upperInterface)
                        (cut.translateUpper upperTerminal) hhalfSingleton
                        hupperInterfaceVertex hupperTerminalVertex)
                  have hhalfProper : half.ProperRank :=
                    properRank_of_not_isSingleton_of_isVertex half
                      (cut.translateUpper upperInterface)
                      hupperInterfaceVertex hhalfNotSingleton
                  have hreducedProper : reduced.ProperRank :=
                    deleteCoordinateLayer_properRank half hhalfSuccDimension pivot
                      hpivotZero hhalfProper
                  have hreducedLeft :=
                    isVertex_deleteCoordinateWord half hhalfSuccDimension pivot
                      hpivotZero (cut.translateUpper upperInterface)
                      hupperInterfaceVertex
                  have hreducedRight :=
                    isVertex_deleteCoordinateWord half hhalfSuccDimension pivot
                      hpivotZero (cut.translateUpper upperTerminal)
                      hupperTerminalVertex
                  have hreducedNe :=
                    deleteCoordinateWord_ne half hhalfSuccDimension pivot hpivotZero
                      (cut.translateUpper upperInterface)
                      (cut.translateUpper upperTerminal)
                      hupperInterfaceVertex hupperTerminalVertex hupperNe
                  have hreducedDimension :
                      reduced.dimension = dimensionValue - 1 := by
                    simp [reduced]
                  have hreducedPath := dimensionIH (dimensionValue - 1)
                    (by omega) reduced hreducedDimension
                    (deleteCoordinateWord half hhalfSuccDimension pivot
                      (cut.translateUpper upperInterface))
                    (deleteCoordinateWord half hhalfSuccDimension pivot
                      (cut.translateUpper upperTerminal))
                    hreducedPositive hreducedProper (by
                      omega) hreducedLeft hreducedRight hreducedNe
                  exact hasSpanningPath_of_deleteCoordinate half
                    hhalfSuccDimension
                    pivot hpivotZero
                    (cut.translateUpper upperInterface)
                    (cut.translateUpper upperTerminal)
                    hupperInterfaceVertex hupperTerminalVertex hreducedPath
                · have hupperPositive :=
                    upperLayer_positiveCapacities_of_cut_not_boundary layer cut
                      hpositive (by
                        have hcutCapacity := cut.cut_lt_capacity
                        omega)
                  have hupperProper :=
                    properRank_of_not_isSingleton_of_isVertex cut.upperLayer
                      (cut.translateUpper upperInterface)
                      hupperInterfaceVertex
                      (by
                        intro hsingleton
                        exact hupperNe
                          (eq_of_isSingleton_of_isVertex cut.upperLayer
                            (cut.translateUpper upperInterface)
                            (cut.translateUpper upperTerminal) hsingleton
                            hupperInterfaceVertex hupperTerminalVertex))
                  exact lengthIH cut.upperLayer.vertices.length (by omega)
                    cut.upperLayer
                    (by simpa [cut.upperLayer_dimension] using hdimensionValue)
                    rfl
                    (cut.translateUpper upperInterface)
                    (cut.translateUpper upperTerminal)
                    hupperPositive hupperProper (by
                      simpa [cut.upperLayer_dimension] using hdimensionLower)
                    hupperInterfaceVertex hupperTerminalVertex hupperNe
            rcases hlowerPath with ⟨lowerOrder, hlowerOrder⟩
            rcases hupperPath with ⟨upperOrder, hupperOrder⟩
            have hglued := planarHalfPathGlue layer cut lowerTerminal
              upperTerminal lowerInterface upperInterface lowerOrder upperOrder
              hseparates hcrossing hlowerOrder hupperOrder
            rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨_, hglued⟩
            · exact ⟨_, spanningPathOrder_reverse hglued⟩

/-- The exposed induction hypothesis used by the two boundary-half
resolvers below. -/
def SmallerFourDimensionalFEAS (parent : BoundedCompositionLayer) : Prop :=
  ∀ smaller : BoundedCompositionLayer,
    ∀ left right : Vertex,
      smaller.PositiveCapacities →
      smaller.ProperRank →
      smaller.dimension = 4 →
      smaller.vertices.length < parent.vertices.length →
      smaller.IsVertex left →
      smaller.IsVertex right →
      left ≠ right →
      smaller.HasSpanningPath left right

theorem fourBoundaryLowerPath
    (hplanar : PlanarCharacterizationStatement)
    (current : FourDimensionalBoundaryInstance)
    (lowerInterface upperInterface : Vertex)
    (hcrossing : current.cut.CrossingEdge lowerInterface upperInterface)
    (hnotRejected : ¬ current.RejectedLower lowerInterface)
    (ih : SmallerFourDimensionalFEAS current.layer) :
    current.cut.lowerLayer.HasSpanningPath
      current.lowerTerminal lowerInterface := by
  have hlowerTerminal :
      current.cut.lowerLayer.IsVertex current.lowerTerminal :=
    current.cut.lowerLayer_isVertex_of_onLowerSide current.lowerTerminal
      current.separates.1
  have hlowerInterface :
      current.cut.lowerLayer.IsVertex lowerInterface :=
    current.cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
      ⟨hcrossing.1.1, by rw [hcrossing.2.1]⟩
  by_cases hsingleton : current.cut.lowerLayer.IsSingleton
  · exact ⟨[current.lowerTerminal],
      spanningPathOrder_of_singleton current.cut.lowerLayer
        current.lowerTerminal lowerInterface hlowerTerminal hlowerInterface
        hsingleton
        (eq_of_isSingleton_of_isVertex current.cut.lowerLayer
          current.lowerTerminal lowerInterface hsingleton
          hlowerTerminal hlowerInterface)⟩
  have hlast :
      ¬ (current.lowerTerminal = lowerInterface ∨
        (current.cut.lowerLayer.effectiveDimension = 3 ∧
          current.cut.lowerLayer.effectiveLayer.BadStar
            (current.cut.lowerLayer.effectiveWord current.lowerTerminal)
            (current.cut.lowerLayer.effectiveWord lowerInterface))) := by
    intro hlast
    exact hnotRejected ⟨hlowerTerminal, hlowerInterface, hsingleton, hlast⟩
  have hlowerNe : current.lowerTerminal ≠ lowerInterface := by
    intro hequal
    exact hlast (Or.inl hequal)
  by_cases hcutZero : current.cut.cut = 0
  · let half := current.cut.lowerLayer
    have hhalfDimension : half.dimension = 4 := by
      simpa [half] using current.cut.lowerLayer_dimension.trans
        current.dimension_four
    let pivot : Fin 4 := ⟨current.cut.coordinate, by
      rw [← current.dimension_four]
      exact current.cut.coordinate_lt_dimension⟩
    have hpivotZero : half.capacity pivot = 0 := by
      change current.cut.lowerLayer.capacity current.cut.coordinate = 0
      simpa [hcutZero] using current.cut.lowerLayer_capacity_self
    have haway : ∀ index : Fin 3,
        0 < half.capacity (pivot.succAbove index) := by
      intro index
      rw [current.cut.lowerLayer_capacity_of_ne]
      · exact current.positive ⟨(pivot.succAbove index).1, by
          rw [current.dimension_four]
          exact (pivot.succAbove index).isLt⟩
      · exact fun hequal =>
          Fin.succAbove_ne pivot index (Fin.ext hequal)
    let reduced := deleteCoordinateLayer half hhalfDimension pivot
    have hreducedEq :
        half.effectiveLayer = reduced := by
      exact effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four
        half hhalfDimension pivot hpivotZero haway
    have hleftWord :
        half.effectiveWord current.lowerTerminal =
          deleteCoordinateWord half hhalfDimension pivot
            current.lowerTerminal := by
      exact effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
        hhalfDimension pivot hpivotZero haway current.lowerTerminal
        (half.isVertex_length current.lowerTerminal hlowerTerminal |>.trans
          hhalfDimension)
    have hrightWord :
        half.effectiveWord lowerInterface =
          deleteCoordinateWord half hhalfDimension pivot lowerInterface := by
      exact effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
        hhalfDimension pivot hpivotZero haway lowerInterface
        (half.isVertex_length lowerInterface hlowerInterface |>.trans
          hhalfDimension)
    have hreducedPositive : reduced.PositiveCapacities :=
      deleteCoordinateLayer_positiveCapacities half hhalfDimension pivot haway
    have hhalfProper : half.ProperRank :=
      properRank_of_not_isSingleton_of_isVertex half current.lowerTerminal
        hlowerTerminal hsingleton
    have hreducedProper : reduced.ProperRank :=
      deleteCoordinateLayer_properRank half hhalfDimension pivot hpivotZero
        hhalfProper
    have hleftReduced :=
      isVertex_deleteCoordinateWord half hhalfDimension pivot hpivotZero
        current.lowerTerminal hlowerTerminal
    have hrightReduced :=
      isVertex_deleteCoordinateWord half hhalfDimension pivot hpivotZero
        lowerInterface hlowerInterface
    have hneReduced :=
      deleteCoordinateWord_ne half hhalfDimension pivot hpivotZero
        current.lowerTerminal lowerInterface hlowerTerminal hlowerInterface
        hlowerNe
    have heffectiveDimension :
        half.effectiveDimension = 3 := by
      change half.effectiveLayer.dimension = 3
      rw [hreducedEq]
      simp [reduced]
    have hbadReduced :
        ¬ reduced.BadStar
          (deleteCoordinateWord half hhalfDimension pivot
            current.lowerTerminal)
          (deleteCoordinateWord half hhalfDimension pivot lowerInterface) := by
      intro hbad
      apply hlast
      exact Or.inr ⟨heffectiveDimension, by
        change half.effectiveLayer.BadStar
          (half.effectiveWord current.lowerTerminal)
          (half.effectiveWord lowerInterface)
        rw [hreducedEq, hleftWord, hrightWord]
        exact hbad⟩
    have hreducedPath : reduced.HasSpanningPath
        (deleteCoordinateWord half hhalfDimension pivot current.lowerTerminal)
        (deleteCoordinateWord half hhalfDimension pivot lowerInterface) := by
      by_contra hnoPath
      exact hbadReduced ((hplanar reduced
        (deleteCoordinateWord half hhalfDimension pivot current.lowerTerminal)
        (deleteCoordinateWord half hhalfDimension pivot lowerInterface)
        hreducedPositive hreducedProper (by simp [reduced])
        hleftReduced hrightReduced hneReduced).mp hnoPath)
    exact hasSpanningPath_of_deleteCoordinate half hhalfDimension pivot
      hpivotZero current.lowerTerminal lowerInterface hlowerTerminal
      hlowerInterface hreducedPath
  · have hlowerPositive :=
      lowerLayer_positiveCapacities_of_cut_pos current.layer current.cut
        current.positive (Nat.pos_of_ne_zero hcutZero)
    have hlowerProper :=
      properRank_of_not_isSingleton_of_isVertex current.cut.lowerLayer
        current.lowerTerminal hlowerTerminal hsingleton
    exact ih current.cut.lowerLayer current.lowerTerminal lowerInterface
      hlowerPositive hlowerProper
      (current.cut.lowerLayer_dimension.trans current.dimension_four)
      (current.cut.half_vertices_length_lt_of_separates
        current.lowerTerminal current.upperTerminal current.separates).1
      hlowerTerminal hlowerInterface hlowerNe

theorem fourBoundaryUpperPath
    (hplanar : PlanarCharacterizationStatement)
    (current : FourDimensionalBoundaryInstance)
    (lowerInterface upperInterface : Vertex)
    (hcrossing : current.cut.CrossingEdge lowerInterface upperInterface)
    (hnotRejected : ¬ current.RejectedUpper upperInterface)
    (ih : SmallerFourDimensionalFEAS current.layer) :
    current.cut.upperLayer.HasSpanningPath
      (current.cut.translateUpper upperInterface)
      (current.cut.translateUpper current.upperTerminal) := by
  have hupperInterface :
      current.cut.upperLayer.IsVertex
        (current.cut.translateUpper upperInterface) :=
    current.cut.upperLayer_isVertex_translateUpper upperInterface
      ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩
  have hupperTerminal :
      current.cut.upperLayer.IsVertex
        (current.cut.translateUpper current.upperTerminal) :=
    current.cut.upperLayer_isVertex_translateUpper current.upperTerminal
      current.separates.2
  by_cases hsingleton : current.cut.upperLayer.IsSingleton
  · exact ⟨[current.cut.translateUpper upperInterface],
      spanningPathOrder_of_singleton current.cut.upperLayer
        (current.cut.translateUpper upperInterface)
        (current.cut.translateUpper current.upperTerminal)
        hupperInterface hupperTerminal hsingleton
        (eq_of_isSingleton_of_isVertex current.cut.upperLayer
          (current.cut.translateUpper upperInterface)
          (current.cut.translateUpper current.upperTerminal) hsingleton
          hupperInterface hupperTerminal)⟩
  have hlast :
      ¬ (current.cut.translateUpper current.upperTerminal =
          current.cut.translateUpper upperInterface ∨
        (current.cut.upperLayer.effectiveDimension = 3 ∧
          current.cut.upperLayer.effectiveLayer.BadStar
            (current.cut.upperLayer.effectiveWord
              (current.cut.translateUpper current.upperTerminal))
            (current.cut.upperLayer.effectiveWord
              (current.cut.translateUpper upperInterface)))) := by
    intro hlast
    exact hnotRejected
      ⟨hupperTerminal, hupperInterface, hsingleton, hlast⟩
  have hupperNe :
      current.cut.translateUpper upperInterface ≠
        current.cut.translateUpper current.upperTerminal := by
    intro hequal
    exact hlast (Or.inl hequal.symm)
  by_cases hcutTop :
      current.cut.cut + 1 =
        current.layer.capacity current.cut.coordinate
  · let half := current.cut.upperLayer
    have hhalfDimension : half.dimension = 4 := by
      simpa [half] using current.cut.upperLayer_dimension.trans
        current.dimension_four
    let pivot : Fin 4 := ⟨current.cut.coordinate, by
      rw [← current.dimension_four]
      exact current.cut.coordinate_lt_dimension⟩
    have hpivotZero : half.capacity pivot = 0 := by
      change current.cut.upperLayer.capacity current.cut.coordinate = 0
      rw [current.cut.upperLayer_capacity_self]
      omega
    have haway : ∀ index : Fin 3,
        0 < half.capacity (pivot.succAbove index) := by
      intro index
      rw [current.cut.upperLayer_capacity_of_ne]
      · exact current.positive ⟨(pivot.succAbove index).1, by
          rw [current.dimension_four]
          exact (pivot.succAbove index).isLt⟩
      · exact fun hequal =>
          Fin.succAbove_ne pivot index (Fin.ext hequal)
    let reduced := deleteCoordinateLayer half hhalfDimension pivot
    have hreducedEq :
        half.effectiveLayer = reduced := by
      exact effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four
        half hhalfDimension pivot hpivotZero haway
    have hleftWord :
        half.effectiveWord (current.cut.translateUpper upperInterface) =
          deleteCoordinateWord half hhalfDimension pivot
            (current.cut.translateUpper upperInterface) := by
      exact effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
        hhalfDimension pivot hpivotZero haway
        (current.cut.translateUpper upperInterface)
        (half.isVertex_length (current.cut.translateUpper upperInterface)
          hupperInterface |>.trans hhalfDimension)
    have hrightWord :
        half.effectiveWord
            (current.cut.translateUpper current.upperTerminal) =
          deleteCoordinateWord half hhalfDimension pivot
            (current.cut.translateUpper current.upperTerminal) := by
      exact effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
        hhalfDimension pivot hpivotZero haway
        (current.cut.translateUpper current.upperTerminal)
        (half.isVertex_length
          (current.cut.translateUpper current.upperTerminal)
          hupperTerminal |>.trans hhalfDimension)
    have hreducedPositive : reduced.PositiveCapacities :=
      deleteCoordinateLayer_positiveCapacities half hhalfDimension pivot haway
    have hhalfProper : half.ProperRank :=
      properRank_of_not_isSingleton_of_isVertex half
        (current.cut.translateUpper upperInterface) hupperInterface hsingleton
    have hreducedProper : reduced.ProperRank :=
      deleteCoordinateLayer_properRank half hhalfDimension pivot hpivotZero
        hhalfProper
    have hleftReduced :=
      isVertex_deleteCoordinateWord half hhalfDimension pivot hpivotZero
        (current.cut.translateUpper upperInterface) hupperInterface
    have hrightReduced :=
      isVertex_deleteCoordinateWord half hhalfDimension pivot hpivotZero
        (current.cut.translateUpper current.upperTerminal) hupperTerminal
    have hneReduced :=
      deleteCoordinateWord_ne half hhalfDimension pivot hpivotZero
        (current.cut.translateUpper upperInterface)
        (current.cut.translateUpper current.upperTerminal)
        hupperInterface hupperTerminal hupperNe
    have heffectiveDimension :
        half.effectiveDimension = 3 := by
      change half.effectiveLayer.dimension = 3
      rw [hreducedEq]
      simp [reduced]
    have hbadReduced :
        ¬ reduced.BadStar
          (deleteCoordinateWord half hhalfDimension pivot
            (current.cut.translateUpper upperInterface))
          (deleteCoordinateWord half hhalfDimension pivot
            (current.cut.translateUpper current.upperTerminal)) := by
      intro hbad
      apply hlast
      exact Or.inr ⟨heffectiveDimension, by
        have hbadSymm : reduced.BadStar
            (deleteCoordinateWord half hhalfDimension pivot
              (current.cut.translateUpper current.upperTerminal))
            (deleteCoordinateWord half hhalfDimension pivot
              (current.cut.translateUpper upperInterface)) :=
          badStar_symm reduced _ _ hbad
        change half.effectiveLayer.BadStar
          (half.effectiveWord
            (current.cut.translateUpper current.upperTerminal))
          (half.effectiveWord
            (current.cut.translateUpper upperInterface))
        rw [hreducedEq, hleftWord, hrightWord]
        exact hbadSymm⟩
    have hreducedPath : reduced.HasSpanningPath
        (deleteCoordinateWord half hhalfDimension pivot
          (current.cut.translateUpper upperInterface))
        (deleteCoordinateWord half hhalfDimension pivot
          (current.cut.translateUpper current.upperTerminal)) := by
      by_contra hnoPath
      exact hbadReduced ((hplanar reduced
        (deleteCoordinateWord half hhalfDimension pivot
          (current.cut.translateUpper upperInterface))
        (deleteCoordinateWord half hhalfDimension pivot
          (current.cut.translateUpper current.upperTerminal))
        hreducedPositive hreducedProper (by simp [reduced])
        hleftReduced hrightReduced hneReduced).mp hnoPath)
    exact hasSpanningPath_of_deleteCoordinate half hhalfDimension pivot
      hpivotZero (current.cut.translateUpper upperInterface)
      (current.cut.translateUpper current.upperTerminal)
      hupperInterface hupperTerminal hreducedPath
  · have hupperPositive :=
      upperLayer_positiveCapacities_of_cut_not_boundary current.layer
        current.cut current.positive (by
          have hcutCapacity := current.cut.cut_lt_capacity
          omega)
    have hupperProper :=
      properRank_of_not_isSingleton_of_isVertex current.cut.upperLayer
        (current.cut.translateUpper upperInterface) hupperInterface hsingleton
    exact ih current.cut.upperLayer
      (current.cut.translateUpper upperInterface)
      (current.cut.translateUpper current.upperTerminal)
      hupperPositive hupperProper
      (current.cut.upperLayer_dimension.trans current.dimension_four)
      (current.cut.half_vertices_length_lt_of_separates
        current.lowerTerminal current.upperTerminal current.separates).2
      hupperInterface hupperTerminal hupperNe

/-- Boundary avoidance plus the promoted planar theorem closes
four-dimensional FEAS by strong induction on the parent order. -/
theorem fourDimensionalBoundaryInduction :
    FourDimensionalBoundaryInductionStatement := by
  intro hplanar hglue hboundary layer
  generalize hlength : layer.vertices.length = length
  induction length using Nat.strong_induction_on generalizing layer with
  | h length lengthIH =>
      intro left right hpositive hproper hdimension hleft hright hne
      rcases exists_oriented_separating_cut_arbitrary layer left right
        hleft hright hne with
        ⟨lowerTerminal, upperTerminal, cut, horientation, _,
          hseparates⟩
      have hterminalNe : lowerTerminal ≠ upperTerminal := by
        rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
      have hsmallerIH : SmallerFourDimensionalFEAS layer := by
        intro smaller smallerLeft smallerRight hsmallerPositive
          hsmallerProper hsmallerDimension hsmallerLength
          hsmallerLeft hsmallerRight hsmallerNe
        exact lengthIH smaller.vertices.length (by omega) smaller rfl
          smallerLeft smallerRight hsmallerPositive hsmallerProper
          hsmallerDimension hsmallerLeft hsmallerRight hsmallerNe
      by_cases hcutBoundary : cut.IsBoundary
      · let current : FourDimensionalBoundaryInstance := {
          layer := layer
          positive := hpositive
          proper := hproper
          dimension_four := hdimension
          cut := cut
          boundary := hcutBoundary
          lowerTerminal := lowerTerminal
          upperTerminal := upperTerminal
          separates := hseparates
          terminals_distinct := hterminalNe
        }
        rcases hboundary current with
          ⟨lowerInterface, upperInterface, hcrossing,
            hnotLower, hnotUpper⟩
        have hlowerPath := fourBoundaryLowerPath hplanar current
          lowerInterface upperInterface hcrossing hnotLower
          (by simpa [current] using hsmallerIH)
        have hupperPath := fourBoundaryUpperPath hplanar current
          lowerInterface upperInterface hcrossing hnotUpper
          (by simpa [current] using hsmallerIH)
        rcases hlowerPath with ⟨lowerOrder, hlowerOrder⟩
        rcases hupperPath with ⟨upperOrder, hupperOrder⟩
        have hglued := hglue layer cut lowerTerminal upperTerminal
          lowerInterface upperInterface lowerOrder upperOrder hseparates
          hcrossing hlowerOrder hupperOrder
        rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, hglued⟩
        · exact ⟨_, spanningPathOrder_reverse hglued⟩
      · have hnotBoundary :
            cut.cut ≠ 0 ∧
              cut.cut + 1 ≠ layer.capacity cut.coordinate := by
          simpa [LayerCut.IsBoundary, not_or] using hcutBoundary
        have hcutPositive : 0 < cut.cut := Nat.pos_of_ne_zero hnotBoundary.1
        have hcutTop :
            cut.cut + 1 < layer.capacity cut.coordinate := by
          have hcutCapacity := cut.cut_lt_capacity
          omega
        rcases exists_crossingEdge_avoiding_equalities layer
          (by omega : layer.dimension = 3 + 1) hpositive cut (by omega)
          lowerTerminal upperTerminal hseparates with
          ⟨lowerInterface, upperInterface, hcrossing,
            hlowerChoice, hupperChoice⟩
        have hsmaller := cut.half_vertices_length_lt_of_separates
          lowerTerminal upperTerminal hseparates
        have hlowerTerminalVertex :
            cut.lowerLayer.IsVertex lowerTerminal :=
          cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1
        have hlowerInterfaceVertex :
            cut.lowerLayer.IsVertex lowerInterface :=
          cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
            ⟨hcrossing.1.1, by rw [hcrossing.2.1]⟩
        have hupperInterfaceVertex :
            cut.upperLayer.IsVertex (cut.translateUpper upperInterface) :=
          cut.upperLayer_isVertex_translateUpper upperInterface
            ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩
        have hupperTerminalVertex :
            cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
          cut.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
        have hlowerPath :
            cut.lowerLayer.HasSpanningPath lowerTerminal lowerInterface := by
          rcases hlowerChoice with hsingleton | hlowerNe
          · exact ⟨[lowerTerminal],
              spanningPathOrder_of_singleton cut.lowerLayer lowerTerminal
                lowerInterface hlowerTerminalVertex hlowerInterfaceVertex
                hsingleton
                (eq_of_isSingleton_of_isVertex cut.lowerLayer lowerTerminal
                  lowerInterface hsingleton hlowerTerminalVertex
                  hlowerInterfaceVertex)⟩
          · have hlowerPositive :=
              lowerLayer_positiveCapacities_of_cut_pos layer cut hpositive
                hcutPositive
            have hlowerProper :=
              properRank_of_not_isSingleton_of_isVertex cut.lowerLayer
                lowerTerminal hlowerTerminalVertex
                (by
                  intro hsingleton
                  exact hlowerNe
                    (eq_of_isSingleton_of_isVertex cut.lowerLayer
                      lowerTerminal lowerInterface hsingleton
                      hlowerTerminalVertex hlowerInterfaceVertex).symm)
            exact hsmallerIH cut.lowerLayer lowerTerminal lowerInterface
              hlowerPositive hlowerProper
              (cut.lowerLayer_dimension.trans hdimension) hsmaller.1
              hlowerTerminalVertex hlowerInterfaceVertex hlowerNe.symm
        have hupperPath :
            cut.upperLayer.HasSpanningPath
              (cut.translateUpper upperInterface)
              (cut.translateUpper upperTerminal) := by
          rcases hupperChoice with hsingleton | hupperNe
          · exact ⟨[cut.translateUpper upperInterface],
              spanningPathOrder_of_singleton cut.upperLayer
                (cut.translateUpper upperInterface)
                (cut.translateUpper upperTerminal)
                hupperInterfaceVertex hupperTerminalVertex hsingleton
                (eq_of_isSingleton_of_isVertex cut.upperLayer
                  (cut.translateUpper upperInterface)
                  (cut.translateUpper upperTerminal) hsingleton
                  hupperInterfaceVertex hupperTerminalVertex)⟩
          · have hupperPositive :=
              upperLayer_positiveCapacities_of_cut_not_boundary layer cut
                hpositive hcutTop
            have hupperProper :=
              properRank_of_not_isSingleton_of_isVertex cut.upperLayer
                (cut.translateUpper upperInterface) hupperInterfaceVertex
                (by
                  intro hsingleton
                  exact hupperNe
                    (eq_of_isSingleton_of_isVertex cut.upperLayer
                      (cut.translateUpper upperInterface)
                      (cut.translateUpper upperTerminal) hsingleton
                      hupperInterfaceVertex hupperTerminalVertex))
            exact hsmallerIH cut.upperLayer
              (cut.translateUpper upperInterface)
              (cut.translateUpper upperTerminal)
              hupperPositive hupperProper
              (cut.upperLayer_dimension.trans hdimension) hsmaller.2
              hupperInterfaceVertex hupperTerminalVertex hupperNe
        rcases hlowerPath with ⟨lowerOrder, hlowerOrder⟩
        rcases hupperPath with ⟨upperOrder, hupperOrder⟩
        have hglued := hglue layer cut lowerTerminal upperTerminal
          lowerInterface upperInterface lowerOrder upperOrder hseparates
          hcrossing hlowerOrder hupperOrder
        rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, hglued⟩
        · exact ⟨_, spanningPathOrder_reverse hglued⟩

/-- Final conditional assembly of the planar characterization, the
four-dimensional first lift, and the dimension reduction. -/
theorem unifiedAssembly : UnifiedAssemblyStatement := by
  intro hplanar hglue hboundary hfourInduction hreduce
  have hfour : FourDimensionalFEASStatement :=
    hfourInduction hplanar hglue hboundary
  have hhigher :
      ∀ layer : BoundedCompositionLayer,
        ∀ left : Vertex,
          ∀ right : Vertex,
            layer.PositiveCapacities →
            layer.ProperRank →
            4 ≤ layer.dimension →
            layer.IsVertex left →
            layer.IsVertex right →
            left ≠ right →
            layer.HasSpanningPath left right :=
    hreduce hfour
  intro layer left right hpositive hproper hdimension hleft hright hne
  constructor
  · intro hnoPath
    have hdimensionThree : layer.dimension = 3 := by
      by_contra hnotThree
      have hdimensionFour : 4 ≤ layer.dimension := by omega
      exact hnoPath (hhigher layer left right hpositive hproper
        hdimensionFour hleft hright hne)
    refine ⟨hdimensionThree, ?_⟩
    exact (hplanar layer left right hpositive hproper hdimensionThree
      hleft hright hne).mp hnoPath
  · rintro ⟨hdimensionThree, hbad⟩
    exact badStarNecessity layer left right hpositive hproper
      hdimensionThree hne hbad

/-- A concrete positive, proper, four-dimensional layer with two distinct
vertices.  In particular, the quantified domain of the higher-dimensional
statements is inhabited. -/
theorem exists_higherDimensionalPositiveProperPair_input :
    ∃ layer : BoundedCompositionLayer, ∃ left right : Vertex,
      layer.PositiveCapacities ∧
      layer.ProperRank ∧
      4 ≤ layer.dimension ∧
      layer.IsVertex left ∧
      layer.IsVertex right ∧
      left ≠ right := by
  refine ⟨{ capacities := [1, 1, 1, 1], rank := 1 },
    [1, 0, 0, 0], [0, 1, 0, 0], ?_, ?_, by decide, ?_, ?_, by decide⟩
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · simp only [BoundedCompositionLayer.IsVertex]; decide
  · simp only [BoundedCompositionLayer.IsVertex]; decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
