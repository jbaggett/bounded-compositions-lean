/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorGeometry

/-! # Traversal T2: verified finite search for the small planar factors -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- A spanning path order in one of the normalized row-position graphs. -/
def PositionSpanningPathOrder (profile : List Nat) (shear : PositionShear)
    (start finish : RowPosition) (order : List RowPosition) : Prop :=
  order.head? = some start ∧
  order.getLast? = some finish ∧
  order.Nodup ∧
  ListConsecutive (PositionAdjacent shear) order ∧
  ∀ position : RowPosition,
    position ∈ order ↔ position ∈ profileVertices profile

/-- Backtracking search through unused normalized positions.  `fuel` is the
number of further vertices that a proposed spanning order must visit. -/
def positionPathSearch (shear : PositionShear) (finish : RowPosition) :
    Nat → RowPosition → List RowPosition → Bool
  | 0, current, _ => decide (current = finish)
  | fuel + 1, current, available =>
      available.any fun next =>
        positionAdjacentB shear current next &&
          positionPathSearch shear finish fuel next (available.erase next)

/-- Executable normalized Hamilton-path test with prescribed endpoints. -/
def hasPositionSpanningPathB (profile : List Nat) (shear : PositionShear)
    (start finish : RowPosition) : Bool :=
  let vertices := profileVertices profile
  positionPathSearch shear finish (vertices.length - 1) start
    (vertices.erase start)

private theorem map_listConsecutive
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (order : List BoundedCompositionLayer.Vertex)
    (hdimension : layer.dimension = 3)
    (hshear : HasPositionShear layer view shear)
    (hconsecutive : ListConsecutive layer.Adjacent order) :
    ListConsecutive (PositionAdjacent shear)
      (order.map (layer.rowPosition view)) := by
  induction order with
  | nil => trivial
  | cons first tail ih =>
      cases tail with
      | nil => trivial
      | cons second tail =>
          exact ⟨layer.adjacent_rowPosition view shear first second hdimension
            hshear hconsecutive.1, ih hconsecutive.2⟩

/-- A concrete spanning order transports to the finite normalized graph. -/
theorem positionSpanningPathOrder_map
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (start finish : BoundedCompositionLayer.Vertex)
    (order : List BoundedCompositionLayer.Vertex)
    (hdimension : layer.dimension = 3)
    (hshear : HasPositionShear layer view shear)
    (horder : layer.SpanningPathOrder start finish order) :
    PositionSpanningPathOrder (layer.rowProfile view) shear
      (layer.rowPosition view start) (layer.rowPosition view finish)
      (order.map (layer.rowPosition view)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (Option.map (layer.rowPosition view)) horder.2.2.1
  · rw [List.getLast?_map, horder.2.2.2.1]
    rfl
  · apply horder.2.2.2.2.1.map_on
    intro first hfirst second hsecond hposition
    apply layer.rowPosition_injective_on_vertices view first second hdimension
    · exact horder.2.2.2.2.2.2 first |>.mp hfirst
    · exact horder.2.2.2.2.2.2 second |>.mp hsecond
    · exact hposition
  · exact map_listConsecutive layer view shear order hdimension hshear
      horder.2.2.2.2.2.1
  · intro position
    constructor
    · simp only [List.mem_map]
      rintro ⟨word, hword, rfl⟩
      exact layer.rowPosition_mem_profileVertices view word hdimension
        (horder.2.2.2.2.2.2 word |>.mp hword)
    · intro hposition
      obtain ⟨word, hword, hrowPosition⟩ :=
        layer.exists_vertex_at_rowPosition view position hdimension hposition
      exact List.mem_map.mpr ⟨word,
        horder.2.2.2.2.2.2 word |>.mpr hword, hrowPosition⟩

private theorem positionPathSearch_eq_true_of_cons
    (shear : PositionShear) (finish current : RowPosition)
    (rest available : List RowPosition)
    (hlast : (current :: rest).getLast? = some finish)
    (hnodup : (current :: rest).Nodup)
    (hconsecutive :
      ListConsecutive (PositionAdjacent shear) (current :: rest))
    (havailableNodup : available.Nodup)
    (havailable : ∀ position, position ∈ rest → position ∈ available) :
    positionPathSearch shear finish rest.length current available = true := by
  induction rest generalizing current available with
  | nil =>
      simpa [positionPathSearch] using hlast
  | cons next rest ih =>
      simp only [List.length_cons, positionPathSearch, List.any_eq_true]
      refine ⟨next, havailable next (by simp), ?_⟩
      rw [Bool.and_eq_true]
      constructor
      · simpa [positionAdjacentB] using hconsecutive.1
      · apply ih next (available.erase next)
        · simpa using hlast
        · exact hnodup.tail
        · exact hconsecutive.2
        · exact havailableNodup.erase next
        · intro position hposition
          rw [havailableNodup.mem_erase_iff]
          constructor
          · intro hequal
            subst position
            exact (List.nodup_cons.mp hnodup.tail).1 hposition
          · exact havailable position (by simp [hposition])

/-- Completeness of the finite checker: any normalized spanning order is
found by the backtracking recursion. -/
theorem hasPositionSpanningPathB_eq_true_of_order
    (profile : List Nat) (shear : PositionShear)
    (start finish : RowPosition) (order : List RowPosition)
    (hverticesNodup : (profileVertices profile).Nodup)
    (horder : PositionSpanningPathOrder profile shear start finish order) :
    hasPositionSpanningPathB profile shear start finish = true := by
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp horder.1
  have horderPerm :
      (start :: rest).Perm (profileVertices profile) :=
    (List.perm_ext_iff_of_nodup horder.2.2.1 hverticesNodup).2 horder.2.2.2.2
  have hlength : rest.length = (profileVertices profile).length - 1 := by
    have := horderPerm.length_eq
    simp only [List.length_cons] at this
    omega
  simp only [hasPositionSpanningPathB]
  rw [← hlength]
  apply positionPathSearch_eq_true_of_cons shear finish start rest
    ((profileVertices profile).erase start)
  · exact horder.2.1
  · exact horder.2.2.1
  · exact horder.2.2.2.1
  · exact hverticesNodup.erase start
  · intro position hposition
    rw [(hverticesNodup.mem_erase_iff)]
    constructor
    · intro hequal
      subst position
      exact (List.nodup_cons.mp horder.2.2.1).1 hposition
    · exact horder.2.2.2.2 position |>.mp (by simp [hposition])

end BrualdiInterchange.TraversalT2
