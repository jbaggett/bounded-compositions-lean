/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Final
import BrualdiLean.RealizationGraph.TraversalT2.NumericalCriterion
import BrualdiLean.RealizationGraph.TraversalT2.LayerMoves

/-! # Pancyclicity of bounded-composition layers: statements and the split

This module fixes the statement boundary (`HasCycleOfLength`, `Pancyclic`)
and proves the one splice used by both the planar and the higher step:
cut a layer at `x_i = 0 | x_i ≥ 1`, lift cycles of the upper half, and
close a path of the lower half through a spanning path of the upper half.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A cycle on exactly `k` distinct vertices of the layer, listed in order. -/
def HasCycleOfLength (layer : BoundedCompositionLayer) (k : Nat) : Prop :=
  ∃ order : List Vertex, ∃ first last : Vertex,
    order.length = k ∧ order.Nodup ∧
    (∀ v ∈ order, layer.IsVertex v) ∧
    ListConsecutive layer.Adjacent order ∧
    order.head? = some first ∧ order.getLast? = some last ∧
    layer.Adjacent last first

/-- Cycles of every length from three to the number of vertices. -/
def Pancyclic (layer : BoundedCompositionLayer) : Prop :=
  ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length → layer.HasCycleOfLength k

/-- Simple paths on every admissible number of vertices. -/
def HasAllPathLengths (layer : BoundedCompositionLayer) : Prop :=
  ∀ count : Nat, 1 ≤ count → count ≤ layer.vertices.length →
    ∃ order : List Vertex,
      order.length = count ∧ order.Nodup ∧
      (∀ v ∈ order, layer.IsVertex v) ∧
      ListConsecutive layer.Adjacent order

/-! ## List facts -/

theorem listConsecutive_take_t2 {α : Type} {relation : α → α → Prop}
    {items : List α} (count : Nat)
    (hitems : ListConsecutive relation items) :
    ListConsecutive relation (items.take count) := by
  rw [listConsecutive_iff_isChain_t2] at hitems ⊢
  exact hitems.take count

/-- A duplicate-free spanning ordering has all prefix paths. -/
theorem hasAllPathLengths_of_order (layer : BoundedCompositionLayer)
    (order : List Vertex) (hnodup : order.Nodup)
    (hvertices : ∀ v ∈ order, layer.IsVertex v)
    (hlength : layer.vertices.length ≤ order.length)
    (hconsecutive : ListConsecutive layer.Adjacent order) :
    layer.HasAllPathLengths := by
  intro count _ hcount
  refine ⟨order.take count, ?_, ?_, ?_, listConsecutive_take_t2 count hconsecutive⟩
  · rw [List.length_take]
    omega
  · exact hnodup.sublist (List.take_sublist count order)
  · intro v hv
    exact hvertices v (List.mem_of_mem_take hv)

theorem hasAllPathLengths_of_pancyclic (layer : BoundedCompositionLayer)
    (hpancyclic : layer.Pancyclic) (hthree : 3 ≤ layer.vertices.length) :
    layer.HasAllPathLengths := by
  intro count hone hcount
  rcases hpancyclic (max count 3) (le_max_right _ _) (max_le hcount hthree) with
    ⟨order, _, _, hlength, hnodup, hvertices, hconsecutive, _⟩
  refine ⟨order.take count, ?_, ?_, ?_, listConsecutive_take_t2 count hconsecutive⟩
  · rw [List.length_take, hlength]
    exact min_eq_left (le_max_left _ _)
  · exact hnodup.sublist (List.take_sublist count order)
  · intro v hv
    exact hvertices v (List.mem_of_mem_take hv)

theorem hasAllPathLengths_of_isSingleton (layer : BoundedCompositionLayer)
    (hsingleton : layer.IsSingleton) : layer.HasAllPathLengths := by
  rcases hsingleton with ⟨unique, hunique⟩
  apply layer.hasAllPathLengths_of_order [unique] (by simp)
  · intro v hv
    change v ∈ layer.vertices
    rw [hunique]
    exact hv
  · simp [hunique]
  · simp [ListConsecutive]

/-! ## Transport along a layer graph isomorphism -/

theorem LayerGraphIso.hasCycleOfLength
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) {k : Nat}
    (hcycle : source.HasCycleOfLength k) : target.HasCycleOfLength k := by
  rcases hcycle with
    ⟨order, first, last, hlength, hnodup, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  refine ⟨order.map iso.map, iso.map first, iso.map last, by simpa using hlength,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro left hleft right hright hequal
    have := congrArg iso.inv hequal
    simpa [iso.left_inv left (hvertices left hleft),
      iso.left_inv right (hvertices right hright)] using this
  · intro v hv
    rcases List.mem_map.mp hv with ⟨original, horiginal, rfl⟩
    exact iso.map_vertex original (hvertices original horiginal)
  · apply listConsecutive_map_t2
    · intro left right hadjacent
      exact (iso.adjacent_iff left right hadjacent.1 hadjacent.2.1).mpr hadjacent
    · exact hconsecutive
  · simpa using congrArg (Option.map iso.map) hhead
  · simpa using congrArg (Option.map iso.map) hlast
  · exact (iso.adjacent_iff last first hclose.1 hclose.2.1).mpr hclose

theorem LayerGraphIso.pancyclic
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (hpancyclic : source.Pancyclic) : target.Pancyclic := by
  intro k hthree hk
  exact iso.hasCycleOfLength (hpancyclic k hthree (by
    rw [iso.vertices_length]
    exact hk))

theorem LayerGraphIso.hamiltonConnected
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (hconnected : source.HamiltonConnected) : target.HamiltonConnected := by
  intro left right hleft hright hne
  have hpath := iso.hasSpanningPath (iso.inv left) (iso.inv right)
    (hconnected (iso.inv left) (iso.inv right) (iso.inv_vertex left hleft)
      (iso.inv_vertex right hright) (by
        intro hequal
        apply hne
        have := congrArg iso.map hequal
        simpa [iso.right_inv left hleft, iso.right_inv right hright] using this))
  simpa [iso.right_inv left hleft, iso.right_inv right hright] using hpath

/-! ## The sanity direction: a longest cycle is a Hamilton cycle -/

theorem Pancyclic.hasHamiltonCycle {layer : BoundedCompositionLayer}
    (hpancyclic : layer.Pancyclic) (hthree : 3 ≤ layer.vertices.length) :
    layer.HasHamiltonCycle := by
  rcases hpancyclic layer.vertices.length hthree le_rfl with
    ⟨order, first, last, hlength, hnodup, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  have hperm : order.Perm layer.vertices :=
    (List.subperm_of_subset hnodup (fun v hv => hvertices v hv)).perm_of_length_le
      (by omega)
  refine ⟨first, last, order, adjacent_symm_t2 hclose,
    ⟨hclose.2.1, hclose.1, hhead, hlast, hnodup, hconsecutive, ?_⟩, by omega⟩
  intro vertex
  exact hperm.mem_iff

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
