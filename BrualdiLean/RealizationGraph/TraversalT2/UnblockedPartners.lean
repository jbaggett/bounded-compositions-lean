/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.CycleTheorem
import Mathlib.Tactic

/-!
# Traversal T2: two unblocked partners of a planar terminal

A positive proper three-bin layer has a Hamilton cycle as soon as the planar
endpoint characterization is available.  Rotating that cycle so that it
starts at a prescribed vertex `t` gives spanning paths from `t` to both of
its cyclic neighbours, so `t` has two distinct partners that are not
`BadStar`-blocked.  This is the planar input of the one-planar boundary
cases of Proposition 6.4.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

private theorem listConsecutive_iff_isChain_partners {α : Type}
    (relation : α → α → Prop) (items : List α) :
    ListConsecutive relation items ↔ items.IsChain relation := by
  induction items with
  | nil => simp [ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [ListConsecutive]
      | cons second rest =>
          simp only [ListConsecutive, List.isChain_cons_cons, ih]

namespace BoundedCompositionLayer

/-- A cyclic listing of the whole layer: a duplicate-free spanning chain
whose last entry is adjacent to its first. -/
def IsCyclicOrder (layer : BoundedCompositionLayer)
    (order : List Vertex) : Prop :=
  order.Nodup ∧
  order.IsChain layer.Adjacent ∧
  (∀ vertex : Vertex, vertex ∈ order ↔ vertex ∈ layer.vertices) ∧
  ∀ first ∈ order.head?, ∀ last ∈ order.getLast?, layer.Adjacent last first

/-- A cyclic listing may be cut anywhere and its two pieces exchanged. -/
theorem IsCyclicOrder.rotate {layer : BoundedCompositionLayer}
    (pre post : List Vertex)
    (horder : layer.IsCyclicOrder (pre ++ post)) :
    layer.IsCyclicOrder (post ++ pre) := by
  rcases pre with _ | ⟨a, pre⟩
  · simpa using horder
  rcases post with _ | ⟨b, post⟩
  · simpa using horder
  obtain ⟨hnodup, hchain, hspan, hclose⟩ := horder
  rw [List.isChain_append] at hchain
  refine ⟨List.nodup_append_comm.mp hnodup, ?_, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hchain.2.1, hchain.1, ?_⟩
    intro x hx y hy
    refine hclose y (by simpa using hy) x ?_
    rw [Option.mem_def] at hx ⊢
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    exact hx
  · intro vertex
    rw [← hspan vertex]
    simp only [List.mem_append]
    exact or_comm
  · intro x hx y hy
    refine hchain.2.2 y ?_ x (by simpa using hx)
    rw [Option.mem_def] at hy ⊢
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy
    exact hy

/-- A cyclic listing may be read backwards. -/
theorem IsCyclicOrder.reverse {layer : BoundedCompositionLayer}
    {order : List Vertex} (horder : layer.IsCyclicOrder order) :
    layer.IsCyclicOrder order.reverse := by
  obtain ⟨hnodup, hchain, hspan, hclose⟩ := horder
  refine ⟨List.nodup_reverse.mpr hnodup, ?_, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hchain.imp fun _ _ hadjacent =>
      ⟨hadjacent.2.1, hadjacent.1, hadjacent.2.2.symm⟩
  · intro vertex
    rw [List.mem_reverse]
    exact hspan vertex
  · intro first hfirst last hlast
    rw [List.head?_reverse] at hfirst
    rw [List.getLast?_reverse] at hlast
    have hadjacent := hclose last hlast first hfirst
    exact ⟨hadjacent.2.1, hadjacent.1, hadjacent.2.2.symm⟩

/-- A cyclic listing is a spanning path from its first to its last entry. -/
theorem IsCyclicOrder.spanningPathOrder {layer : BoundedCompositionLayer}
    (start finish : Vertex) (rest : List Vertex)
    (hfinish : rest.getLast? = some finish)
    (horder : layer.IsCyclicOrder (start :: rest)) :
    layer.SpanningPathOrder start finish (start :: rest) := by
  obtain ⟨hnodup, hchain, hspan, -⟩ := horder
  have hfinishMem : finish ∈ rest := List.mem_of_getLast? hfinish
  refine ⟨(hspan start).mp (by simp), (hspan finish).mp (by simp [hfinishMem]),
    by simp, ?_, hnodup,
    (listConsecutive_iff_isChain_partners _ _).mpr hchain, hspan⟩
  rw [List.getLast?_cons, hfinish]
  rfl

/-- **Two unblocked partners.**  In a positive proper three-bin layer every
vertex `t` has two distinct partners, both different from `t`, neither of
which is `BadStar`-blocked against `t`: its two neighbours on a Hamilton
cycle.  Only the planar endpoint characterization is assumed. -/
theorem exists_two_unblocked_partners
    (hplanar : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (terminal : Vertex) (hterminal : layer.IsVertex terminal) :
    ∃ first second : Vertex,
      layer.IsVertex first ∧ layer.IsVertex second ∧
      first ≠ terminal ∧ second ≠ terminal ∧ first ≠ second ∧
      ¬ layer.BadStar terminal first ∧ ¬ layer.BadStar terminal second := by
  obtain ⟨start, finish, hadjacent, hne, hnotBad⟩ :=
    exists_adjacent_not_badStar_planar layer hpositive hproper hdimension
  have hpath : layer.HasSpanningPath start finish := by
    by_contra hnotPath
    exact hnotBad ((hplanar layer start finish hpositive hproper hdimension
      hadjacent.1 hadjacent.2.1 hne).mp hnotPath)
  obtain ⟨order, -, -, hhead, hlast, hnodup, hconsecutive, hspan⟩ := hpath
  have hcyclic : layer.IsCyclicOrder order := by
    refine ⟨hnodup, (listConsecutive_iff_isChain_partners _ _).mp hconsecutive,
      hspan, ?_⟩
    intro first hfirst last hlastMem
    rw [Option.mem_def] at hfirst hlastMem
    rw [hhead] at hfirst
    rw [hlast] at hlastMem
    cases hfirst
    cases hlastMem
    exact ⟨hadjacent.2.1, hadjacent.1, hadjacent.2.2.symm⟩
  have hlength : 3 ≤ order.length := by
    have hperm : order.Perm layer.vertices :=
      (List.perm_ext_iff_of_nodup hnodup layer.vertices_nodup).2 hspan
    rw [hperm.length_eq]
    exact layer.vertices_length_at_least_three hpositive hproper (by omega)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hspan terminal).mpr hterminal)
  have hrotated : layer.IsCyclicOrder (terminal :: (post ++ pre)) :=
    hcyclic.rotate pre (terminal :: post)
  have hrestLength : 2 ≤ (post ++ pre).length := by
    simp only [List.length_append, List.length_cons] at hlength ⊢
    omega
  generalize post ++ pre = rest at hrotated hrestLength
  rcases rest with _ | ⟨next, _ | ⟨middle, tail⟩⟩
  · simp at hrestLength
  · simp at hrestLength
  obtain ⟨previous, hprevious⟩ :
      ∃ previous, (middle :: tail).getLast? = some previous := by
    cases hcase : (middle :: tail).getLast? with
    | none => simp at hcase
    | some previous => exact ⟨previous, rfl⟩
  have hpreviousMem : previous ∈ middle :: tail := List.mem_of_getLast? hprevious
  have hforward := IsCyclicOrder.spanningPathOrder terminal previous
    (next :: middle :: tail)
    (by rw [List.getLast?_cons_cons]; exact hprevious) hrotated
  have hreversed :
      layer.IsCyclicOrder (terminal :: (next :: middle :: tail).reverse) := by
    have h := hrotated.reverse
    rw [List.reverse_cons] at h
    exact IsCyclicOrder.rotate _ [terminal] h
  have hbackward := IsCyclicOrder.spanningPathOrder terminal next
    (next :: middle :: tail).reverse (by simp) hreversed
  have hrotatedNodup := hrotated.1
  have hnextVertex : layer.IsVertex next :=
    (hrotated.2.2.1 next).mp (by simp)
  have hpreviousVertex : layer.IsVertex previous :=
    (hrotated.2.2.1 previous).mp (by
      simp only [List.mem_cons] at hpreviousMem ⊢
      tauto)
  have hpreviousTerminal : previous ≠ terminal := by
    rintro rfl
    exact (List.nodup_cons.mp hrotatedNodup).1 (List.mem_cons_of_mem _ hpreviousMem)
  have hnextTerminal : next ≠ terminal := by
    rintro rfl
    exact (List.nodup_cons.mp hrotatedNodup).1 (by simp)
  have hpreviousNext : previous ≠ next := by
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_cons.mp hrotatedNodup).2).1 hpreviousMem
  refine ⟨previous, next, hpreviousVertex, hnextVertex, hpreviousTerminal,
    hnextTerminal, hpreviousNext, ?_, ?_⟩
  · intro hbad
    exact (hplanar layer terminal previous hpositive hproper hdimension
      hterminal hpreviousVertex hpreviousTerminal.symm).mpr hbad ⟨_, hforward⟩
  · intro hbad
    exact (hplanar layer terminal next hpositive hproper hdimension
      hterminal hnextVertex hnextTerminal.symm).mpr hbad ⟨_, hbackward⟩

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
