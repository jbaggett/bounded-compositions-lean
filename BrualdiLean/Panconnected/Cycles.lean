/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.ThreeBins
import BrualdiLean.RealizationGraph.CycleTheorem.DimensionReduction
import BrualdiLean.RealizationGraph.TraversalT2.VertexPancyclicSplit

/-! # Cycles of every length, from a Hamilton cycle

By `pathLengths_interval`, every edge of a cycle with `n` vertices lies on cycles of every length from
three to `n`.  With the Hamilton cycles of Theorem 1.1 of Paper-compositions this gives its Theorem
1.4, for three or more bins, without a computational certificate. -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open Panconnected
open Brualdi.RealizationGraph.CycleTheorem (positive_hasHamiltonCycle)

theorem transferDistance_adjacent (layer : BoundedCompositionLayer) {u v : Vertex}
    (h : layer.Adjacent u v) : transferDistance u v = 1 := by
  rw [← delta_coords layer h.1 h.2.1]
  exact delta_adj (adj_coords layer h)

/-- An edge that closes a path with `n` edges lies on cycles of every length from `3` to `n + 1`. -/
theorem edge_cycles (layer : BoundedCompositionLayer) {u v : Vertex} (h : layer.Adjacent v u)
    {n k : Nat} (hP : layer.HasPathOfLength u v n) (h3 : 3 ≤ k) (hk : k ≤ n + 1) :
    ∃ order : List Vertex, order.length = k ∧ order.Nodup ∧ order.head? = some u ∧
      order.getLast? = some v ∧ (∀ word ∈ order, layer.IsVertex word) ∧
      ListConsecutive layer.Adjacent order := by
  have h1 := layer.pathLengths_interval hP (k := k - 1)
    (by rw [transferDistance_adjacent layer ⟨h.2.1, h.1, h.2.2.symm⟩]; omega) (by omega)
  rwa [HasPathOfLength, show k - 1 + 1 = k by omega] at h1

/-- **Theorem 1.4 of Paper-compositions**: with at least three bins of positive capacity and a proper
number of balls, every placement lies on a cycle of every length from three to the number of
placements. -/
theorem vertexPancyclic_of_pathLengths (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.VertexPancyclic := by
  intro u hu k h3 hk
  have hcoords := vert_coords layer hu
  obtain ⟨cyc, hcyc⟩ := positive_hasHamiltonCycle hdimension (caps layer) (fun i => hpositive i)
    hproper.1 (show layer.rank < Brualdi.RealizationGraph.CycleTheorem.capacity (caps layer) by
      change layer.rank < ∑ i, caps layer i; rw [sum_caps]; exact hproper.2)
  obtain ⟨l, h1, h2, h3', h4, h5, h6⟩ := cycleFrom_of_isHamiltonCycle hcyc hcoords
  have hlen : l.length = layer.vertices.length := by
    rw [← order_layer]; exact CycleFrom.length_eq h2 h6
  obtain ⟨w, hw⟩ : ∃ w, l.getLast? = some w := by
    cases h : l.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at h; subst h; simp at h1
    | some w => exact ⟨w, rfl⟩
  have hwv : Vert (caps layer) layer.rank w := (h6 w).mp (List.mem_of_getLast? hw)
  have hP : PathIn (Vert (caps layer) layer.rank) Adj (coords layer u) w
      (layer.vertices.length - 1 + 1) :=
    ⟨l, by omega, h2, h3', h4, hw, fun x hx => (h6 x).mp hx⟩
  obtain ⟨l', g1, g2, g3, g4, g5, g6⟩ := hP.map (P' := layer.IsVertex) (R' := layer.Adjacent)
    List.ofFn (fun x y _ _ h => List.ofFn_injective h)
    (fun x hx => (isVertex_ofFn layer x).mpr hx) (fun x y hx hy h => adjacent_ofFn layer hx hy h)
  rw [ofFn_coords layer hu] at g4
  have hadj : layer.Adjacent (List.ofFn w) u := by
    have := adjacent_ofFn layer hwv hcoords (h5 w hw)
    rwa [ofFn_coords layer hu] at this
  obtain ⟨order, f1, f2, f3, f4, f5, f6⟩ := layer.edge_cycles hadj
    ⟨l', g1, g2, g4, g5, g6, (listConsecutive_iff_isChain_t2 _ _).mpr g3⟩ h3 (by omega)
  exact ⟨order, u, List.ofFn w, f1, f2, List.mem_of_mem_head? f3, f5, f6, f3, f4, hadj⟩

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
