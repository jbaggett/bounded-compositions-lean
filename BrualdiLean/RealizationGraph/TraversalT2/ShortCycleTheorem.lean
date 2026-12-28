/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleBridge
import BrualdiLean.RealizationGraph.TraversalT2.CycleTheorem
import BrualdiLean.RealizationGraph.CycleTheorem.DimensionReduction

/-!
# Theorem 1.1 by the proof of Section 4.3, and by the cycle tower in the same encoding

With three bins, Lemma 3.1 gives the Hamilton cycle (`threeBin_hamiltonCycle`, carried into the
coordinates of a layer by `short_threeBin_vector_cycle`). With four or more bins, take an edge:
Theorem 1.2 (`corollary_1_3_short`) gives a Hamilton path between its ends, and the edge closes
it to a Hamilton cycle. No certificate is used.

`theorem_1_1_short` has the statement of `theorem_1_1_cycle`, which derives the cycle from the
earlier proof of Theorems 1.2 and 1.3 combined and so carries its eleven certificates. The non-path
hypothesis is kept so that the two statements are identical; the proof does not use it.

`theorem_1_1_tower` has the same statement again and proves it by `finalCycleTheorem`, the proof of
the cycle-tower supplement, carried from the vector encoding of `CycleTheorem` into the layer
encoding by `short_cyclic_of_vector_cycle`. It uses no certificate either.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open Brualdi.RealizationGraph.CycleTheorem

/-- A cyclic listing of the vertices with at least three entries is a Hamilton cycle. -/
theorem hasHamiltonCycle_of_cyclicOrder (layer : BoundedCompositionLayer)
    (order : List Vertex) (hcyclic : layer.IsCyclicOrder order)
    (hlength : 3 ≤ order.length) : layer.HasHamiltonCycle := by
  rcases order with _ | ⟨start, rest⟩
  · simp at hlength
  obtain ⟨finish, hfinish⟩ : ∃ finish, rest.getLast? = some finish := by
    cases hrest : rest.getLast? with
    | none =>
        rw [List.getLast?_eq_none_iff] at hrest
        subst rest
        simp at hlength
    | some finish => exact ⟨finish, rfl⟩
  have hpath := IsCyclicOrder.spanningPathOrder start finish rest hfinish hcyclic
  have hclose : layer.Adjacent finish start :=
    hcyclic.2.2.2 start (by simp) finish (by simp [List.getLast?_cons, hfinish])
  exact ⟨start, finish, start :: rest, ⟨hclose.2.1, hclose.1, hclose.2.2.symm⟩, hpath, hlength⟩

/-- Lemma 3.1 in the coordinates of a layer: a proper layer with three positive coordinates has a
Hamilton cycle. -/
theorem short_threeBin_cycle (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) : layer.HasHamiltonCycle := by
  obtain ⟨cyc, hcyc⟩ := short_threeBin_vector_cycle layer hpositive hproper hdimension
  exact hasHamiltonCycle_of_cyclicOrder layer (cyc.map List.ofFn)
    (short_cyclic_of_vector_cycle layer rfl cyc hcyc)
    (by simpa only [List.length_map] using hcyc.2.1)

/-- A Hamilton-connected positive proper layer with at least three coordinates has a Hamilton
cycle: a Hamilton path between the ends of an edge, closed by that edge. -/
theorem hasHamiltonCycle_of_hamiltonConnected (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) (hconnected : layer.HamiltonConnected) :
    layer.HasHamiltonCycle := by
  have hverticesThree := layer.vertices_length_at_least_three hpositive hproper hdimension
  obtain ⟨first, second, tail, hvertices⟩ :
      ∃ first second tail, layer.vertices = first :: second :: tail := by
    rcases hlist : layer.vertices with _ | ⟨first, _ | ⟨second, tail⟩⟩
    · simp [hlist] at hverticesThree
    · simp [hlist] at hverticesThree
    · exact ⟨first, second, tail, rfl⟩
  have hfirst : layer.IsVertex first := by
    change first ∈ layer.vertices
    rw [hvertices]
    simp
  have hsecond : layer.IsVertex second := by
    change second ∈ layer.vertices
    rw [hvertices]
    simp
  have hfirstSecond : first ≠ second := by
    have hnodup := layer.vertices_nodup
    rw [hvertices] at hnodup
    intro hequal
    exact (List.nodup_cons.mp hnodup).1 (by simp [hequal])
  -- Any Hamilton path supplies an edge: its first two vertices.
  obtain ⟨order, horder⟩ := hconnected first second hfirst hsecond hfirstSecond
  rcases horder with ⟨_, _, _, _, horderNodup, hconsecutive, _⟩
  obtain ⟨edgeStart, edgeFinish, rest, rfl⟩ :
      ∃ edgeStart edgeFinish rest, order = edgeStart :: edgeFinish :: rest := by
    have hlength : 3 ≤ order.length := by
      have hperm : order.Perm layer.vertices :=
        (List.perm_ext_iff_of_nodup horderNodup layer.vertices_nodup).2 (by assumption)
      rw [hperm.length_eq]
      exact hverticesThree
    rcases order with _ | ⟨edgeStart, _ | ⟨edgeFinish, rest⟩⟩
    · simp at hlength
    · simp at hlength
    · exact ⟨edgeStart, edgeFinish, rest, rfl⟩
  have hedge : layer.Adjacent edgeStart edgeFinish := hconsecutive.1
  have hedgeNe : edgeStart ≠ edgeFinish := by
    intro hequal
    exact (List.nodup_cons.mp horderNodup).1 (by simp [hequal])
  -- Theorem 1.2 again: a Hamilton path between the ends of that edge, closed by the edge.
  obtain ⟨cycleOrder, hcycleOrder⟩ :=
    hconnected edgeStart edgeFinish hedge.1 hedge.2.1 hedgeNe
  have hcycleLength : 3 ≤ cycleOrder.length := by
    have hperm : cycleOrder.Perm layer.vertices :=
      (List.perm_ext_iff_of_nodup hcycleOrder.2.2.2.2.1 layer.vertices_nodup).2
        hcycleOrder.2.2.2.2.2.2
    rw [hperm.length_eq]
    exact hverticesThree
  exact ⟨edgeStart, edgeFinish, cycleOrder, hedge, hcycleOrder, hcycleLength⟩

/-- **Theorem 1.1 (cycle theorem), by the proof of Section 4.3.** Every positive proper layer of
effective dimension at least three that is not a nontrivial path has a Hamilton cycle: by Lemma 3.1
with three bins, and by Theorem 1.2 and a closing edge with more. -/
theorem theorem_1_1_short
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) (_hnotpath : ¬ layer.IsNontrivialPathLayer) :
    layer.HasHamiltonCycle := by
  by_cases hthree : layer.dimension = 3
  · exact short_threeBin_cycle layer hpositive hproper hthree
  · exact hasHamiltonCycle_of_hamiltonConnected layer hpositive hproper hdimension
      (corollary_1_3_short layer hpositive hproper (by omega))

/-- **Theorem 1.1 (cycle theorem), by the cycle tower.** The statement of `theorem_1_1_short`,
proved by `finalCycleTheorem` (the cycle-tower supplement). -/
theorem theorem_1_1_tower
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) (_hnotpath : ¬ layer.IsNontrivialPathLayer) :
    layer.HasHamiltonCycle := by
  let c : Fin layer.dimension → Nat := fun i => layer.capacity i
  have hdim : Brualdi.RealizationGraph.CycleTheorem.effectiveDimension c = layer.dimension := by
    unfold Brualdi.RealizationGraph.CycleTheorem.effectiveDimension positiveCoordinates
    rw [Finset.filter_eq_self.mpr (fun i _ => hpositive i)]
    simp
  have hcap : Brualdi.RealizationGraph.CycleTheorem.capacity c = layer.totalCapacity := by
    have h := congrArg List.sum
      (short_ofFn_coordinate layer layer.capacities layer.dimension rfl)
    simpa only [List.sum_ofFn, coordinate_capacities, totalCapacity,
      Brualdi.RealizationGraph.CycleTheorem.capacity, c] using h
  obtain ⟨cyc, hcyc⟩ := finalCycleTheorem layer.dimension c layer.rank
    ⟨by rw [hdim]; exact hdimension, hproper.1, by rw [hcap]; exact hproper.2⟩
  exact hasHamiltonCycle_of_cyclicOrder layer (cyc.map List.ofFn)
    (short_cyclic_of_vector_cycle layer rfl cyc hcyc)
    (by simpa only [List.length_map] using hcyc.2.1)

/-- The two proofs above prove the same proposition: by proof irrelevance `rfl` succeeds exactly
when the two statements agree. -/
example : @theorem_1_1_short = @theorem_1_1_tower := rfl

#print axioms short_threeBin_cycle
#print axioms hasHamiltonCycle_of_hamiltonConnected
#print axioms theorem_1_1_short
#print axioms theorem_1_1_tower

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
