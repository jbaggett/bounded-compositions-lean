/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.ShortAssembly
import BrualdiLean.RealizationGraph.CycleTheorem.ThreeBinCycle
import BrualdiLean.RealizationGraph.CycleTheorem.LiftBasics
import BrualdiLean.RealizationGraph.TraversalT2.UnblockedPartners

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open Brualdi.RealizationGraph.CycleTheorem

/-- The list and finite-function representations have the same vertex predicate. -/
theorem short_vector_vertex (layer : BoundedCompositionLayer) {n : Nat}
    (hdim : layer.dimension = n) (x : Fin n → Nat) :
    layer.IsVertex (List.ofFn x) ↔ InLayer (fun i : Fin n => layer.capacity i) layer.rank x := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i
      have h := layer.coordinate_le_capacity_of_isVertex (List.ofFn x)
        ⟨i.val, by rw [hdim]; exact i.isLt⟩ hx
      simpa only [coordinate_ofFn] using h
    · simpa only [List.sum_ofFn] using ((layer.isVertex_iff_forall₂ _).mp hx).2
  · rintro ⟨hbound, hsum⟩
    rw [isVertex_iff_forall₂]
    refine ⟨?_, by simpa only [List.sum_ofFn] using hsum⟩
    rw [List.forall₂_iff_get]
    refine ⟨by simpa only [List.length_ofFn, dimension] using hdim.symm, ?_⟩
    intro i hi hj
    have h := hbound ⟨i, by simpa using hi⟩
    change x ⟨i, _⟩ ≤ layer.capacities.getD i 0 at h
    rw [List.getD_eq_getElem _ _ hj] at h
    simpa only [List.get_eq_getElem, List.getElem_ofFn] using h

theorem short_vector_transfer (layer : BoundedCompositionLayer) {n : Nat}
    (hdim : layer.dimension = n) (x y : Fin n → Nat) (h : DirectedUnitTransfer x y) :
    layer.UnitTransfer (List.ofFn x) (List.ofFn y) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := h
  apply (unitTransfer_iff_fin layer hdim _ _).mpr
  refine ⟨i, j, hij, by simpa using hi, by simpa using hj, ?_⟩
  intro k
  by_cases hki : k = i
  · exact Or.inl hki
  by_cases hkj : k = j
  · exact Or.inr (Or.inl hkj)
  · exact Or.inr (Or.inr (by simpa using (hrest k hki hkj).symm))

/-- Transport a selected Hamilton cycle, including its closing edge and full population. -/
theorem short_cyclic_of_vector_cycle (layer : BoundedCompositionLayer) {n : Nat}
    (hdim : layer.dimension = n) (cyc : List (Fin n → Nat))
    (hcyc : IsHamiltonCycle (Gamma (fun i : Fin n => layer.capacity i) layer.rank) cyc) :
    layer.IsCyclicOrder (cyc.map List.ofFn) := by
  have hspan : ∀ w, w ∈ cyc.map List.ofFn ↔ layer.IsVertex w := by
    intro w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (short_vector_vertex layer hdim x).mpr
        (mem_layerVertices_iff.mp ((hcyc.2.2.1 x).mp hx))
    · intro hw
      let x : Fin n → Nat := fun i => layer.coordinate w i
      have hxeq : List.ofFn x = w := short_ofFn_coordinate layer w n
        ((layer.isVertex_length w hw).trans hdim)
      have hx := (short_vector_vertex layer hdim x).mp (hxeq.symm ▸ hw)
      exact List.mem_map.mpr ⟨x, (hcyc.2.2.1 x).mpr (mem_layerVertices_iff.mpr hx), hxeq⟩
  have hadj : ∀ p, p ∈ cyclePairs (cyc.map List.ofFn) → layer.Adjacent p.1 p.2 := by
    intro p hp
    rw [cyclePairs_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hends : q.1 ∈ cyc ∧ q.2 ∈ cyc.rotate 1 := by
      apply List.of_mem_zip
      simpa only [cyclePairs_eq_zipWith_rotate, ← List.zip_eq_zipWith] using hq
    refine ⟨(hspan _).mp (List.mem_map.mpr ⟨q.1, hends.1, rfl⟩),
      (hspan _).mp (List.mem_map.mpr ⟨q.2, List.mem_rotate.mp hends.2, rfl⟩),
      Or.inl (short_vector_transfer layer hdim _ _ (hcyc.2.2.2 q hq))⟩
  refine ⟨hcyc.1.map ?_, ?_, hspan, ?_⟩
  · intro x y he
    funext i
    have h := congrArg (fun w => layer.coordinate w i) he
    simpa only [coordinate_ofFn] using h
  · cases horder : cyc.map List.ofFn with
    | nil => exact List.IsChain.nil
    | cons x xs =>
        apply isChain_of_cyclePairs_adj x xs
        simpa only [horder] using hadj
  · intro first hfirst last hlast
    cases horder : cyc.map List.ofFn with
    | nil => simp [horder] at hfirst
    | cons x xs =>
        have hfirstEq : x = first := by simpa [horder] using hfirst
        subst first
        have hlastEq : xs.getLast?.getD x = last := by
          cases hxs : xs.getLast? <;>
            simpa [horder, List.getLast?_cons, hxs] using hlast
        rw [← hlastEq]
        apply close_of_cyclePairs_adj x xs
        simpa only [horder] using hadj

/-- Delete either incident cycle edge at the prescribed start. -/
theorem short_two_ends_of_cyclic (layer : BoundedCompositionLayer) (order : List Vertex)
    (hcyclic : layer.IsCyclicOrder order) (hlength : 3 ≤ order.length)
    (terminal : Vertex) (hterminal : layer.IsVertex terminal) :
    ∃ first second, first ≠ second ∧ first ≠ terminal ∧ second ≠ terminal ∧
      layer.HasSpanningPath terminal first ∧ layer.HasSpanningPath terminal second := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hcyclic.2.2.1 terminal).mpr hterminal)
  have hrotated : layer.IsCyclicOrder (terminal :: (post ++ pre)) :=
    hcyclic.rotate pre (terminal :: post)
  have hrestLength : 2 ≤ (post ++ pre).length := by
    simp only [List.length_append, List.length_cons] at hlength ⊢
    omega
  generalize post ++ pre = rest at hrotated hrestLength
  rcases rest with _ | ⟨next, _ | ⟨middle, tail⟩⟩
  · simp at hrestLength
  · simp at hrestLength
  obtain ⟨previous, hprevious⟩ : ∃ previous, (middle :: tail).getLast? = some previous := by
    cases hcase : (middle :: tail).getLast? with
    | none => simp at hcase
    | some previous => exact ⟨previous, rfl⟩
  have hpreviousMem : previous ∈ middle :: tail := List.mem_of_getLast? hprevious
  have hforward := IsCyclicOrder.spanningPathOrder terminal previous (next :: middle :: tail)
    (by rw [List.getLast?_cons_cons]; exact hprevious) hrotated
  have hreversed : layer.IsCyclicOrder (terminal :: (next :: middle :: tail).reverse) := by
    have h := hrotated.reverse
    rw [List.reverse_cons] at h
    exact IsCyclicOrder.rotate _ [terminal] h
  have hbackward := IsCyclicOrder.spanningPathOrder terminal next
    (next :: middle :: tail).reverse (by simp) hreversed
  refine ⟨previous, next, ?_, ?_, ?_, ⟨_, hforward⟩, ⟨_, hbackward⟩⟩
  · rintro rfl
    exact (List.nodup_cons.mp (List.nodup_cons.mp hrotated.1).2).1 hpreviousMem
  · rintro rfl
    exact (List.nodup_cons.mp hrotated.1).1 (List.mem_cons_of_mem _ hpreviousMem)
  · rintro rfl
    exact (List.nodup_cons.mp hrotated.1).1 (by simp)

/-- Lemma 3.1 of the paper (`threeBin_hamiltonCycle`) in the coordinates of a layer with three
displayed coordinates. -/
theorem short_threeBin_vector_cycle (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    Brualdi.RealizationGraph.CycleTheorem.HasHamiltonCycle
      (fun i : Fin layer.dimension => layer.capacity i) layer.rank := by
  have hcap : Brualdi.RealizationGraph.CycleTheorem.capacity
      (fun i : Fin layer.dimension => layer.capacity i) = layer.totalCapacity := by
    have h := congrArg List.sum
      (short_ofFn_coordinate layer layer.capacities layer.dimension rfl)
    simpa only [List.sum_ofFn, coordinate_capacities, totalCapacity,
      Brualdi.RealizationGraph.CycleTheorem.capacity] using h
  exact hasHamiltonCycle_of_dimension_three layer.dimension _ hdimension hpositive
    layer.rank hproper.1 (by rw [hcap]; exact hproper.2)

/-- The three-bin input of Section 4: by Lemma 3.1 a three-bin half has a Hamilton cycle, and
deleting either cycle edge at the prescribed start leaves a Hamilton path. -/
theorem threeBinTwoEnds : ThreeBinTwoEndsStatement := by
  intro layer start hpositive hproper hdimension hstart
  obtain ⟨cyc, hcyc⟩ := short_threeBin_vector_cycle layer hpositive hproper hdimension
  exact short_two_ends_of_cyclic layer (cyc.map List.ofFn)
    (short_cyclic_of_vector_cycle layer rfl cyc hcyc)
    (by simpa only [List.length_map] using hcyc.2.1) start hstart

/-- **Theorem 1.2**, by the proof of Section 4: Hamilton-connectedness in every dimension at
least four. -/
theorem corollary_1_3_short (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 4 ≤ layer.dimension) : layer.HamiltonConnected := by
  intro left right hleft hright hne
  exact higherDimensionalReduction
    (shortFourDimensionalAssembly threeBinTwoEnds fourDimensionalUnitDifference)
    layer left right hpositive hproper hdimension hleft hright hne

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
