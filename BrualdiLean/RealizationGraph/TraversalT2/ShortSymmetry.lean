/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- Reindex a word by an arbitrary permutation of its coordinates. -/
def shortPermuteWord {n : Nat} (e : Equiv.Perm (Fin n)) (w : Vertex) : Vertex :=
  List.ofFn fun i => w.getD (e i).val 0

@[simp] theorem shortPermuteWord_coordinate {n : Nat} (e : Equiv.Perm (Fin n))
    (layer : BoundedCompositionLayer) (w : Vertex) (i : Fin n) :
    layer.coordinate (shortPermuteWord e w) i = layer.coordinate w (e i) := by
  simp [shortPermuteWord, coordinate, List.getD_eq_getElem]

theorem short_ofFn_coordinate (layer : BoundedCompositionLayer) (w : Vertex)
    (n : Nat) (hw : w.length = n) :
    List.ofFn (fun i : Fin n => layer.coordinate w i) = w := by
  apply List.ext_getElem
  · simpa using hw.symm
  · intro i hi hj
    simp [coordinate, List.getD_eq_getElem, hj]

theorem shortPermuteWord_inverse {n : Nat} (e : Equiv.Perm (Fin n))
    (w : Vertex) (hw : w.length = n) :
    shortPermuteWord e.symm (shortPermuteWord e w) = w := by
  have h : shortPermuteWord e.symm (shortPermuteWord e w) =
      List.ofFn (fun i : Fin n => w.getD i 0) := by
    apply congrArg List.ofFn
    funext i
    change (shortLayerDummy.coordinate (shortPermuteWord e w) (e.symm i)) = _
    rw [shortPermuteWord_coordinate, e.apply_symm_apply]
    rfl
  rw [h]
  exact short_ofFn_coordinate ⟨[], 0⟩ w n hw
where shortLayerDummy : BoundedCompositionLayer := ⟨[], 0⟩

theorem shortPermuteWord_sum {n : Nat} (e : Equiv.Perm (Fin n))
    (w : Vertex) (hw : w.length = n) : (shortPermuteWord e w).sum = w.sum := by
  rw [shortPermuteWord, List.sum_ofFn, Equiv.sum_comp e (fun i => w.getD i 0)]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (short_ofFn_coordinate ⟨[], 0⟩ w n hw)

theorem shortPermuteWord_vertex {n : Nat} (e : Equiv.Perm (Fin n))
    (source target : BoundedCompositionLayer) (hs : source.dimension = n)
    (ht : target.dimension = n) (hc : ∀ i : Fin n, target.capacity i = source.capacity (e i))
    (hr : target.rank = source.rank) (w : Vertex) (hw : source.IsVertex w) :
    target.IsVertex (shortPermuteWord e w) := by
  rw [isVertex_iff_forall₂]
  refine ⟨?_, (shortPermuteWord_sum e w ((source.isVertex_length w hw).trans hs)).trans ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [shortPermuteWord, ← ht, dimension], ?_⟩
    intro k hk hk'
    let i : Fin n := ⟨k, by simpa [shortPermuteWord] using hk⟩
    have hbound := source.coordinate_le_capacity_of_isVertex w
      ⟨(e i).val, by rw [hs]; exact (e i).isLt⟩ hw
    change source.coordinate w (e i) ≤ source.capacity (e i) at hbound
    rw [← hc i] at hbound
    change w.getD (e i).val 0 ≤ target.capacities.getD k 0 at hbound
    rw [List.getD_eq_getElem _ _ hk'] at hbound
    simpa only [shortPermuteWord, List.get_eq_getElem, List.getElem_ofFn] using hbound
  · exact ((source.isVertex_iff_forall₂ w).mp hw).2.trans hr.symm

theorem shortPermuteWord_transfer {n : Nat} (e : Equiv.Perm (Fin n))
    (source target : BoundedCompositionLayer) (hs : source.dimension = n)
    (ht : target.dimension = n) (v w : Vertex) (h : source.UnitTransfer v w) :
    target.UnitTransfer (shortPermuteWord e v) (shortPermuteWord e w) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := (unitTransfer_iff_fin source hs v w).mp h
  apply (unitTransfer_iff_fin target ht _ _).mpr
  refine ⟨e.symm i, e.symm j, fun he => hij (e.symm.injective he), ?_, ?_, ?_⟩
  · simp only [shortPermuteWord_coordinate, Equiv.apply_symm_apply]
    exact hi
  · simp only [shortPermuteWord_coordinate, Equiv.apply_symm_apply]
    exact hj
  · intro k
    rcases hrest (e k) with hi' | hj' | he
    · left; exact (Equiv.eq_symm_apply e).mpr hi'
    · right; left; exact (Equiv.eq_symm_apply e).mpr hj'
    · right; right
      simp only [shortPermuteWord_coordinate]
      exact he

/-- Coordinate permutations give a graph isomorphism in every dimension. -/
def shortPermutationIso {n : Nat} (e : Equiv.Perm (Fin n))
    (source target : BoundedCompositionLayer) (hs : source.dimension = n)
    (ht : target.dimension = n) (hc : ∀ i : Fin n, target.capacity i = source.capacity (e i))
    (hr : target.rank = source.rank) : LayerGraphIso source target where
  map := shortPermuteWord e
  inv := shortPermuteWord e.symm
  map_vertex := shortPermuteWord_vertex e source target hs ht hc hr
  inv_vertex := shortPermuteWord_vertex e.symm target source ht hs
    (fun i => by simpa using (hc (e.symm i)).symm) hr.symm
  left_inv := fun w hw => shortPermuteWord_inverse e w ((source.isVertex_length w hw).trans hs)
  right_inv := fun w hw => by
    simpa using shortPermuteWord_inverse e.symm w ((target.isVertex_length w hw).trans ht)
  adjacent_iff := by
    intro v w hv hw
    have hvi := shortPermuteWord_inverse e v ((source.isVertex_length v hv).trans hs)
    have hwi := shortPermuteWord_inverse e w ((source.isVertex_length w hw).trans hs)
    constructor
    · rintro ⟨_, _, h | h⟩
      · exact ⟨hv, hw, Or.inl (by simpa [hvi, hwi] using
          shortPermuteWord_transfer e.symm target source ht hs _ _ h)⟩
      · exact ⟨hv, hw, Or.inr (by simpa [hvi, hwi] using
          shortPermuteWord_transfer e.symm target source ht hs _ _ h)⟩
    · rintro ⟨_, _, h⟩
      refine ⟨shortPermuteWord_vertex e source target hs ht hc hr v hv,
        shortPermuteWord_vertex e source target hs ht hc hr w hw, ?_⟩
      exact h.imp (shortPermuteWord_transfer e source target hs ht v w)
        (shortPermuteWord_transfer e source target hs ht w v)

theorem short_exists_greater (layer : BoundedCompositionLayer) (v w : Vertex)
    (hv : layer.IsVertex v) (hw : layer.IsVertex w) (hne : v ≠ w) :
    ∃ i : Fin layer.dimension, layer.coordinate w i < layer.coordinate v i := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := exists_separating_coordinate_arbitrary layer v w hv hw hne
  have hlt : ∑ i : Fin layer.dimension, layer.coordinate v i <
      ∑ i : Fin layer.dimension, layer.coordinate w i :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, by have := h i; omega⟩
  rw [← List.sum_ofFn, ← List.sum_ofFn,
    short_ofFn_coordinate layer v _ (layer.isVertex_length v hv),
    short_ofFn_coordinate layer w _ (layer.isVertex_length w hw)] at hlt
  have hvsum := ((layer.isVertex_iff_forall₂ v).mp hv).2
  have hwsum := ((layer.isVertex_iff_forall₂ w).mp hw).2
  omega

/-- Put two distinct selected coordinates first, retaining a full permutation. -/
theorem short_permutation_first_two (i j : Fin 4) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j := by
  let e0 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hj0 : e0.symm j ≠ 0 := by
    intro h
    have he := congrArg e0 h
    have : j = i := by simpa [e0] using he
    exact hij this.symm
  refine ⟨(Equiv.swap 1 (e0.symm j)).trans e0, ?_, ?_⟩
  · change e0 (Equiv.swap 1 (e0.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm]
    simp [e0]
  · simp

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
