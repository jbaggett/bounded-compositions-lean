/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T1

/-!
# Lemma 4.1: four vertices in every proper four-dimensional layer

Cardinality is taken directly on the explicit finset `layerVertices`.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Every rank at most total capacity has a bounded-composition vector. -/
theorem exists_bounded_vector_sum {d : ℕ} (c : Fin d → ℕ) (r : ℕ)
    (hr : r ≤ capacity c) :
    ∃ x : Fin d → ℕ, (∀ i, x i ≤ c i) ∧ ∑ i, x i = r := by
  induction d generalizing r with
  | zero =>
      have hr0 : r = 0 := by
        simpa [capacity] using hr
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · exact fun i => Fin.elim0 i
      · simp [hr0]
  | succ d ih =>
      let z := min r (c 0)
      let c' : Fin d → ℕ := fun i => c i.succ
      have hr' : r - z ≤ capacity c' := by
        rw [capacity, Fin.sum_univ_succ] at hr
        by_cases hrc : r ≤ c 0
        · simp [z, min_eq_left hrc]
        · have hcr : c 0 ≤ r := Nat.le_of_lt (Nat.lt_of_not_ge hrc)
          simpa [z, min_eq_right hcr, capacity, c'] using
            (show r - c 0 ≤ ∑ (i : Fin d), c i.succ by omega)
      obtain ⟨y, hyc, hysum⟩ := ih c' (r - z) hr'
      let x : Fin (d + 1) → ℕ := Fin.cons z y
      refine ⟨x, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact min_le_right r (c 0)
        · exact hyc j
      · rw [Fin.sum_univ_succ]
        change z + ∑ i, y i = r
        rw [hysum]
        exact Nat.add_sub_of_le (min_le_left r (c 0))

/-- Complementing every coordinate injects the complementary explicit layer
into the original layer. -/
theorem card_complementary_layer_le {d : ℕ} (c : Fin d → ℕ) (r : ℕ)
    (hr : r ≤ capacity c) :
    (layerVertices c (capacity c - r)).card ≤ (layerVertices c r).card := by
  let f : {x // x ∈ layerVertices c (capacity c - r)} →
      {x // x ∈ layerVertices c r} := fun x =>
    ⟨fun i => c i - x.1 i, mem_layerVertices_iff.mpr (by
      have hx := mem_layerVertices_iff.mp x.2
      constructor
      · intro i
        exact Nat.sub_le _ _
      · have hadd : (∑ i, (c i - x.1 i)) + ∑ i, x.1 i = ∑ i, c i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact Nat.sub_add_cancel (hx.1 i)
        rw [hx.2] at hadd
        change (∑ i, (c i - x.1 i)) + (capacity c - r) = capacity c at hadd
        change (∑ i, (c i - x.1 i)) = r
        have hradd : r + (capacity c - r) = capacity c := Nat.add_sub_of_le hr
        omega)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val hxy) i
    have hxi := (mem_layerVertices_iff.mp x.2).1 i
    have hyi := (mem_layerVertices_iff.mp y.2).1 i
    dsimp [f] at hi
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- Select four distinct positive-capacity coordinates. -/
private theorem four_positive_coordinates {d : ℕ} {c : Fin d → ℕ}
    (hdim : 4 ≤ effectiveDimension c) :
    ∃ idx : Fin 4 → Fin d, Function.Injective idx ∧ ∀ m, 0 < c (idx m) := by
  let S := positiveCoordinates c
  let lift : Fin 4 → Fin S.card := fun m =>
    ⟨m.1, lt_of_lt_of_le m.2 (by simpa [S, effectiveDimension] using hdim)⟩
  let idx : Fin 4 → Fin d := fun m => (S.equivFin.symm (lift m)).1
  have hlift : Function.Injective lift := by
    intro m n hmn
    apply Fin.ext
    exact congrArg (fun z : Fin S.card => z.1) hmn
  have hidx : Function.Injective idx := by
    intro m n hmn
    apply hlift
    apply S.equivFin.symm.injective
    apply Subtype.ext
    exact hmn
  refine ⟨idx, hidx, ?_⟩
  intro m
  have hm : idx m ∈ S := (S.equivFin.symm (lift m)).2
  simpa [S, positiveCoordinates] using hm

/-- Four vertices in the lower half of a proper layer. -/
private theorem four_vertices_lower_half {d : ℕ} {c : Fin d → ℕ}
    (hdim : 4 ≤ effectiveDimension c) {q : ℕ} (hq : 0 < q)
    (hhalf : 2 * q ≤ capacity c) :
    4 ≤ (layerVertices c q).card := by
  classical
  obtain ⟨idx, hidx, hpos⟩ := four_positive_coordinates hdim
  let I : Finset (Fin d) := Finset.univ.image idx
  have hIcard : I.card = 4 := by
    simpa [I] using Finset.card_image_of_injective Finset.univ hidx
  have hIpos : ∀ i ∈ I, 0 < c i := by
    intro i hi
    change i ∈ Finset.univ.image idx at hi
    rw [Finset.mem_image] at hi
    obtain ⟨m, _, rfl⟩ := hi
    exact hpos m
  let red : Fin d → ℕ := fun i => if i ∈ I then c i - 1 else c i
  have hred_le : ∀ i, red i ≤ c i := by
    intro i
    by_cases hi : i ∈ I <;> simp [red, hi]
  have hred_add : ∀ i, red i + (if i ∈ I then 1 else 0) = c i := by
    intro i
    by_cases hi : i ∈ I
    · simp [red, hi, Nat.sub_add_cancel (hIpos i hi)]
    · simp [red, hi]
  have hsumIndicator : (∑ i, if i ∈ I then 1 else 0) = 4 := by
    simp [hIcard]
  have hsumred : capacity red + 4 = capacity c := by
    rw [← hsumIndicator, capacity, capacity, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hred_add i
  by_cases hq2 : q = 2
  · subst q
    let next : Fin 4 → Fin 4 := ![1, 2, 3, 0]
    have hnext : ∀ m, next m ≠ m := by
      intro m
      fin_cases m <;> decide
    let raw : Fin 4 → Fin d → ℕ := fun m =>
      Pi.single (idx m) 1 + Pi.single (idx (next m)) 1
    have hraw_sum : ∀ m, ∑ i, raw m i = 2 := by
      intro m
      simp [raw, Finset.sum_add_distrib]
    have hraw_bound : ∀ m i, raw m i ≤ c i := by
      intro m i
      have hmn : idx m ≠ idx (next m) := hidx.ne (hnext m).symm
      by_cases him : i = idx m
      · subst i
        simp [raw, hmn.symm]
        exact hpos m
      · by_cases hin : i = idx (next m)
        · subst i
          simp [raw, hmn]
          exact hpos (next m)
        · simp [raw, him, hin]
    let v : Fin 4 → {x // x ∈ layerVertices c 2} := fun m =>
      ⟨raw m, mem_layerVertices_iff.mpr ⟨hraw_bound m, hraw_sum m⟩⟩
    have h01 : idx 0 ≠ idx 1 := hidx.ne (by decide)
    have h02 : idx 0 ≠ idx 2 := hidx.ne (by decide)
    have h03 : idx 0 ≠ idx 3 := hidx.ne (by decide)
    have h12 : idx 1 ≠ idx 2 := hidx.ne (by decide)
    have h13 : idx 1 ≠ idx 3 := hidx.ne (by decide)
    have hv : Function.Injective v := by
      intro m n hmn
      have hfun := congrArg Subtype.val hmn
      fin_cases m <;> fin_cases n
      all_goals try rfl
      all_goals
        exfalso
        have h0 := congrFun hfun (idx 0)
        have h1 := congrFun hfun (idx 1)
        have h2 := congrFun hfun (idx 2)
        have h3 := congrFun hfun (idx 3)
        simp [v, raw, next, h01, h02, h03, h12, h13] at h0 h1 h2 h3
    simpa using Fintype.card_le_of_injective v hv
  · have hqred : q - 1 ≤ capacity red := by
      by_cases hq1 : q = 1
      · omega
      · have hq3 : 3 ≤ q := by omega
        omega
    obtain ⟨y, hyred, hysum⟩ := exists_bounded_vector_sum red (q - 1) hqred
    have hyc : ∀ i, y i ≤ c i := fun i => (hyred i).trans (hred_le i)
    have hroom : ∀ m, y (idx m) < c (idx m) := by
      intro m
      have him : idx m ∈ I := by simp [I]
      have hy := hyred (idx m)
      have hp := hpos m
      simp [red, him] at hy
      omega
    let v : Fin 4 → {x // x ∈ layerVertices c q} := fun m =>
      ⟨raiseAt y (idx m), mem_layerVertices_iff.mpr ⟨by
        intro i
        by_cases hi : idx m = i
        · subst i
          rw [raiseAt_apply_self]
          have := hroom m
          omega
        · rw [raiseAt_apply_of_ne y hi]
          exact hyc i,
        by rw [sum_raiseAt, hysum]; omega⟩⟩
    have hv : Function.Injective v := by
      intro m n hmn
      by_contra hne
      have hidxne : idx m ≠ idx n := hidx.ne hne
      have hfun := congrFun (congrArg Subtype.val hmn) (idx m)
      simp [v, raiseAt_apply_self, raiseAt_apply_of_ne y hidxne.symm] at hfun
    simpa using Fintype.card_le_of_injective v hv

/-- **Lemma 4.1 (four vertices).** If at least four capacities are positive,
every proper bounded-composition layer has at least four vertices. -/
theorem four_vertices {d : ℕ} {c : Fin d → ℕ}
    (hdim : 4 ≤ effectiveDimension c) {r : ℕ}
    (hr0 : 0 < r) (hrC : r < capacity c) :
    4 ≤ (layerVertices c r).card := by
  by_cases hhalf : 2 * r ≤ capacity c
  · exact four_vertices_lower_half hdim hr0 hhalf
  · have hrle : r ≤ capacity c := Nat.le_of_lt hrC
    have hq0 : 0 < capacity c - r := Nat.sub_pos_of_lt hrC
    have hqhalf : 2 * (capacity c - r) ≤ capacity c := by omega
    exact (four_vertices_lower_half hdim hq0 hqhalf).trans
      (card_complementary_layer_le c r hrle)

#print axioms exists_bounded_vector_sum
#print axioms card_complementary_layer_le
#print axioms four_vertices

end Brualdi.RealizationGraph.CycleTheorem
