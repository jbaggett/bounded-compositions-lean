/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.Definitions

/-!
# T1: local continuation of perimeter edges

The main theorem is the constructive four-case proof of Lemma 2.1 in
`t1_t2_attack.md` (equivalently Lemma 6.1's local step in
`independent_cycle_attack.md`).
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Add one unit in coordinate `i`. -/
def raiseAt {d : ℕ} (x : Fin d → ℕ) (i : Fin d) : Fin d → ℕ :=
  x + Pi.single i 1

@[simp]
theorem raiseAt_apply_self {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    raiseAt x i i = x i + 1 := by
  simp [raiseAt]

theorem raiseAt_apply_of_ne {d : ℕ} (x : Fin d → ℕ) {i j : Fin d}
    (hij : i ≠ j) : raiseAt x i j = x j := by
  simp [raiseAt, hij]

theorem sum_raiseAt {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    ∑ k, raiseAt x i k = (∑ k, x k) + 1 := by
  simp [raiseAt, Finset.sum_add_distrib]

theorem lessDot_raiseAt {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    LessDot x (raiseAt x i) := by
  refine ⟨i, raiseAt_apply_self x i, ?_⟩
  intro j hji
  exact raiseAt_apply_of_ne x hji.symm

/-- Raising the same coordinate at both endpoints preserves a unit-transfer
edge. -/
theorem directedUnitTransfer_raiseAt {d : ℕ} {x y : Fin d → ℕ}
    (hxy : DirectedUnitTransfer x y) (k : Fin d) :
    DirectedUnitTransfer (raiseAt x k) (raiseAt y k) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := hxy
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · by_cases hki : k = i
    · subst k
      simp only [raiseAt_apply_self]
      omega
    · rw [raiseAt_apply_of_ne y hki, raiseAt_apply_of_ne x hki]
      exact hi
  · by_cases hkj : k = j
    · subst k
      simp only [raiseAt_apply_self]
      omega
    · rw [raiseAt_apply_of_ne x hkj, raiseAt_apply_of_ne y hkj]
      exact hj
  · intro l hli hlj
    by_cases hkl : k = l
    · subst k
      simp only [raiseAt_apply_self]
      rw [hrest l hli hlj]
    · rw [raiseAt_apply_of_ne y hkl, raiseAt_apply_of_ne x hkl]
      exact hrest l hli hlj

/-- Raising a feasible layer vector in a coordinate that has room produces
a feasible vector one rank higher. -/
theorem raiseAt_inLayer {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {x : Fin d → ℕ} (hx : InLayer c r x) (i : Fin d) (hi : x i < c i) :
    InLayer c (r + 1) (raiseAt x i) := by
  constructor
  · intro k
    by_cases hik : i = k
    · subst k
      rw [raiseAt_apply_self]
      omega
    · rw [raiseAt_apply_of_ne x hik]
      exact hx.1 k
  · rw [sum_raiseAt, hx.2]

/-- Three pairwise distinct indices exhaust `Fin 3`. -/
theorem fin_three_eq_one_of_pairwise_ne {i j k l : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  by_cases hli : l = i
  · exact Or.inl hli
  by_cases hlj : l = j
  · exact Or.inr (Or.inl hlj)
  right
  right
  apply Fin.ext
  have hijv : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hikv : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
  have hjkv : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  have hliv : l.1 ≠ i.1 := fun h => hli (Fin.ext h)
  have hljv : l.1 ≠ j.1 := fun h => hlj (Fin.ext h)
  omega

/-- The common-raise construction used in the first three cases. -/
private theorem common_raise_continuation {a : Fin 3 → ℕ} {s : ℕ}
    (e : LayerEdge a s) (hxy : DirectedUnitTransfer e.left e.right)
    (l k : Fin 3) (hxl : e.left l < a l) (hyl : e.right l < a l)
    (hfacet : (raiseAt e.left l k = 0 ∧ raiseAt e.right l k = 0) ∨
      (raiseAt e.left l k = a k ∧ raiseAt e.right l k = a k)) :
    ∃ f : LayerEdge a (s + 1), PerimeterEdge f ∧ EdgeCompatible e f := by
  have hx := mem_layerVertices_iff.mp e.left_mem
  have hy := mem_layerVertices_iff.mp e.right_mem
  let f : LayerEdge a (s + 1) :=
    { left := raiseAt e.left l
      right := raiseAt e.right l
      left_mem := mem_layerVertices_iff.mpr (raiseAt_inLayer hx l hxl)
      right_mem := mem_layerVertices_iff.mpr (raiseAt_inLayer hy l hyl)
      adjacent := directedUnitTransfer_raiseAt hxy l }
  refine ⟨f, ?_, ?_⟩
  · exact ⟨k, hfacet⟩
  · left
    exact ⟨lessDot_raiseAt e.left l, lessDot_raiseAt e.right l⟩

/-- **T1 local continuation (Lemma 2.1 / Lemma 6.1 local step).**
Every perimeter edge of a positive three-coordinate layer at rank
`s ≤ C-2` has a compatible perimeter edge at rank `s+1`. -/
theorem perimeterEdge_continuation {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : s ≤ capacity a - 2) (e : LayerEdge a s)
    (heper : PerimeterEdge e) :
    ∃ f : LayerEdge a (s + 1), PerimeterEdge f ∧ EdgeCompatible e f := by
  obtain ⟨k, hfacet⟩ := heper
  have hx := mem_layerVertices_iff.mp e.left_mem
  have hy := mem_layerVertices_iff.mp e.right_mem
  have hxy : DirectedUnitTransfer e.left e.right := e.adjacent
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := hxy
  have hkxy : e.left k = e.right k := by
    rcases hfacet with hlo | hhi
    · omega
    · omega
  have hki : k ≠ i := by
    intro h
    subst k
    omega
  have hkj : k ≠ j := by
    intro h
    subst k
    omega
  have hik : i ≠ k := hki.symm
  have hjk : j ≠ k := hkj.symm
  rcases hfacet with hlo | hhi
  · by_cases hak : a k = 1
    · have hxk : e.left k < a k := by omega
      have hyk : e.right k < a k := by omega
      exact common_raise_continuation e e.adjacent k k hxk hyk
        (Or.inr ⟨by simp [raiseAt_apply_self, hlo, hak],
          by simp [raiseAt_apply_self, hlo, hak]⟩)
    · have hakgt : 1 < a k := by
        have := ha k
        omega
      by_cases hroom : e.right i < a i
      · have hxroom : e.left i < a i := by omega
        exact common_raise_continuation e e.adjacent i k hxroom hroom
          (Or.inl ⟨by rw [raiseAt_apply_of_ne e.left hik]; exact hlo.1,
            by rw [raiseAt_apply_of_ne e.right hik]; exact hlo.2⟩)
      · by_cases hroom' : e.left j < a j
        · have hyroom : e.right j < a j := by omega
          exact common_raise_continuation e e.adjacent j k hroom' hyroom
            (Or.inl ⟨by rw [raiseAt_apply_of_ne e.left hjk]; exact hlo.1,
              by rw [raiseAt_apply_of_ne e.right hjk]; exact hlo.2⟩)
        · have hyicap : e.right i = a i := by
            have := hy.1 i
            omega
          have hxjcap : e.left j = a j := by
            have := hx.1 j
            omega
          have hxkroom : e.left k < a k := by omega
          have hyjroom : e.right j < a j := by omega
          let X := raiseAt e.left k
          let Y := raiseAt e.right j
          have hXin : InLayer a (s + 1) X := raiseAt_inLayer hx k hxkroom
          have hYin : InLayer a (s + 1) Y := raiseAt_inLayer hy j hyjroom
          have hXY : DirectedUnitTransfer X Y := by
            refine ⟨i, k, hik, ?_, ?_, ?_⟩
            · rw [show Y i = e.right i by
                    exact raiseAt_apply_of_ne e.right hij.symm,
                  show X i = e.left i by
                    exact raiseAt_apply_of_ne e.left hki]
              exact hi
            · simp only [X, raiseAt_apply_self]
              rw [show Y k = e.right k by
                    exact raiseAt_apply_of_ne e.right hjk]
              omega
            · intro l hli hlk
              have hlj : l = j := by
                rcases fin_three_eq_one_of_pairwise_ne (l := l) hij hik hjk with
                  rfl | rfl | rfl
                · exact (hli rfl).elim
                · rfl
                · exact (hlk rfl).elim
              subst l
              simp only [Y, raiseAt_apply_self]
              rw [show X j = e.left j by
                    exact raiseAt_apply_of_ne e.left hkj]
              exact hj.symm
          let f : LayerEdge a (s + 1) :=
            { left := X
              right := Y
              left_mem := mem_layerVertices_iff.mpr hXin
              right_mem := mem_layerVertices_iff.mpr hYin
              adjacent := hXY }
          refine ⟨f, ?_, ?_⟩
          · refine ⟨j, Or.inr ?_⟩
            constructor
            · change X j = a j
              rw [show X j = e.left j by
                    exact raiseAt_apply_of_ne e.left hkj]
              exact hxjcap
            · change Y j = a j
              simp only [Y, raiseAt_apply_self]
              omega
          · left
            exact ⟨lessDot_raiseAt e.left k, lessDot_raiseAt e.right j⟩
  · by_cases hroom : e.right i < a i
    · have hxroom : e.left i < a i := by omega
      exact common_raise_continuation e e.adjacent i k hxroom hroom
        (Or.inr ⟨by rw [raiseAt_apply_of_ne e.left hik]; exact hhi.1,
          by rw [raiseAt_apply_of_ne e.right hik]; exact hhi.2⟩)
    · by_cases hroom' : e.left j < a j
      · have hyroom : e.right j < a j := by omega
        exact common_raise_continuation e e.adjacent j k hroom' hyroom
          (Or.inr ⟨by rw [raiseAt_apply_of_ne e.left hjk]; exact hhi.1,
            by rw [raiseAt_apply_of_ne e.right hjk]; exact hhi.2⟩)
      · have hyicap : e.right i = a i := by
          have := hy.1 i
          omega
        have hxjcap : e.left j = a j := by
          have := hx.1 j
          omega
        have hacap : a = raiseAt e.right j := by
          funext l
          rcases fin_three_eq_one_of_pairwise_ne (l := l) hij hik hjk with
            rfl | rfl | rfl
          · rw [raiseAt_apply_of_ne e.right hij.symm]
            exact hyicap.symm
          · rw [raiseAt_apply_self]
            omega
          · rw [raiseAt_apply_of_ne e.right hjk]
            omega
        have hCs : capacity a = s + 1 := by
          rw [hacap, capacity, sum_raiseAt, hy.2]
        have hC3 : 3 ≤ capacity a := by
          rw [capacity, Fin.sum_univ_three]
          have h0 := ha 0
          have h1 := ha 1
          have h2 := ha 2
          omega
        omega

#print axioms raiseAt_apply_self
#print axioms raiseAt_apply_of_ne
#print axioms sum_raiseAt
#print axioms lessDot_raiseAt
#print axioms directedUnitTransfer_raiseAt
#print axioms raiseAt_inLayer
#print axioms fin_three_eq_one_of_pairwise_ne
#print axioms perimeterEdge_continuation

end Brualdi.RealizationGraph.CycleTheorem
