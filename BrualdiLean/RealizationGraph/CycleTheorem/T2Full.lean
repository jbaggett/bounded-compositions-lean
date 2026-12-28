/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2SameGap
import BrualdiLean.RealizationGraph.CycleTheorem.Statements

/-!
# Theorem 4.1: two prescribed perimeter edges

Choose a row coordinate different from one fixed-facet coordinate of each
prescribed perimeter edge.  Both edges then cross a row gap, and the proved
different-gap or same-gap theorem applies.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def standardRowFrame0 : RowFrame where
  rowCoord := 0
  horizontalCoord := 1
  remainingCoord := 2
  row_ne_horizontal := by decide
  row_ne_remaining := by decide
  horizontal_ne_remaining := by decide

def standardRowFrame1 : RowFrame where
  rowCoord := 1
  horizontalCoord := 0
  remainingCoord := 2
  row_ne_horizontal := by decide
  row_ne_remaining := by decide
  horizontal_ne_remaining := by decide

def standardRowFrame2 : RowFrame where
  rowCoord := 2
  horizontalCoord := 0
  remainingCoord := 1
  row_ne_horizontal := by decide
  row_ne_remaining := by decide
  horizontal_ne_remaining := by decide

theorem exists_rowFrame_avoiding (i j : Fin 3) :
    ∃ F : RowFrame, F.rowCoord ≠ i ∧ F.rowCoord ≠ j := by
  fin_cases i <;> fin_cases j
  · exact ⟨standardRowFrame1, by decide, by decide⟩
  · exact ⟨standardRowFrame2, by decide, by decide⟩
  · exact ⟨standardRowFrame1, by decide, by decide⟩
  · exact ⟨standardRowFrame2, by decide, by decide⟩
  · exact ⟨standardRowFrame0, by decide, by decide⟩
  · exact ⟨standardRowFrame0, by decide, by decide⟩
  · exact ⟨standardRowFrame1, by decide, by decide⟩
  · exact ⟨standardRowFrame0, by decide, by decide⟩
  · exact ⟨standardRowFrame0, by decide, by decide⟩

theorem crossesSomeRowGap_of_fixedFacet {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (e : LayerEdge a s) (k : Fin 3)
    (hfacet : (e.left k = 0 ∧ e.right k = 0) ∨
      (e.left k = a k ∧ e.right k = a k))
    (hrk : F.rowCoord ≠ k) :
    ∃ p, CrossesRowGap F p e := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := e.adjacent
  have hkeq : e.left k = e.right k := by
    rcases hfacet with h | h <;> omega
  have hik : i ≠ k := by
    intro h
    subst i
    omega
  have hjk : j ≠ k := by
    intro h
    subst j
    omega
  have hrow : F.rowCoord = i ∨ F.rowCoord = j := by
    rcases fin_three_eq_one_of_pairwise_ne (i := i) (j := j) (k := k)
      (l := F.rowCoord) hij hik hjk with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hrk h).elim
  rcases hrow with hrow | hrow
  · refine ⟨e.left F.rowCoord, Or.inl ⟨rfl, ?_⟩⟩
    rw [hrow]
    omega
  · refine ⟨e.right F.rowCoord, Or.inr ⟨rfl, ?_⟩⟩
    rw [hrow]
    omega

theorem t2Statement : T2Statement := by
  intro a ha s hs hsc e f heper hfper hne
  have heper' := heper
  have hfper' := hfper
  obtain ⟨ke, hke⟩ := heper
  obtain ⟨kf, hkf⟩ := hfper
  obtain ⟨F, hFke, hFkf⟩ := exists_rowFrame_avoiding ke kf
  obtain ⟨p, hep⟩ := crossesSomeRowGap_of_fixedFacet F e ke hke hFke
  obtain ⟨q, hfq⟩ := crossesSomeRowGap_of_fixedFacet F f kf hkf hFkf
  by_cases hpq : p = q
  · subst q
    exact t2SameGap a ha s hs hsc e f heper' hfper' hne F p hep hfq
  · exact t2DifferentGaps a ha s hs hsc e f heper' hfper' hne
      F p q hep hfq hpq

#print axioms exists_rowFrame_avoiding
#print axioms crossesSomeRowGap_of_fixedFacet
#print axioms t2Statement

end Brualdi.RealizationGraph.CycleTheorem
