/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.IntervalSplice

/-!
# Stable-lift scheduling foundations

This file kernel-checks the interval (T2.2) of the cycle-tower supplement and
the compatibility of two translated copies of one old edge.  These are the two foundations
needed by both buffer-lifting lemmas.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def bufferScheduleLo (A r : ℕ) : ℕ := max 1 (r - A + 1)
def bufferScheduleHi (C r : ℕ) : ℕ := min (C - 1) r

/-- The interval `J_r`, (T2.2) of the cycle-tower supplement, is nonempty, at both ends. -/
theorem buffer_schedule_nonempty {C A r : ℕ} (hC : 1 < C) (hA : 0 < A)
    (hr0 : 0 < r) (hrT : r + 1 < C + A) :
    bufferScheduleLo A r ≤ bufferScheduleHi C r := by
  simp only [bufferScheduleLo, bufferScheduleHi]
  omega

/-- A numeric choice in `J_r` is an old proper rank feasible in both target
layers `r` and `r+1`.  This records the endpoint arithmetic at both ends. -/
theorem buffer_schedule_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (hA : 0 < A) (hr0 : 0 < r)
    (hrT : r + 1 < capacity c + A)
    (hsLo : bufferScheduleLo A r ≤ s)
    (hsHi : s ≤ bufferScheduleHi (capacity c) r) :
    OldRankFeasible tw A r s ∧ OldRankFeasible tw A (r + 1) s := by
  have hC := tw.capacity_nontrivial
  simp only [bufferScheduleLo, bufferScheduleHi] at hsLo hsHi
  constructor
  · refine ⟨by omega, by omega, by omega, ?_⟩
    omega
  · refine ⟨by omega, by omega, by omega, ?_⟩
    omega

/-- In the backward schedule of 4.3 every nonfinal list has at least two
numeric choices. -/
theorem buffer_schedule_two_choices {C A r : ℕ} (hC : 2 < C) (hA : 1 < A)
    (hr : 3 ≤ r) (hrT : r + 2 < C + A) :
    bufferScheduleLo A r < bufferScheduleHi C r := by
  simp only [bufferScheduleLo, bufferScheduleHi]
  omega

/-- The last list in the backward schedule is the singleton `{C-1}`. -/
theorem buffer_schedule_final {C A : ℕ} (hC : 1 < C) (hA : 0 < A) :
    bufferScheduleLo A (C + A - 2) = C - 1 ∧
      bufferScheduleHi C (C + A - 2) = C - 1 := by
  simp only [bufferScheduleLo, bufferScheduleHi]
  omega

/-- Corresponding copies of one old edge in adjacent new-coordinate slabs
are compatible.  This is the translate-compatibility check used in 4.2 and
in the numeric part of 4.3. -/
theorem translatedOldEdge_compatible_succ {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ}
    (hr : OldRankFeasible tw A r s)
    (hr1 : OldRankFeasible tw A (r + 1) s)
    (e : LayerEdge c s) :
    EdgeCompatible (translatedOldEdge tw hr e)
      (translatedOldEdge tw hr1 e) := by
  left
  have hends := translatedOldEdge_endpoints tw hr e
  have hends1 := translatedOldEdge_endpoints tw hr1 e
  have hsub : r + 1 - s = r - s + 1 := by
    have hrs := hr.2.2.1
    omega
  constructor
  · rw [hends.1, hends1.1, hsub]
    exact slabVertex_lessDot_succ e.left (r - s)
  · rw [hends.2, hends1.2, hsub]
    exact slabVertex_lessDot_succ e.right (r - s)

/-- Different old buffer colors remain different after translation into the
same slab. -/
theorem translatedOldEdges_ne_of_old_ne {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e f : LayerEdge c s) (hef : ¬sameEdge e f) :
    ¬sameEdge (translatedOldEdge tw h e) (translatedOldEdge tw h f) :=
  (translatedOldEdge_same_iff tw h e f).not.mpr hef

#print axioms buffer_schedule_nonempty
#print axioms buffer_schedule_feasible
#print axioms buffer_schedule_two_choices
#print axioms buffer_schedule_final
#print axioms translatedOldEdge_compatible_succ
#print axioms translatedOldEdges_ne_of_old_ne

end Brualdi.RealizationGraph.CycleTheorem
