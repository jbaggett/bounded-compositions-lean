/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.IntervalSpliceData
import BrualdiLean.RealizationGraph.CycleTheorem.CycleEdgeSelection
import BrualdiLean.RealizationGraph.CycleTheorem.FourVertices

/-! # Stable lifting: Lemma T2.3 of the cycle-tower supplement, in a stronger buffered form

(Lemmas 4.2 and 4.3 of the cycle-theorem draft these modules were written against.) -/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem layerEdge_ext {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e f : LayerEdge c r) (hl : e.left = f.left)
    (hr : e.right = f.right) : e = f := by
  cases e
  cases f
  simp_all

def castLayerEdgeRank {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e : LayerEdge c r) : LayerEdge c s := by
  subst s
  exact e

@[simp]
theorem castLayerEdgeRank_left {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e : LayerEdge c r) :
    (castLayerEdgeRank h e).left = e.left := by
  subst s
  rfl

@[simp]
theorem castLayerEdgeRank_right {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e : LayerEdge c r) :
    (castLayerEdgeRank h e).right = e.right := by
  subst s
  rfl

theorem sameEdge_castLayerEdgeRank_iff {d : ℕ} {c : Fin d → ℕ}
    {r s : ℕ} (h : r = s) (e f : LayerEdge c r) :
    sameEdge (castLayerEdgeRank h e) (castLayerEdgeRank h f) ↔
      sameEdge e f := by
  subst s
  rfl

@[simp]
theorem layerEdge_cast_left {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e : LayerEdge c r) : (h ▸ e).left = e.left := by
  subst s
  rfl

@[simp]
theorem layerEdge_cast_right {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e : LayerEdge c r) : (h ▸ e).right = e.right := by
  subst s
  rfl

@[simp]
theorem layerEdge_cast_congrArg_left {d : ℕ} {c : Fin d → ℕ}
    {r s : ℕ} (h : r = s) (e : LayerEdge c r) :
    (cast (congrArg (LayerEdge c) h) e).left = e.left := by
  subst s
  rfl

@[simp]
theorem layerEdge_cast_congrArg_right {d : ℕ} {c : Fin d → ℕ}
    {r s : ℕ} (h : r = s) (e : LayerEdge c r) :
    (cast (congrArg (LayerEdge c) h) e).right = e.right := by
  subst s
  rfl

theorem sameEdge_cast_both_iff {d : ℕ} {c : Fin d → ℕ} {r s : ℕ}
    (h : r = s) (e f : LayerEdge c r) :
    sameEdge
        (cast (congrArg (LayerEdge c) h) e)
        (cast (congrArg (LayerEdge c) h) f) ↔
      sameEdge e f := by
  subst s
  rfl

@[simp]
theorem translatedOldEdge_left {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e : LayerEdge c s) :
    (translatedOldEdge tw h e).left = slabVertex e.left (r - s) :=
  (translatedOldEdge_endpoints tw h e).1

@[simp]
theorem translatedOldEdge_right {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e : LayerEdge c s) :
    (translatedOldEdge tw h e).right = slabVertex e.right (r - s) :=
  (translatedOldEdge_endpoints tw h e).2

theorem append_positive {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 0 < c i)
    {A : ℕ} (hA : 0 < A) : ∀ i, 0 < appendCapacity c A i := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa [appendCapacity]
  | cast i => simpa [appendCapacity] using hc i

theorem append_capacity_nontrivial {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    1 < capacity (appendCapacity c A) := by
  rw [capacity_appendCapacity]
  have hC := tw.capacity_nontrivial
  omega

noncomputable def selectedLiftData {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) : IntervalSpliceData tw A s.1 :=
  Classical.choice (intervalSpliceData_nonempty tw hA s.2.1 s.2.2)

def parityColor (r : ℕ) : Fin 2 := ⟨r % 2, Nat.mod_lt _ (by omega)⟩

theorem parityColor_pred_ne {r : ℕ} (hr : 1 < r) :
    parityColor (r - 1) ≠ parityColor r := by
  intro h
  have hv := congrArg Fin.val h
  have hs := Nat.mod_two_add_succ_mod_two (r - 1)
  simp only [parityColor] at hv
  have hrEq : r - 1 + 1 = r := by omega
  rw [hrEq] at hs
  omega

theorem parityColor_succ_ne (r : ℕ) :
    parityColor r ≠ parityColor (r + 1) := by
  intro h
  have hv := congrArg Fin.val h
  have hs := Nat.mod_two_add_succ_mod_two r
  simp only [parityColor] at hv
  omega

def stableSchedule (A r : ℕ) : ℕ := bufferScheduleLo A r

theorem stableSchedule_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r : ℕ} (hA : 0 < A) (hr0 : 0 < r)
    (hrT : r + 1 < capacity c + A) :
    OldRankFeasible tw A r (stableSchedule A r) ∧
      OldRankFeasible tw A (r + 1) (stableSchedule A r) := by
  apply buffer_schedule_feasible tw hA hr0 hrT
  · exact le_rfl
  · exact buffer_schedule_nonempty tw.capacity_nontrivial hA hr0 hrT


noncomputable def rankOneIndex {d : ℕ} {c : Fin d → ℕ}
    (x : {x // x ∈ layerVertices c 1}) : Fin d := by
  let fx : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm x.1
  have hsum : fx.sum (fun _ n => n) = 1 := by
    simpa [fx, Finsupp.sum_fintype] using
      (mem_layerVertices_iff.mp x.2).2
  exact Classical.choose ((Finsupp.sum_eq_one_iff fx).mp hsum)

theorem rankOne_eq_single {d : ℕ} {c : Fin d → ℕ}
    (x : {x // x ∈ layerVertices c 1}) :
    x.1 = Pi.single (rankOneIndex x) 1 := by
  let fx : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm x.1
  have hsum : fx.sum (fun _ n => n) = 1 := by
    simpa [fx, Finsupp.sum_fintype] using
      (mem_layerVertices_iff.mp x.2).2
  have hsingle := Classical.choose_spec ((Finsupp.sum_eq_one_iff fx).mp hsum)
  have hfun := congrArg Finsupp.equivFunOnFinite hsingle
  simpa [rankOneIndex, fx] using hfun

theorem rank_one_card_le_dimension {d : ℕ} (c : Fin d → ℕ) :
    (layerVertices c 1).card ≤ d := by
  let f : {x // x ∈ layerVertices c 1} → Fin d := rankOneIndex
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [rankOne_eq_single x, rankOne_eq_single y]
    change rankOneIndex x = rankOneIndex y at hxy
    rw [hxy]
  simpa using Fintype.card_le_of_injective f hf

theorem cycleTower_dimension_at_least_three {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) : 3 ≤ d := by
  let b := bottomRank c tw.capacity_nontrivial
  have hlen : 3 ≤ (tw.cycle b).length := (tw.cycle_hamilton b).2.1
  have hcard : 3 ≤ (layerVertices c 1).card := by
    have heq := hamilton_length_eq_card (tw.cycle_hamilton b)
    simpa [b, bottomRank] using heq ▸ hlen
  exact hcard.trans (rank_one_card_le_dimension c)

theorem append_effectiveDimension_at_least_four {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    4 ≤ effectiveDimension (appendCapacity c A) := by
  have hpos := append_positive tw.positive hA
  have hd := cycleTower_dimension_at_least_three tw
  simp [effectiveDimension, positiveCoordinates, hpos]
  omega

/-! **The stable lift** (Lemma 4.2 of the cycle-theorem draft) is no longer proved here.

It is now a one-line consequence of `bufferedLift` in `FirstLift.lean`: a buffered
tower is in particular a cycle tower, and the merged lift never reads the buffers it
is given.  The port construction that used to live at this point existed only to
thread the input tower's two buffers through the splice, and went with it. -/

#print axioms parityColor_pred_ne

end Brualdi.RealizationGraph.CycleTheorem
