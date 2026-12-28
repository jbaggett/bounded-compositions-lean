/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.StableLift

/-! # The first lift from three coordinates (part of Lemma T2.3 of the cycle-tower supplement)

(Lemma 4.3 of the cycle-theorem draft these modules were written against.) -/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem exists_first_old_buffer {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (s : ProperRank c) :
    ∃ e : LayerEdge c s.1, EdgeOnCycle e (tw.cycle s) ∧
      ¬ sameEdge e (tw.lowerPort s) ∧ ¬ sameEdge e (tw.upperPort s) :=
  exists_cycle_edge_avoiding_two (tw.cycle_hamilton s)
    (tw.lowerPort s) (tw.upperPort s) (tw.ports_distinct s)

noncomputable def firstOldBuffer {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (s : ProperRank c) : LayerEdge c s.1 :=
  Classical.choose (exists_first_old_buffer tw s)

theorem firstOldBuffer_spec {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (s : ProperRank c) :
    EdgeOnCycle (firstOldBuffer tw s) (tw.cycle s) ∧
      ¬ sameEdge (firstOldBuffer tw s) (tw.lowerPort s) ∧
      ¬ sameEdge (firstOldBuffer tw s) (tw.upperPort s) :=
  Classical.choose_spec (exists_first_old_buffer tw s)

theorem cycleTower_capacity_at_least_three {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) : 3 ≤ capacity c := by
  have hd := cycleTower_dimension_at_least_three tw
  have hsum : d ≤ capacity c := by
    rw [capacity]
    calc
      d = ∑ _i : Fin d, 1 := by simp
      _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => tw.positive i
  omega

def firstUseSeam (C A p : ℕ) : Prop :=
  1 < A ∧ 1 < p ∧ p + 2 < C + A ∧
    parityColor (C + A - 2 - p) = 1

instance (C A p : ℕ) : Decidable (firstUseSeam C A p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def firstSeamSchedule (A p : ℕ) : ℕ := max 1 (p + 1 - A)

def firstOldSchedule (C A p : ℕ) : ℕ :=
  if A = 1 then p
  else if p = 2 ∧ ¬ firstUseSeam C A p then 2
  else bufferScheduleLo A p

theorem first_old_schedule_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (hC3 : 3 ≤ capacity c)
    {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A)
    (hnseam : ¬ firstUseSeam (capacity c) A p) :
    OldRankFeasible tw A p (firstOldSchedule (capacity c) A p) ∧
      OldRankFeasible tw A (p + 1) (firstOldSchedule (capacity c) A p) := by
  by_cases hA1 : A = 1
  · subst A
    simp only [firstOldSchedule, ↓reduceIte]
    constructor <;> refine ⟨hp0, ?_, by omega, by omega⟩
    · omega
    · omega
  · have hA2 : 1 < A := by omega
    by_cases hp2 : p = 2
    · subst p
      simp only [firstOldSchedule, hA1, false_or, ↓reduceIte, hnseam,
        not_false_eq_true, and_self]
      constructor <;> exact ⟨by omega, by omega, by omega, by omega⟩
    · simp only [firstOldSchedule, hA1, hp2, false_and, ↓reduceIte]
      exact stableSchedule_feasible tw hA hp0 hpT

theorem first_seam_schedule_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ}
    (hseam : firstUseSeam (capacity c) A p) :
    InterfaceFeasible tw A p (firstSeamSchedule A p) ∧
      InterfaceFeasible tw A (p + 1) (firstSeamSchedule A p) := by
  have hC3 : 3 ≤ capacity c := by
    have hd := cycleTower_dimension_at_least_three tw
    have hpos := tw.positive
    have hsum : d ≤ capacity c := by
      rw [capacity]
      calc
        d = ∑ _i : Fin d, 1 := by simp
        _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => hpos i
    omega
  rcases hseam with ⟨hA, hp, hpT, _⟩
  simp only [firstSeamSchedule, InterfaceFeasible]
  constructor <;> exact ⟨by omega, by omega, by omega, by omega⟩

theorem firstUseSeam_adjacent {C A p : ℕ} (hC : 3 ≤ C) (hA : 1 < A)
    (hp : 1 < p) (hpT : p + 2 < C + A) :
    firstUseSeam C A p ↔ ¬ firstUseSeam C A (p + 1) := by
  have hdist : 0 < C + A - 2 - p := by omega
  by_cases hlast : p + 3 = C + A
  · have hcolor : parityColor (C + A - 2 - p) = 1 := by
      apply Fin.ext
      simp [parityColor]
      omega
    simp [firstUseSeam, hA, hp, hpT, hlast, hcolor]
  · have hpT' : p + 3 < C + A := by omega
    have harg : C + A - 2 - (p + 1) = C + A - 2 - p - 1 := by omega
    have hne := parityColor_pred_ne (r := C + A - 2 - p) (by omega)
    have hcolors :
        parityColor (C + A - 2 - (p + 1)) ≠
          parityColor (C + A - 2 - p) := by
      rw [harg]
      exact hne
    have hfin (z : Fin 2) : z ≠ 1 ↔ z = 0 := by
      fin_cases z <;> decide
    have hpnext : 1 < p + 1 := by omega
    simp only [firstUseSeam, hA, hp, hpnext, hpT, hpT', true_and]
    constructor
    · intro hs hs'
      exact hcolors (hs'.trans hs.symm)
    · intro hn
      by_contra hc
      have hc0 : parityColor (C + A - 2 - p) = 0 :=
        (hfin _).mp hc
      apply hn
      by_contra hcnext
      have hcnext0 : parityColor (C + A - 2 - (p + 1)) = 0 :=
        (hfin _).mp hcnext
      exact hcolors (hcnext0.trans hc0.symm)

noncomputable def firstOutPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A) :
    LayerEdge (appendCapacity c A) p := by
  by_cases hs : firstUseSeam (capacity c) A p
  · exact translatedSeam tw (first_seam_schedule_feasible tw hs).1
  · let hf := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).1
    exact translatedOldEdge tw hf
      (firstOldBuffer tw (oldProperRank tw hf))

noncomputable def firstInPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A) :
    LayerEdge (appendCapacity c A) (p + 1) := by
  by_cases hs : firstUseSeam (capacity c) A p
  · exact translatedSeam tw (first_seam_schedule_feasible tw hs).2
  · let hf := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).2
    exact translatedOldEdge tw hf
      (firstOldBuffer tw (oldProperRank tw hf))

theorem firstOldBuffer_oldProper_eq {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r q s : ℕ}
    (h : OldRankFeasible tw A r s) (k : OldRankFeasible tw A q s) :
    firstOldBuffer tw (oldProperRank tw h) =
      firstOldBuffer tw (oldProperRank tw k) := by
  have hpr : oldProperRank tw h = oldProperRank tw k := Subtype.ext rfl
  apply layerEdge_ext
  · exact congrArg (fun u => (firstOldBuffer tw u).left) hpr
  · exact congrArg (fun u => (firstOldBuffer tw u).right) hpr

theorem translatedSeam_compatible_succ {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ}
    (h : InterfaceFeasible tw A r s)
    (k : InterfaceFeasible tw A (r + 1) s) :
    EdgeCompatible (translatedSeam tw h) (translatedSeam tw k) := by
  let h0 := h
  let k0 := k
  rcases h with ⟨hs0, hsC, hsr, hsA⟩
  rcases k with ⟨ks0, ksC, ksr, ksA⟩
  let low := tw.upperPort (oldProperRank tw (interface_low_feasible tw h0))
  let high := tw.lowerPort (oldProperRank tw (interface_high_feasible tw h0))
  let hc := towerInterfaceCompatibility tw h0
  let t := r - (s + 1)
  have ht : t + 2 ≤ A := by
    dsimp [t]
    omega
  have hr : (s + 1) + t = r := by
    dsimp [t]
    omega
  let e0 := seamEdgeAt low high hc (by omega : t + 1 ≤ A) hr
  let e1 := seamEdgeAt low high hc ht
    (by omega : (s + 1) + (t + 1) = r + 1)
  have he0 : translatedSeam tw h0 = e0 := by
    apply layerEdge_ext
    · rw [(translatedSeam_endpoints tw h0).1,
        (seamEdgeAt_endpoints low high hc (by omega : t + 1 ≤ A) hr).1]
    · rw [(translatedSeam_endpoints tw h0).2,
        (seamEdgeAt_endpoints low high hc (by omega : t + 1 ≤ A) hr).2]
  let low1 := tw.upperPort (oldProperRank tw (interface_low_feasible tw k0))
  let high1 := tw.lowerPort (oldProperRank tw (interface_high_feasible tw k0))
  have hlow : low1 = low := by
    have hp : oldProperRank tw (interface_low_feasible tw k0) =
        oldProperRank tw (interface_low_feasible tw h0) := Subtype.ext rfl
    apply layerEdge_ext
    · exact congrArg (fun u => (tw.upperPort u).left) hp
    · exact congrArg (fun u => (tw.upperPort u).right) hp
  have hhigh : high1 = high := by
    have hp : oldProperRank tw (interface_high_feasible tw k0) =
        oldProperRank tw (interface_high_feasible tw h0) := Subtype.ext rfl
    apply layerEdge_ext
    · exact congrArg (fun u => (tw.lowerPort u).left) hp
    · exact congrArg (fun u => (tw.lowerPort u).right) hp
  have hmatchHigh :
      (portMatching low1 high1 (towerInterfaceCompatibility tw k0)).high0 =
        (portMatching low high hc).high0 := by
    cases hlow
    cases hhigh
    rfl
  have hmatchLow :
      (portMatching low1 high1 (towerInterfaceCompatibility tw k0)).low0 =
        (portMatching low high hc).low0 := by
    cases hlow
    cases hhigh
    rfl
  have he1 : translatedSeam tw k0 = e1 := by
    apply layerEdge_ext
    · rw [(translatedSeam_endpoints tw k0).1,
        (seamEdgeAt_endpoints low high hc ht
          (by omega : (s + 1) + (t + 1) = r + 1)).1]
      change slabVertex
          (portMatching low1 high1 (towerInterfaceCompatibility tw k0)).high0
            (r + 1 - (s + 1)) =
        slabVertex (portMatching low high hc).high0 (t + 1)
      rw [hmatchHigh]
      congr 1
      dsimp [t]
      omega
    · rw [(translatedSeam_endpoints tw k0).2,
        (seamEdgeAt_endpoints low high hc ht
          (by omega : (s + 1) + (t + 1) = r + 1)).2]
      change slabVertex
          (portMatching low1 high1 (towerInterfaceCompatibility tw k0)).low0
            (r + 1 - (s + 1) + 1) =
        slabVertex (portMatching low high hc).low0 (t + 1 + 1)
      rw [hmatchLow]
      congr 1
      dsimp [t]
      omega
  rw [he0, he1]
  exact seamEdgeAt_compatible_translate low high hc ht hr

theorem firstPorts_compatible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A) :
    EdgeCompatible (firstOutPort tw hA hp0 hpT)
      (firstInPort tw hA hp0 hpT) := by
  by_cases hs : firstUseSeam (capacity c) A p
  · simpa [firstOutPort, firstInPort, hs] using
      translatedSeam_compatible_succ tw
        (first_seam_schedule_feasible tw hs).1
        (first_seam_schedule_feasible tw hs).2
  · let h0 := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).1
    let h1 := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).2
    have he := firstOldBuffer_oldProper_eq tw h0 h1
    simpa [firstOutPort, firstInPort, hs, h0, h1, he] using
      translatedOldEdge_compatible_succ tw h0 h1
        (firstOldBuffer tw (oldProperRank tw h0))

theorem firstOutPort_on {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A) :
    EdgeOnCycle (firstOutPort tw hA hp0 hpT)
      (selectedLiftData tw hA
        ⟨p, hp0, by rw [capacity_appendCapacity]; omega⟩).cycle := by
  by_cases hs : firstUseSeam (capacity c) A p
  · simpa [firstOutPort, hs] using
      (selectedLiftData tw hA
        ⟨p, hp0, by rw [capacity_appendCapacity]; omega⟩).seam_on
        (firstSeamSchedule A p)
        (first_seam_schedule_feasible tw hs).1
  · let h0 := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).1
    have hret := (selectedLiftData tw hA
      ⟨p, hp0, by rw [capacity_appendCapacity]; omega⟩).retained
        (firstOldSchedule (capacity c) A p) h0
        (firstOldBuffer tw (oldProperRank tw h0))
        (firstOldBuffer_spec tw (oldProperRank tw h0)).1
        (firstOldBuffer_spec tw (oldProperRank tw h0)).2.1
        (firstOldBuffer_spec tw (oldProperRank tw h0)).2.2
    simpa [firstOutPort, hs, h0] using hret

theorem firstInPort_on {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : p + 1 < capacity c + A) :
    EdgeOnCycle (firstInPort tw hA hp0 hpT)
      (selectedLiftData tw hA
        ⟨p + 1, by omega, by rw [capacity_appendCapacity]; omega⟩).cycle := by
  by_cases hs : firstUseSeam (capacity c) A p
  · simpa [firstInPort, hs] using
      (selectedLiftData tw hA
        ⟨p + 1, by omega, by rw [capacity_appendCapacity]; omega⟩).seam_on
        (firstSeamSchedule A p)
        (first_seam_schedule_feasible tw hs).2
  · let h1 := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs).2
    have hret := (selectedLiftData tw hA
      ⟨p + 1, by omega, by rw [capacity_appendCapacity]; omega⟩).retained
        (firstOldSchedule (capacity c) A p) h1
        (firstOldBuffer tw (oldProperRank tw h1))
        (firstOldBuffer_spec tw (oldProperRank tw h1)).1
        (firstOldBuffer_spec tw (oldProperRank tw h1)).2.1
        (firstOldBuffer_spec tw (oldProperRank tw h1)).2.2
    simpa [firstInPort, hs, h1] using hret

theorem firstAdjacentPorts_ne {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A p : ℕ} (hA : 0 < A) (hp0 : 0 < p)
    (hpT : (p + 1) + 1 < capacity c + A) :
    ¬ sameEdge
      (firstInPort tw hA hp0 (by omega : p + 1 < capacity c + A))
      (firstOutPort tw hA (by omega : 0 < p + 1) hpT) := by
  have hC3 := cycleTower_capacity_at_least_three tw
  by_cases hA1 : A = 1
  · have hs0 : ¬ firstUseSeam (capacity c) A p := by
      simp [firstUseSeam, hA1]
    have hs1 : ¬ firstUseSeam (capacity c) A (p + 1) := by
      simp [firstUseSeam, hA1]
    let h0 := (first_old_schedule_feasible tw hC3 hA hp0
      (by omega : p + 1 < capacity c + A) hs0).2
    let h1 := (first_old_schedule_feasible tw hC3 hA
      (by omega : 0 < p + 1) hpT hs1).1
    have hne : firstOldSchedule (capacity c) A p ≠
        firstOldSchedule (capacity c) A (p + 1) := by
      simp [firstOldSchedule, hA1]
    simpa [firstInPort, firstOutPort, hs0, hs1, h0, h1] using
      translated_edges_ne_of_rank_ne tw h0 h1
        (firstOldBuffer tw (oldProperRank tw h0))
        (firstOldBuffer tw (oldProperRank tw h1)) hne
  · have hA2 : 1 < A := by omega
    by_cases hp1 : p = 1
    · subst p
      have hs0 : ¬ firstUseSeam (capacity c) A 1 := by
        simp [firstUseSeam]
      by_cases hs1 : firstUseSeam (capacity c) A 2
      · let h0 := (first_old_schedule_feasible tw hC3 hA (by omega)
          (by omega : 1 + 1 < capacity c + A) hs0).2
        let h1 := (first_seam_schedule_feasible tw hs1).1
        have hne := translatedSeam_ne_within_slab tw h1 h0
          (firstOldBuffer tw (oldProperRank tw h0))
        simpa [firstInPort, firstOutPort, hs0, hs1, h0, h1] using
          sameEdge_ne_symm_generic hne
      · let h0 := (first_old_schedule_feasible tw hC3 hA (by omega)
          (by omega : 1 + 1 < capacity c + A) hs0).2
        let h1 := (first_old_schedule_feasible tw hC3 hA (by omega)
          hpT hs1).1
        have hne : firstOldSchedule (capacity c) A 1 ≠
            firstOldSchedule (capacity c) A 2 := by
          simp [firstOldSchedule, hA1, hs0, hs1, bufferScheduleLo]
          omega
        simpa [firstInPort, firstOutPort, hs0, hs1, h0, h1] using
          translated_edges_ne_of_rank_ne tw h0 h1
            (firstOldBuffer tw (oldProperRank tw h0))
            (firstOldBuffer tw (oldProperRank tw h1)) hne
    · have hp2 : 1 < p := by omega
      have halt := firstUseSeam_adjacent hC3 hA2 hp2 hpT
      by_cases hs0 : firstUseSeam (capacity c) A p
      · have hs1 : ¬ firstUseSeam (capacity c) A (p + 1) := halt.mp hs0
        let h0 := (first_seam_schedule_feasible tw hs0).2
        let h1 := (first_old_schedule_feasible tw hC3 hA
          (by omega : 0 < p + 1) hpT hs1).1
        simpa [firstInPort, firstOutPort, hs0, hs1, h0, h1] using
          translatedSeam_ne_within_slab tw h0 h1
            (firstOldBuffer tw (oldProperRank tw h1))
      · have hs1 : firstUseSeam (capacity c) A (p + 1) := by
          by_contra hn
          exact hs0 (halt.mpr hn)
        let h0 := (first_old_schedule_feasible tw hC3 hA hp0
          (by omega : p + 1 < capacity c + A) hs0).2
        let h1 := (first_seam_schedule_feasible tw hs1).1
        have hne := translatedSeam_ne_within_slab tw h1 h0
          (firstOldBuffer tw (oldProperRank tw h0))
        simpa [firstInPort, firstOutPort, hs0, hs1, h0, h1] using
          sameEdge_ne_symm_generic hne

noncomputable def firstBottomPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    LayerEdge (appendCapacity c A) 1 :=
  Classical.choose ((selectedLiftData tw hA
    (bottomRank (appendCapacity c A)
      (append_capacity_nontrivial tw hA))).bottom_port rfl)

theorem firstBottomPort_spec {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    EdgeOnCycle (firstBottomPort tw hA)
        (selectedLiftData tw hA
          (bottomRank (appendCapacity c A)
            (append_capacity_nontrivial tw hA))).cycle ∧
      BothCoverZero (firstBottomPort tw hA) ∧
      ∀ (s : ℕ) (h : OldRankFeasible tw A 1 s) (f : LayerEdge c s),
        ¬ sameEdge (firstBottomPort tw hA) (translatedOldEdge tw h f) := by
  have hs := Classical.choose_spec ((selectedLiftData tw hA
    (bottomRank (appendCapacity c A)
      (append_capacity_nontrivial tw hA))).bottom_port rfl)
  exact ⟨hs.1, ⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩

noncomputable def firstTopPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    LayerEdge (appendCapacity c A)
      (capacity (appendCapacity c A) - 1) :=
  Classical.choose ((selectedLiftData tw hA
    (topRank (appendCapacity c A)
      (append_capacity_nontrivial tw hA))).top_port rfl)

theorem firstTopPort_spec {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    EdgeOnCycle (firstTopPort tw hA)
        (selectedLiftData tw hA
          (topRank (appendCapacity c A)
            (append_capacity_nontrivial tw hA))).cycle ∧
      BothCoveredByCapacity (firstTopPort tw hA) ∧
      ∀ (s : ℕ)
        (h : OldRankFeasible tw A (capacity (appendCapacity c A) - 1) s)
        (f : LayerEdge c s),
        ¬ sameEdge (firstTopPort tw hA) (translatedOldEdge tw h f) := by
  have hs := Classical.choose_spec ((selectedLiftData tw hA
    (topRank (appendCapacity c A)
      (append_capacity_nontrivial tw hA))).top_port rfl)
  exact ⟨hs.1, ⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩

noncomputable def firstLowerPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    LayerEdge (appendCapacity c A) s.1 := by
  by_cases hs : s.1 = 1
  · exact hs.symm ▸ firstBottomPort tw hA
  · have hp0 : 0 < s.1 - 1 := by
      have hs0 := s.2.1
      omega
    have hpT : (s.1 - 1) + 1 < capacity c + A := by
      rw [← capacity_appendCapacity]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ s.1)] using s.2.2
    have heq : (s.1 - 1) + 1 = s.1 := by omega
    exact heq ▸ firstInPort tw hA hp0 hpT

noncomputable def firstUpperPort {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    LayerEdge (appendCapacity c A) s.1 := by
  by_cases hs : s.1 + 1 = capacity (appendCapacity c A)
  · have heq : s.1 = capacity (appendCapacity c A) - 1 := by omega
    exact heq.symm ▸ firstTopPort tw hA
  · have hpT : s.1 + 1 < capacity c + A := by
      rw [← capacity_appendCapacity]
      have hsT := s.2.2
      omega
    exact firstOutPort tw hA s.2.1 hpT

theorem firstLowerPort_on {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    EdgeOnCycle (firstLowerPort tw hA s)
      (selectedLiftData tw hA s).cycle := by
  rcases s with ⟨r, hr⟩
  by_cases hbot : r = 1
  · subst r
    simpa [firstLowerPort, bottomRank] using (firstBottomPort_spec tw hA).1
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr.1)
    have hp0 : 0 < p := by omega
    have hpT : p + 1 < capacity c + A := by
      simpa only [capacity_appendCapacity] using hr.2
    simpa [firstLowerPort, hp0.ne'] using firstInPort_on tw hA hp0 hpT

theorem firstUpperPort_on {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    EdgeOnCycle (firstUpperPort tw hA s)
      (selectedLiftData tw hA s).cycle := by
  rcases s with ⟨r, hr⟩
  by_cases htop : r + 1 = capacity (appendCapacity c A)
  · have heq : r = capacity (appendCapacity c A) - 1 := by omega
    subst r
    have hfinal : capacity c + A - 1 + 1 = capacity c + A := by
      rw [← capacity_appendCapacity]
      have hcap := append_capacity_nontrivial tw hA
      omega
    simpa [firstUpperPort, topRank, capacity_appendCapacity, hfinal] using
      (firstTopPort_spec tw hA).1
  · have hpT : r + 1 < capacity c + A := by
      rw [← capacity_appendCapacity]
      omega
    have htop' : r + 1 ≠ capacity c + A := by
      simpa only [capacity_appendCapacity] using htop
    simpa [firstUpperPort, htop', capacity_appendCapacity] using
      firstOutPort_on tw hA hr.1 hpT

theorem firstPorts_distinct {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    ¬ sameEdge (firstLowerPort tw hA s) (firstUpperPort tw hA s) := by
  rcases s with ⟨r, hr⟩
  by_cases hbot : r = 1
  · subst r
    have hpT : 1 + 1 < capacity c + A := by
      have hC := tw.capacity_nontrivial
      omega
    have hs0 : ¬ firstUseSeam (capacity c) A 1 := by
      simp [firstUseSeam]
    let h0 := (first_old_schedule_feasible tw
      (cycleTower_capacity_at_least_three tw) hA (by omega) hpT hs0).1
    have hnotTop : 1 + 1 ≠ capacity (appendCapacity c A) := by
      rw [capacity_appendCapacity]
      have hC := cycleTower_capacity_at_least_three tw
      omega
    have hnotTop' : 2 ≠ capacity c + A := by
      simpa only [capacity_appendCapacity] using hnotTop
    simpa [firstLowerPort, firstUpperPort, hnotTop, hnotTop',
      capacity_appendCapacity, firstOutPort, hs0, h0] using
      (firstBottomPort_spec tw hA).2.2
        (firstOldSchedule (capacity c) A 1) h0
        (firstOldBuffer tw (oldProperRank tw h0))
  · by_cases htop : r + 1 = capacity (appendCapacity c A)
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt hr.1)
      have hp0 : 0 < p := by omega
      have hpT : p + 1 < capacity c + A := by
        rw [← capacity_appendCapacity]
        exact hr.2
      have hs0 : ¬ firstUseSeam (capacity c) A p := by
        intro hs
        have hsT := hs.2.2.1
        rw [capacity_appendCapacity] at htop
        omega
      let hfeas := (first_old_schedule_feasible tw
        (cycleTower_capacity_at_least_three tw) hA hp0 hpT hs0).2
      have heqTop : p + 1 = capacity (appendCapacity c A) - 1 := by
        omega
      have hfeasTop : OldRankFeasible tw A
          (capacity (appendCapacity c A) - 1)
          (firstOldSchedule (capacity c) A p) := by
        exact heqTop ▸ hfeas
      have hbufEq := firstOldBuffer_oldProper_eq tw hfeas hfeasTop
      have hlower : firstLowerPort tw hA ⟨p + 1, hr⟩ =
          firstInPort tw hA hp0 hpT := by
        apply layerEdge_ext <;> simp [firstLowerPort, hp0.ne']
      have hupper : firstUpperPort tw hA ⟨p + 1, hr⟩ =
          castLayerEdgeRank (by
            rw [capacity_appendCapacity] at htop ⊢
            omega : capacity (appendCapacity c A) - 1 = p + 1)
            (firstTopPort tw hA) := by
        apply layerEdge_ext <;>
          simp [firstUpperPort, htop, capacity_appendCapacity]
      rw [hlower, hupper]
      intro hsame
      have hne := (firstTopPort_spec tw hA).2.2
        (firstOldSchedule (capacity c) A p) hfeasTop
        (firstOldBuffer tw (oldProperRank tw hfeasTop))
      apply hne
      have hpTop : p + 1 = capacity c + A - 1 := by
        simpa only [capacity_appendCapacity] using heqTop
      simpa [firstInPort, hs0, hfeas, hbufEq, sameEdge, hpTop] using
        sameEdge_symm_generic hsame
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt hr.1)
      have hp0 : 0 < p := by omega
      have hpT : p + 1 < capacity c + A := by
        rw [← capacity_appendCapacity]
        exact hr.2
      have hpNextT : p + 1 + 1 < capacity c + A := by
        rw [← capacity_appendCapacity]
        omega
      have htop' : p + 1 + 1 ≠ capacity c + A := by
        simpa only [capacity_appendCapacity] using htop
      have hlower : firstLowerPort tw hA ⟨p + 1, hr⟩ =
          firstInPort tw hA hp0 hpT := by
        apply layerEdge_ext <;> simp [firstLowerPort, hp0.ne']
      have hupper : firstUpperPort tw hA ⟨p + 1, hr⟩ =
          firstOutPort tw hA (by omega : 0 < p + 1) hpNextT := by
        apply layerEdge_ext <;>
          simp [firstUpperPort, htop, htop', capacity_appendCapacity]
      rw [hlower, hupper]
      simpa using firstAdjacentPorts_ne tw hA hp0 hpNextT

theorem firstTower_compatible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A))
    (hs : s.1 + 1 < capacity (appendCapacity c A)) :
    EdgeCompatible (firstUpperPort tw hA s)
      (firstLowerPort tw hA
        ⟨s.1 + 1, Nat.zero_lt_succ s.1, hs⟩) := by
  have hpT : s.1 + 1 < capacity c + A := by
    simpa only [capacity_appendCapacity] using hs
  have hnotTop : s.1 + 1 ≠ capacity (appendCapacity c A) := by omega
  have hnotTop' : s.1 + 1 ≠ capacity c + A := by
    simpa only [capacity_appendCapacity] using hnotTop
  have hnotBot : s.1 ≠ 0 := Nat.ne_of_gt s.2.1
  simpa [firstUpperPort, firstLowerPort, capacity_appendCapacity,
    hnotTop, hnotTop', hnotBot] using
    firstPorts_compatible tw hA s.2.1 hpT

theorem exists_first_fresh_buffers {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    ∃ e f : LayerEdge (appendCapacity c A) s.1,
      EdgeOnCycle e (selectedLiftData tw hA s).cycle ∧
      EdgeOnCycle f (selectedLiftData tw hA s).cycle ∧
      ¬ sameEdge e f ∧ ¬ sameEdge e (firstLowerPort tw hA s) ∧
      ¬ sameEdge e (firstUpperPort tw hA s) ∧
      ¬ sameEdge f (firstLowerPort tw hA s) ∧
      ¬ sameEdge f (firstUpperPort tw hA s) := by
  have hcard := four_vertices
    (append_effectiveDimension_at_least_four tw hA) s.2.1 s.2.2
  have hlen : 4 ≤ (selectedLiftData tw hA s).cycle.length := by
    rw [hamilton_length_eq_card (selectedLiftData tw hA s).hamilton]
    exact hcard
  exact exists_two_cycle_edges_avoiding_two
    (selectedLiftData tw hA s).hamilton hlen
    (firstLowerPort tw hA s) (firstUpperPort tw hA s)
    (firstPorts_distinct tw hA s)

noncomputable def firstFreshFirst {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    LayerEdge (appendCapacity c A) s.1 :=
  Classical.choose (exists_first_fresh_buffers tw hA s)

noncomputable def firstFreshSecond {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    LayerEdge (appendCapacity c A) s.1 :=
  Classical.choose (Classical.choose_spec
    (exists_first_fresh_buffers tw hA s))

noncomputable def firstFreshBuffer {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) (i : Fin 2) :
    LayerEdge (appendCapacity c A) s.1 :=
  ![firstFreshFirst tw hA s, firstFreshSecond tw hA s] i

theorem firstFreshBuffers_spec {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A)
    (s : ProperRank (appendCapacity c A)) :
    (∀ i, EdgeOnCycle (firstFreshBuffer tw hA s i)
      (selectedLiftData tw hA s).cycle) ∧
    (∀ {i j}, i ≠ j →
      ¬ sameEdge (firstFreshBuffer tw hA s i)
        (firstFreshBuffer tw hA s j)) ∧
    (∀ i, ¬ sameEdge (firstFreshBuffer tw hA s i)
      (firstLowerPort tw hA s)) ∧
    (∀ i, ¬ sameEdge (firstFreshBuffer tw hA s i)
      (firstUpperPort tw hA s)) := by
  have hs := Classical.choose_spec (Classical.choose_spec
    (exists_first_fresh_buffers tw hA s))
  constructor
  · intro i
    fin_cases i
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.1
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.1
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.2.1
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using
        sameEdge_ne_symm_generic hs.2.2.1
  constructor
  · intro i
    fin_cases i
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.2.2.1
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.2.2.2.2.1
  · intro i
    fin_cases i
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.2.2.2.1
    · simpa [firstFreshBuffer, firstFreshFirst, firstFreshSecond] using hs.2.2.2.2.2.2

theorem firstLowerPort_bottom_eq {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    firstLowerPort tw hA
        (bottomRank (appendCapacity c A) (append_capacity_nontrivial tw hA)) =
      firstBottomPort tw hA := by
  apply layerEdge_ext <;> simp [firstLowerPort, bottomRank]

theorem firstUpperPort_top_eq {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A : ℕ} (hA : 0 < A) :
    firstUpperPort tw hA
        (topRank (appendCapacity c A) (append_capacity_nontrivial tw hA)) =
      firstTopPort tw hA := by
  have hcap := append_capacity_nontrivial tw hA
  have heq : capacity c + A - 1 + 1 = capacity c + A := by omega
  apply layerEdge_ext <;>
    simp [firstUpperPort, topRank, capacity_appendCapacity, heq]

/-- **Merged lift.**  One lemma in place of Lemmas 4.2 and 4.3 of the cycle-theorem draft.

The input tower's buffers play no role: the two new buffers are chosen fresh from
the lifted cycle, which carries at least four edges once a positive coordinate has
been appended.  So the hypothesis is a plain `CycleTower`, which both a bare tower
and a buffered one satisfy. -/
theorem bufferedLift : BufferedLiftStatement := by
  intro d c A hA tw
  refine ⟨{
    positive := append_positive tw.positive hA
    capacity_nontrivial := append_capacity_nontrivial tw hA
    cycle := fun s => (selectedLiftData tw hA s).cycle
    cycle_hamilton := fun s => (selectedLiftData tw hA s).hamilton
    lowerPort := firstLowerPort tw hA
    upperPort := firstUpperPort tw hA
    lower_on_cycle := firstLowerPort_on tw hA
    upper_on_cycle := firstUpperPort_on tw hA
    ports_distinct := firstPorts_distinct tw hA
    compatible := firstTower_compatible tw hA
    bottom_singleton := by
      rw [firstLowerPort_bottom_eq]
      exact (firstBottomPort_spec tw hA).2.1
    top_singleton := by
      rw [firstUpperPort_top_eq]
      exact (firstTopPort_spec tw hA).2.1
    buffer := firstFreshBuffer tw hA
    buffer_on_cycle := fun s => (firstFreshBuffers_spec tw hA s).1
    buffers_mutually_distinct := fun s => (firstFreshBuffers_spec tw hA s).2.1
    buffer_ne_lower := fun s => (firstFreshBuffers_spec tw hA s).2.2.1
    buffer_ne_upper := fun s => (firstFreshBuffers_spec tw hA s).2.2.2
  }⟩

/-- **First lift** (Lemma 4.3 of the cycle-theorem draft), a specialization of `bufferedLift`. -/
theorem oneBufferFirstLift : OneBufferFirstLiftStatement :=
  fun c A hA tw => bufferedLift 3 c A hA tw

/-- **Stable lift** (Lemma 4.2 of the draft), also a specialization: a buffered tower is in
particular a tower, and the merged lift does not read its buffers. -/
theorem twoBufferStability : TwoBufferStabilityStatement :=
  fun d c A hA bt => bufferedLift d c A hA bt.toCycleTower

#print axioms bufferedLift
#print axioms oneBufferFirstLift
#print axioms twoBufferStability

end Brualdi.RealizationGraph.CycleTheorem
