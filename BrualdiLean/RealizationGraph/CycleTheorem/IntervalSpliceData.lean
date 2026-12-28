/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BufferLift

/-!
# Data-bearing tower interval splice

`intervalSplice` intentionally exports only Hamiltonicity.  Stable lifting
also needs the old non-port edges and installed seams that survive in the
selected final cycle.  This module packages exactly those invariants,
including the two extreme singleton-ear edges.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

private theorem sameEdge_ne_of_last_coordinate {d : ℕ}
    {c : Fin (d + 1) → ℕ} {r : ℕ} (e f : LayerEdge c r)
    (he : e.left (Fin.last d) ≠ e.right (Fin.last d))
    (hf : f.left (Fin.last d) = f.right (Fin.last d)) :
    ¬ sameEdge e f := by
  intro h
  rcases h with h | h
  · exact he ((congrFun h.1 (Fin.last d)).trans
      (hf.trans (congrFun h.2 (Fin.last d)).symm))
  · exact he ((congrFun h.1 (Fin.last d)).trans
      (hf.symm.trans (congrFun h.2 (Fin.last d)).symm))

structure IntervalSpliceData {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (A r : ℕ) where
  cycle : List (Fin (d + 1) → ℕ)
  hamilton : IsHamiltonCycle (Gamma (appendCapacity c A) r) cycle
  retained : ∀ (s : ℕ) (h : OldRankFeasible tw A r s)
    (e : LayerEdge c s),
    EdgeOnCycle e (tw.cycle (oldProperRank tw h)) →
    ¬ sameEdge e (tw.lowerPort (oldProperRank tw h)) →
    ¬ sameEdge e (tw.upperPort (oldProperRank tw h)) →
    EdgeOnCycle (translatedOldEdge tw h e) cycle
  seam_on : ∀ (s : ℕ) (h : InterfaceFeasible tw A r s),
    EdgeOnCycle (translatedSeam tw h) cycle
  bottom_port : r = 1 →
    ∃ e : LayerEdge (appendCapacity c A) r,
      EdgeOnCycle e cycle ∧
        LessDot (fun _ => 0) e.left ∧ LessDot (fun _ => 0) e.right ∧
        ∀ (s : ℕ) (h : OldRankFeasible tw A r s) (f : LayerEdge c s),
          ¬ sameEdge e (translatedOldEdge tw h f)
  top_port : r = capacity (appendCapacity c A) - 1 →
    ∃ e : LayerEdge (appendCapacity c A) r,
      EdgeOnCycle e cycle ∧
        LessDot e.left (appendCapacity c A) ∧
          LessDot e.right (appendCapacity c A) ∧
          ∀ (s : ℕ) (h : OldRankFeasible tw A r s) (f : LayerEdge c s),
            ¬ sameEdge e (translatedOldEdge tw h f)

/-- The full survival export behind Lemma T2.1 of the cycle-tower supplement. -/
theorem intervalSpliceData_nonempty {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r : ℕ} (hA : 0 < A)
    (hr0 : 0 < r) (hrT : r < capacity (appendCapacity c A)) :
    Nonempty (IntervalSpliceData tw A r) := by
  rw [capacity_appendCapacity] at hrT
  let C := capacity c
  let lo := liftLo C A r
  let hi := liftHi C r
  let n := hi - lo
  have hb := lift_interval_bounds tw.capacity_nontrivial hA hr0 hrT
  have hlo : 0 < lo := hb.1
  have hlohi : lo ≤ hi := hb.2.1
  have hhin : lo + n = hi := by simp [n, Nat.add_sub_of_le hlohi]
  have hhiC : hi < C := hb.2.2.1
  have hhir : hi ≤ r := hb.2.2.2.1
  have hloA : r - lo ≤ A := hb.2.2.2.2
  let R := Classical.choice (properSegment_nonempty tw (A := A) (r := r)
    (lo := lo) (n := n) hlo
    (by simpa [C, hhin] using hhiC)
    (by simpa [hhin] using hhir) hloA)
  have retainedR (s : ℕ) (h : OldRankFeasible tw A r s)
      (e : LayerEdge c s)
      (he : EdgeOnCycle e (tw.cycle (oldProperRank tw h)))
      (hlower : ¬sameEdge e (tw.lowerPort (oldProperRank tw h)))
      (hupper : ¬sameEdge e (tw.upperPort (oldProperRank tw h))) :
      EdgeOnCycle (translatedOldEdge tw h e) R.cycle := by
    have hslo : lo ≤ s := by
      simp only [lo, liftLo, C]
      rcases h with ⟨_, _, _, hsA⟩
      omega
    have hshi : s ≤ lo + n := by
      rw [hhin]
      simp only [hi, liftHi, C]
      rcases h with ⟨_, hsC, hsr, _⟩
      omega
    exact R.retained s hslo hshi h e he (fun _ => hupper)
      (fun _ => hlower)
  have seamR (s : ℕ) (h : InterfaceFeasible tw A r s) :
      EdgeOnCycle (translatedSeam tw h) R.cycle := by
    have hslo : lo ≤ s := by
      simp only [lo, liftLo, C]
      rcases h with ⟨_, _, _, hsA⟩
      omega
    have hshi : s < lo + n := by
      rw [hhin]
      simp only [hi, liftHi, C]
      rcases h with ⟨_, hsC, hsr, _⟩
      omega
    exact R.seam_on s hslo hshi h
  by_cases htop : C ≤ r
  · have hhi : hi = C - 1 := by
      simp only [hi, liftHi]
      omega
    have hsTop : OldRankFeasible tw A r (C - 1) := by
      refine ⟨by omega, by omega, by omega, ?_⟩
      omega
    let eTop := translatedOldEdge tw hsTop
      (tw.upperPort (oldProperRank tw hsTop))
    have heTop : EdgeOnCycle eTop R.cycle := by
      apply R.upper_on (C - 1)
      omega
    have hendsTop := translatedOldEdge_endpoints tw hsTop
      (tw.upperPort (oldProperRank tw hsTop))
    have hearTop := tw.top_singleton
    have hleftTop : (Gamma (appendCapacity c A) r).Adj
        eTop.left (topLiftVertex c r) := by
      rw [hendsTop.1]
      apply directedUnitTransfer_symm
      have hcover : LessDot
          (tw.upperPort (oldProperRank tw hsTop)).left c := by
        simpa [oldProperRank, topRank, C] using hearTop.1
      have hcross := cross_directedUnitTransfer_of_lessDot
        (t := r - C) hcover
      have hgap : r - C + 1 = r - (C - 1) := by omega
      change DirectedUnitTransfer _ _
      simpa [eTop, topLiftVertex, C, hgap] using hcross
    have hrightTop : (Gamma (appendCapacity c A) r).Adj
        (topLiftVertex c r) eTop.right := by
      rw [hendsTop.2]
      have hcover : LessDot
          (tw.upperPort (oldProperRank tw hsTop)).right c := by
        simpa [oldProperRank, topRank, C] using hearTop.2
      have hcross := cross_directedUnitTransfer_of_lessDot
        (t := r - C) hcover
      have hgap : r - C + 1 = r - (C - 1) := by omega
      change DirectedUnitTransfer _ _
      simpa [eTop, topLiftVertex, C, hgap] using hcross
    have hzTop : topLiftVertex c r ∉ properSegmentVertices c r lo n :=
      topLiftVertex_not_segment (A := A) htop
        (by simpa [hhin, C] using hhiC)
    obtain ⟨cycTop, hcycTop, keepTop, htopPair, _⟩ := singleton_ear_splice
      (properSegmentVertices c r lo n) R.cycle R.hamilton eTop heTop
      (topLiftVertex c r) hzTop hleftTop hrightTop
    have keepTopOld (s : ℕ) (h : OldRankFeasible tw A r s)
        (e : LayerEdge c s)
        (he : EdgeOnCycle e (tw.cycle (oldProperRank tw h)))
        (hlower : ¬sameEdge e (tw.lowerPort (oldProperRank tw h)))
        (hupper : ¬sameEdge e (tw.upperPort (oldProperRank tw h))) :
        EdgeOnCycle (translatedOldEdge tw h e) cycTop := by
      apply keepTop _ (retainedR s h e he hlower hupper)
      by_cases hs : s = C - 1
      · subst s
        simpa only [Subsingleton.elim h hsTop] using
          (translatedOldEdge_same_iff tw hsTop e
            (tw.upperPort (oldProperRank tw hsTop))).not.mpr hupper
      · exact translated_edges_ne_of_rank_ne tw h hsTop e _ hs
    have keepTopSeam (s : ℕ) (h : InterfaceFeasible tw A r s) :
        EdgeOnCycle (translatedSeam tw h) cycTop := by
      apply keepTop _ (seamR s h)
      exact translatedSeam_ne_within_slab tw h hsTop _
    by_cases hbot : r ≤ A
    · have hlo1 : lo = 1 := by
        simp only [lo, liftLo]
        omega
      subst lo
      have hsBot : OldRankFeasible tw A r 1 := by
        refine ⟨by omega, tw.capacity_nontrivial, by omega, ?_⟩
        omega
      have hsBotLo : OldRankFeasible tw A r (liftLo C A r) := by
        simpa [hlo1] using hsBot
      let eBot := translatedOldEdge tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have heBotR : EdgeOnCycle eBot R.cycle := R.lower_on hsBotLo
      have hneEnds : ¬sameEdge eBot eTop := by
        by_cases hC2 : C = 2
        · intro hsame
          have hendsBot := translatedOldEdge_endpoints tw hsBotLo
            (tw.lowerPort (oldProperRank tw hsBotLo))
          have recover : ∀ {x y : Fin d → ℕ},
              slabVertex x (r - liftLo C A r) =
                slabVertex y (r - (C - 1)) → x = y := by
            intro x y hxy
            have ht : r - (C - 1) = r - liftLo C A r := by omega
            rw [ht] at hxy
            exact (slabVertex_injective_fixed hxy).1
          have hsameOld :
              (((tw.lowerPort (oldProperRank tw hsBotLo)).left =
                  (tw.upperPort (oldProperRank tw hsTop)).left ∧
                (tw.lowerPort (oldProperRank tw hsBotLo)).right =
                  (tw.upperPort (oldProperRank tw hsTop)).right) ∨
               ((tw.lowerPort (oldProperRank tw hsBotLo)).left =
                  (tw.upperPort (oldProperRank tw hsTop)).right ∧
                (tw.lowerPort (oldProperRank tw hsBotLo)).right =
                  (tw.upperPort (oldProperRank tw hsTop)).left)) := by
            rcases hsame with hsame | hsame
            · exact Or.inl ⟨recover (hendsBot.1.symm.trans
                  (hsame.1.trans hendsTop.1)),
                recover (hendsBot.2.symm.trans
                  (hsame.2.trans hendsTop.2))⟩
            · exact Or.inr ⟨recover (hendsBot.1.symm.trans
                  (hsame.1.trans hendsTop.2)),
                recover (hendsBot.2.symm.trans
                  (hsame.2.trans hendsTop.1))⟩
          have hrank : oldProperRank tw hsBotLo =
              oldProperRank tw hsTop := by
            apply Subtype.ext
            simp only [oldProperRank]
            omega
          exact tower_ports_endpoint_distinct_of_rank_eq tw _ _ hrank hsameOld
        · apply translated_edges_ne_of_rank_ne tw hsBotLo hsTop
          omega
      have heBot : EdgeOnCycle eBot cycTop :=
        keepTop eBot heBotR hneEnds
      have hendsBot := translatedOldEdge_endpoints tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have hearBot := tw.bottom_singleton
      have hrankBot : oldProperRank tw hsBotLo =
          bottomRank c tw.capacity_nontrivial := by
        apply Subtype.ext
        simp only [oldProperRank, bottomRank]
        omega
      have hleftBot : (Gamma (appendCapacity c A) r).Adj
          eBot.left (bottomLiftVertex (d := d) r) := by
        rw [hendsBot.1]
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
          rw [hrankBot]
          exact hearBot.1
        have hcross := cross_directedUnitTransfer_of_lessDot
          (t := r - 1) hcover
        have hgap : r - 1 + 1 = r := by omega
        change DirectedUnitTransfer _ _
        simpa [eBot, bottomLiftVertex, hlo1, hgap] using hcross
      have hrightBot : (Gamma (appendCapacity c A) r).Adj
          (bottomLiftVertex (d := d) r) eBot.right := by
        rw [hendsBot.2]
        apply directedUnitTransfer_symm
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).right := by
          rw [hrankBot]
          exact hearBot.2
        have hcross := cross_directedUnitTransfer_of_lessDot
          (t := r - 1) hcover
        have hgap : r - 1 + 1 = r := by omega
        simpa [eBot, bottomLiftVertex, hlo1, hgap] using hcross
      have hzBot : bottomLiftVertex (d := d) r ∉
          insert (topLiftVertex c r)
            (properSegmentVertices c r (liftLo C A r) n) := by
        rw [Finset.mem_insert]
        push_neg
        constructor
        · intro heq
          have hlast := congrFun heq (Fin.last d)
          simp [bottomLiftVertex, topLiftVertex] at hlast
          omega
        · exact bottomLiftVertex_not_segment hlo
            (by simpa [hhin] using hhir)
      obtain ⟨cyc, hcyc, keepBot, hbotPair, _⟩ := singleton_ear_splice
        (insert (topLiftVertex c r)
          (properSegmentVertices c r (liftLo C A r) n))
        cycTop hcycTop eBot heBot (bottomLiftVertex (d := d) r)
        hzBot hleftBot hrightBot
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_pos htop, if_pos hbot] at hpop
      rw [← hpop] at hcyc
      refine ⟨{
        cycle := cyc
        hamilton := hcyc
        retained := ?_
        seam_on := ?_
        bottom_port := ?_
        top_port := ?_ }⟩
      · intro s h e he hlower hupper
        apply keepBot _ (keepTopOld s h e he hlower hupper)
        by_cases hs : s = liftLo C A r
        · subst s
          simpa only [Subsingleton.elim h hsBotLo] using
            (translatedOldEdge_same_iff tw hsBotLo e
              (tw.lowerPort (oldProperRank tw hsBotLo))).not.mpr hlower
        · exact translated_edges_ne_of_rank_ne tw h hsBotLo e _ hs
      · intro s h
        apply keepBot _ (keepTopSeam s h)
        exact translatedSeam_ne_within_slab tw h hsBotLo _
      · intro hr1
        let pBot : LayerEdge (appendCapacity c A) r :=
          { left := eBot.left
            right := bottomLiftVertex (d := d) r
            left_mem := eBot.left_mem
            right_mem := mem_layerVertices_iff.mpr (by
              simpa [bottomLiftVertex] using
                (slabVertex_inLayer (c := c) (A := A) (s := 0) (t := r)
                  (x := fun _ => 0) ⟨fun _ => Nat.zero_le _, by simp⟩ hbot))
            adjacent := hleftBot }
        refine ⟨pBot, Or.inl (by simpa [pBot] using hbotPair), ?_, ?_, ?_⟩
        · rw [show pBot.left = slabVertex
              (tw.lowerPort (oldProperRank tw hsBotLo)).left 0 by
            rw [show pBot.left = eBot.left by rfl, hendsBot.1]
            congr 1
            omega]
          have hcover : LessDot (fun _ => 0)
              (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
            rw [hrankBot]
            exact hearBot.1
          simpa using slabVertex_lessDot_fixed hcover 0
        · change LessDot (fun _ => 0)
            (bottomLiftVertex (d := d) r)
          rw [← slabVertex_zero_zero (d := d)]
          simpa [bottomLiftVertex, hr1] using
            slabVertex_lessDot_succ (fun _ : Fin d => 0) 0
        · intro s h f hsame
          have hf := translatedOldEdge_endpoints tw h f
          apply sameEdge_ne_of_last_coordinate pBot
            (translatedOldEdge tw h f) ?_ ?_ hsame
          · have hpLeft : pBot.left (Fin.last d) = r - 1 := by
              rw [show pBot.left = eBot.left by rfl, hendsBot.1]
              simp only [slabVertex_last]
              omega
            have hpRight : pBot.right (Fin.last d) = r := by
              simp [pBot, bottomLiftVertex]
            omega
          · rw [hf.1, hf.2]
            simp only [slabVertex_last]
      · intro hrTop
        rw [capacity_appendCapacity] at hrTop
        omega
    · have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_pos htop, if_neg hbot] at hpop
      rw [← hpop] at hcycTop
      refine ⟨{
        cycle := cycTop
        hamilton := hcycTop
        retained := keepTopOld
        seam_on := keepTopSeam
        bottom_port := ?_
        top_port := ?_ }⟩
      · intro hr1
        omega
      · intro hrTop
        rw [capacity_appendCapacity] at hrTop
        let pTop : LayerEdge (appendCapacity c A) r :=
          { left := eTop.left
            right := topLiftVertex c r
            left_mem := eTop.left_mem
            right_mem := mem_layerVertices_iff.mpr (by
              have hcap : capacity c ≤ r := by simpa [C] using htop
              have hm := slabVertex_inLayer (c := c) (A := A)
                (s := capacity c) (t := r - capacity c) (x := c)
                ⟨fun _ => le_rfl, rfl⟩ (by omega)
              change InLayer (appendCapacity c A) r
                (slabVertex c (r - capacity c))
              simpa only [Nat.add_sub_of_le hcap] using hm)
            adjacent := hleftTop }
        refine ⟨pTop, Or.inl (by simpa [pTop] using htopPair), ?_, ?_, ?_⟩
        · rw [show pTop.left = slabVertex
              (tw.upperPort (oldProperRank tw hsTop)).left A by
            rw [show pTop.left = eTop.left by rfl, hendsTop.1]
            congr 1
            omega]
          have hcover : LessDot
              (tw.upperPort (oldProperRank tw hsTop)).left c := by
            simpa [oldProperRank, topRank, C] using hearTop.1
          simpa [appendCapacity, slabVertex] using
            slabVertex_lessDot_fixed hcover A
        · change LessDot (topLiftVertex c r) (appendCapacity c A)
          have hs := slabVertex_lessDot_succ c (A - 1)
          have hrLast : r - capacity c = A - 1 := by
            dsimp only [C] at htop
            omega
          have hAsucc : A - 1 + 1 = A := by omega
          change LessDot (slabVertex c (r - capacity c))
            (slabVertex c A)
          rw [hrLast, ← hAsucc]
          exact hs
        · intro s h f hsame
          have hf := translatedOldEdge_endpoints tw h f
          apply sameEdge_ne_of_last_coordinate pTop
            (translatedOldEdge tw h f) ?_ ?_ hsame
          · have hpLeft : pTop.left (Fin.last d) = r - (C - 1) := by
              rw [show pTop.left = eTop.left by rfl, hendsTop.1]
              simp only [slabVertex_last]
            have hpRight : pTop.right (Fin.last d) = r - C := by
              simp [pTop, topLiftVertex, C]
            omega
          · rw [hf.1, hf.2]
            simp only [slabVertex_last]
  · by_cases hbot : r ≤ A
    · have hlo1 : lo = 1 := by
        simp only [lo, liftLo]
        omega
      subst lo
      have hsBot : OldRankFeasible tw A r 1 := by
        refine ⟨by omega, tw.capacity_nontrivial, by omega, ?_⟩
        omega
      have hsBotLo : OldRankFeasible tw A r (liftLo C A r) := by
        simpa [hlo1] using hsBot
      let eBot := translatedOldEdge tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have heBot : EdgeOnCycle eBot R.cycle := R.lower_on hsBotLo
      have hendsBot := translatedOldEdge_endpoints tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have hearBot := tw.bottom_singleton
      have hrankBot : oldProperRank tw hsBotLo =
          bottomRank c tw.capacity_nontrivial := by
        apply Subtype.ext
        simp only [oldProperRank, bottomRank]
        omega
      have hleftBot : (Gamma (appendCapacity c A) r).Adj
          eBot.left (bottomLiftVertex (d := d) r) := by
        rw [hendsBot.1]
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
          rw [hrankBot]
          exact hearBot.1
        have hcross := cross_directedUnitTransfer_of_lessDot
          (t := r - 1) hcover
        have hgap : r - 1 + 1 = r := by omega
        change DirectedUnitTransfer _ _
        simpa [eBot, bottomLiftVertex, hlo1, hgap] using hcross
      have hrightBot : (Gamma (appendCapacity c A) r).Adj
          (bottomLiftVertex (d := d) r) eBot.right := by
        rw [hendsBot.2]
        apply directedUnitTransfer_symm
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).right := by
          rw [hrankBot]
          exact hearBot.2
        have hcross := cross_directedUnitTransfer_of_lessDot
          (t := r - 1) hcover
        have hgap : r - 1 + 1 = r := by omega
        simpa [eBot, bottomLiftVertex, hlo1, hgap] using hcross
      have hzBot := bottomLiftVertex_not_segment (c := c) (r := r)
        (lo := liftLo C A r) (n := n) hlo
        (by simpa [hhin] using hhir)
      obtain ⟨cyc, hcyc, keepBot, hbotPair, _⟩ := singleton_ear_splice
        (properSegmentVertices c r (liftLo C A r) n)
        R.cycle R.hamilton eBot heBot
        (bottomLiftVertex (d := d) r) hzBot hleftBot hrightBot
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_neg htop, if_pos hbot] at hpop
      rw [← hpop] at hcyc
      refine ⟨{
        cycle := cyc
        hamilton := hcyc
        retained := ?_
        seam_on := ?_
        bottom_port := ?_
        top_port := ?_ }⟩
      · intro s h e he hlower hupper
        apply keepBot _ (retainedR s h e he hlower hupper)
        by_cases hs : s = liftLo C A r
        · subst s
          simpa only [Subsingleton.elim h hsBotLo] using
            (translatedOldEdge_same_iff tw hsBotLo e
              (tw.lowerPort (oldProperRank tw hsBotLo))).not.mpr hlower
        · exact translated_edges_ne_of_rank_ne tw h hsBotLo e _ hs
      · intro s h
        apply keepBot _ (seamR s h)
        exact translatedSeam_ne_within_slab tw h hsBotLo _
      · intro hr1
        let pBot : LayerEdge (appendCapacity c A) r :=
          { left := eBot.left
            right := bottomLiftVertex (d := d) r
            left_mem := eBot.left_mem
            right_mem := mem_layerVertices_iff.mpr (by
              simpa [bottomLiftVertex] using
                (slabVertex_inLayer (c := c) (A := A) (s := 0) (t := r)
                  (x := fun _ => 0) ⟨fun _ => Nat.zero_le _, by simp⟩ hbot))
            adjacent := hleftBot }
        refine ⟨pBot, Or.inl (by simpa [pBot] using hbotPair), ?_, ?_, ?_⟩
        · rw [show pBot.left = slabVertex
              (tw.lowerPort (oldProperRank tw hsBotLo)).left 0 by
            rw [show pBot.left = eBot.left by rfl, hendsBot.1]
            congr 1
            omega]
          have hcover : LessDot (fun _ => 0)
              (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
            rw [hrankBot]
            exact hearBot.1
          simpa using slabVertex_lessDot_fixed hcover 0
        · change LessDot (fun _ => 0)
            (bottomLiftVertex (d := d) r)
          rw [← slabVertex_zero_zero (d := d)]
          simpa [bottomLiftVertex, hr1] using
            slabVertex_lessDot_succ (fun _ : Fin d => 0) 0
        · intro s h f hsame
          have hf := translatedOldEdge_endpoints tw h f
          apply sameEdge_ne_of_last_coordinate pBot
            (translatedOldEdge tw h f) ?_ ?_ hsame
          · have hpLeft : pBot.left (Fin.last d) = r - 1 := by
              rw [show pBot.left = eBot.left by rfl, hendsBot.1]
              simp only [slabVertex_last]
              omega
            have hpRight : pBot.right (Fin.last d) = r := by
              simp [pBot, bottomLiftVertex]
            omega
          · rw [hf.1, hf.2]
            simp only [slabVertex_last]
      · intro hrTop
        rw [capacity_appendCapacity] at hrTop
        omega
    · have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_neg htop, if_neg hbot] at hpop
      have hcyc := R.hamilton
      rw [← hpop] at hcyc
      refine ⟨{
        cycle := R.cycle
        hamilton := hcyc
        retained := retainedR
        seam_on := seamR
        bottom_port := ?_
        top_port := ?_ }⟩
      · intro hr1
        omega
      · intro hrTop
        rw [capacity_appendCapacity] at hrTop
        omega

#print axioms intervalSpliceData_nonempty

end Brualdi.RealizationGraph.CycleTheorem
