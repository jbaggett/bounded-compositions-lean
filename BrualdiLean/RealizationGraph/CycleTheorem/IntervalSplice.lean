/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.EarSplice
import BrualdiLean.RealizationGraph.CycleTheorem.Statements

/-!
# Lemma T2.1 of the cycle-tower supplement: the full tower interval splice

(Lemma 3.1 of the cycle-theorem draft these modules were written against.)

The proper old ranks are spliced by `properSegment_nonempty`.  The only
remaining vertices are the optional local-rank-zero and local-rank-capacity
singletons, which are installed as ears on the recorded endpoint ports.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

def liftLo (C A r : ℕ) : ℕ := max 1 (r - A)
def liftHi (C r : ℕ) : ℕ := min (C - 1) r

theorem lift_interval_bounds {C A r : ℕ} (hC : 1 < C) (hA : 0 < A)
    (hr0 : 0 < r) (hrT : r < C + A) :
    0 < liftLo C A r ∧ liftLo C A r ≤ liftHi C r ∧
      liftHi C r < C ∧ liftHi C r ≤ r ∧ r - liftLo C A r ≤ A := by
  simp only [liftLo, liftHi]
  omega

def bottomLiftVertex {d : ℕ} (r : ℕ) : Fin (d + 1) → ℕ :=
  slabVertex (fun _ => 0) r

def topLiftVertex {d : ℕ} (c : Fin d → ℕ) (r : ℕ) :
    Fin (d + 1) → ℕ :=
  slabVertex c (r - capacity c)

def liftPopulation {d : ℕ} (c : Fin d → ℕ) (A r : ℕ) :
    Finset (Fin (d + 1) → ℕ) :=
  let proper := properSegmentVertices c r (liftLo (capacity c) A r)
    (liftHi (capacity c) r - liftLo (capacity c) A r)
  let withTop := if capacity c ≤ r then insert (topLiftVertex c r) proper
    else proper
  if r ≤ A then insert (bottomLiftVertex (d := d) r) withTop else withTop

theorem function_eq_zero_of_sum_eq_zero {d : ℕ} (x : Fin d → ℕ)
    (hx : ∑ i, x i = 0) : x = fun _ => 0 := by
  funext i
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin d)), x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (by
      simpa using hx)
  exact hall i (Finset.mem_univ i)

theorem function_eq_of_le_of_sum_eq {d : ℕ} {x c : Fin d → ℕ}
    (hle : ∀ i, x i ≤ c i) (hsum : ∑ i, x i = ∑ i, c i) : x = c := by
  funext i
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin d)), x j = c j :=
    (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin d)))
      (fun j _ => hle j)).mp (by simpa using hsum)
  exact hall i (Finset.mem_univ i)

theorem oldPart_decomposition {d : ℕ} (z : Fin (d + 1) → ℕ) :
    slabVertex (Fin.init z) (z (Fin.last d)) = z := by
  exact Fin.snoc_init_self z

theorem layerVertices_eq_liftPopulation {d : ℕ} {c : Fin d → ℕ}
    {A r : ℕ} (hC : 1 < capacity c) (hA : 0 < A)
    (hr0 : 0 < r) (hrT : r < capacity c + A) :
    layerVertices (appendCapacity c A) r = liftPopulation c A r := by
  apply Finset.ext
  intro z
  let oldPart : Fin d → ℕ := Fin.init z
  let lastCoord := z (Fin.last d)
  let oldSum := ∑ i, oldPart i
  have hb := lift_interval_bounds hC hA hr0 hrT
  have hspan : liftLo (capacity c) A r +
      (liftHi (capacity c) r - liftLo (capacity c) A r) =
      liftHi (capacity c) r := Nat.add_sub_of_le hb.2.1
  constructor
  · intro hz
    have hzLayer := mem_layerVertices_iff.mp hz
    have hxle : ∀ i, oldPart i ≤ c i := by
      intro i
      change z i.castSucc ≤ c i
      simpa [appendCapacity] using hzLayer.1 i.castSucc
    have htA : lastCoord ≤ A := by
      simpa [lastCoord, appendCapacity] using hzLayer.1 (Fin.last d)
    have hsum : oldSum + lastCoord = r := by
      have hzsum := hzLayer.2
      rw [Fin.sum_univ_castSucc] at hzsum
      change (∑ i : Fin d, z i.castSucc) + z (Fin.last d) = r
      exact hzsum
    have hsC : oldSum ≤ capacity c := by
      dsimp only [oldSum, capacity]
      exact Finset.sum_le_sum fun i _ => hxle i
    have hzdecomp : slabVertex oldPart lastCoord = z := oldPart_decomposition z
    by_cases hs0 : oldSum = 0
    · have hx0 : oldPart = fun _ => 0 :=
        function_eq_zero_of_sum_eq_zero oldPart hs0
      have ht : lastCoord = r := by omega
      have hzbot : z = bottomLiftVertex (d := d) r := by
        rw [← hzdecomp, hx0, ht]
        rfl
      rw [hzbot]
      simp only [liftPopulation, if_pos (show r ≤ A by omega),
        Finset.mem_insert, true_or]
    · by_cases hsTop : capacity c ≤ oldSum
      · have hsEq : oldSum = capacity c := by omega
        have hxc : oldPart = c := function_eq_of_le_of_sum_eq hxle (by
          simpa [oldSum, capacity] using hsEq)
        have ht : lastCoord = r - capacity c := by omega
        have hrC : capacity c ≤ r := by omega
        have hztop : z = topLiftVertex c r := by
          rw [← hzdecomp, hxc, ht]
          rfl
        rw [hztop]
        simp only [liftPopulation, if_pos hrC]
        split <;> simp
      · have hsPos : 0 < oldSum := Nat.pos_of_ne_zero hs0
        have hsLt : oldSum < capacity c := by omega
        have hsr : oldSum ≤ r := by omega
        have htEq : lastCoord = r - oldSum := by omega
        have hsLo : liftLo (capacity c) A r ≤ oldSum := by
          simp only [liftLo]
          omega
        have hsHi : oldSum ≤ liftHi (capacity c) r := by
          simp only [liftHi]
          omega
        have hslab : z ∈ slabVertices c oldSum (r - oldSum) := by
          rw [mem_slabVertices_iff]
          refine ⟨oldPart, mem_layerVertices_iff.mpr ⟨hxle, rfl⟩, ?_⟩
          rw [← hzdecomp, htEq]
        have hproper : z ∈ properSegmentVertices c r
            (liftLo (capacity c) A r)
            (liftHi (capacity c) r - liftLo (capacity c) A r) := by
          rw [mem_properSegmentVertices_iff]
          refine ⟨oldSum, hsLo, ?_, hslab⟩
          omega
        simp only [liftPopulation]
        split <;> split <;> simp_all
  · intro hz
    simp only [liftPopulation] at hz
    split at hz
    next hbot =>
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · apply mem_layerVertices_iff.mpr
        have hmem := slabVertex_inLayer (c := c) (A := A) (s := 0)
          (t := r) (x := fun _ => 0)
          ⟨fun _ => Nat.zero_le _, by simp⟩ hbot
        simpa [bottomLiftVertex] using hmem
      · split at hz
        next htop =>
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · apply mem_layerVertices_iff.mpr
            have hmem := slabVertex_inLayer (c := c) (A := A)
              (s := capacity c) (t := r - capacity c) (x := c)
              ⟨fun _ => le_rfl, rfl⟩ (by omega)
            simpa [topLiftVertex, Nat.add_sub_of_le htop] using hmem
          · rw [mem_properSegmentVertices_iff] at hz
            obtain ⟨s, hsLo, hsHi, hz⟩ := hz
            obtain ⟨x, hx, rfl⟩ := mem_slabVertices_iff.mp hz
            apply mem_layerVertices_iff.mpr
            have hsr : s ≤ r := by
              omega
            have htA : r - s ≤ A := by
              simp only [liftLo] at hsLo
              omega
            simpa [Nat.add_sub_of_le hsr] using
              slabVertex_inLayer (c := c) (A := A)
                (mem_layerVertices_iff.mp hx) htA
        next htop =>
          rw [mem_properSegmentVertices_iff] at hz
          obtain ⟨s, hsLo, hsHi, hz⟩ := hz
          obtain ⟨x, hx, rfl⟩ := mem_slabVertices_iff.mp hz
          apply mem_layerVertices_iff.mpr
          have hsr : s ≤ r := by
            exact hsHi.trans (by
              omega)
          have htA : r - s ≤ A := by
            simp only [liftLo] at hsLo
            omega
          simpa [Nat.add_sub_of_le hsr] using
            slabVertex_inLayer (c := c) (A := A)
              (mem_layerVertices_iff.mp hx) htA
    next hbot =>
      split at hz
      next htop =>
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · apply mem_layerVertices_iff.mpr
          have hmem := slabVertex_inLayer (c := c) (A := A)
            (s := capacity c) (t := r - capacity c) (x := c)
            ⟨fun _ => le_rfl, rfl⟩ (by omega)
          simpa [topLiftVertex, Nat.add_sub_of_le htop] using hmem
        · rw [mem_properSegmentVertices_iff] at hz
          obtain ⟨s, hsLo, hsHi, hz⟩ := hz
          obtain ⟨x, hx, rfl⟩ := mem_slabVertices_iff.mp hz
          apply mem_layerVertices_iff.mpr
          have hsr : s ≤ r := by
            exact hsHi.trans (by
              omega)
          have htA : r - s ≤ A := by
            simp only [liftLo] at hsLo
            omega
          simpa [Nat.add_sub_of_le hsr] using
            slabVertex_inLayer (c := c) (A := A)
              (mem_layerVertices_iff.mp hx) htA
      next htop =>
        rw [mem_properSegmentVertices_iff] at hz
        obtain ⟨s, hsLo, hsHi, hz⟩ := hz
        obtain ⟨x, hx, rfl⟩ := mem_slabVertices_iff.mp hz
        apply mem_layerVertices_iff.mpr
        have hsr : s ≤ r := by
          exact hsHi.trans (by
            omega)
        have htA : r - s ≤ A := by
          simp only [liftLo] at hsLo
          omega
        simpa [Nat.add_sub_of_le hsr] using
          slabVertex_inLayer (c := c) (A := A)
            (mem_layerVertices_iff.mp hx) htA

theorem topLiftVertex_not_segment {d : ℕ} {c : Fin d → ℕ}
    {A r lo n : ℕ} (hrC : capacity c ≤ r)
    (hhi : lo + n < capacity c) :
    topLiftVertex c r ∉ properSegmentVertices c r lo n := by
  intro hz
  rw [mem_properSegmentVertices_iff] at hz
  obtain ⟨s, _, hs, hz⟩ := hz
  obtain ⟨x, _, heq⟩ := mem_slabVertices_iff.mp hz
  have hlast := congrFun heq (Fin.last d)
  simp only [topLiftVertex, slabVertex_last] at hlast
  omega

theorem bottomLiftVertex_not_segment {d : ℕ} {c : Fin d → ℕ}
    {r lo n : ℕ} (hlo : 0 < lo) (hhi : lo + n ≤ r) :
    bottomLiftVertex (d := d) r ∉ properSegmentVertices c r lo n := by
  intro hz
  rw [mem_properSegmentVertices_iff] at hz
  obtain ⟨s, hs, _, hz⟩ := hz
  obtain ⟨x, _, heq⟩ := mem_slabVertices_iff.mp hz
  have hlast := congrFun heq (Fin.last d)
  simp only [bottomLiftVertex, slabVertex_last] at hlast
  omega

theorem tower_ports_endpoint_distinct_of_rank_eq {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (p q : ProperRank c) (hpq : p = q) :
    ¬(((tw.lowerPort p).left = (tw.upperPort q).left ∧
        (tw.lowerPort p).right = (tw.upperPort q).right) ∨
      ((tw.lowerPort p).left = (tw.upperPort q).right ∧
        (tw.lowerPort p).right = (tw.upperPort q).left)) := by
  subst q
  exact tw.ports_distinct p

theorem lowerPort_endpoints_eq_of_rank_eq {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (p q : ProperRank c) (hpq : p = q) :
    (tw.lowerPort p).left = (tw.lowerPort q).left ∧
      (tw.lowerPort p).right = (tw.lowerPort q).right := by
  subst q
  exact ⟨rfl, rfl⟩

/-- **Lemma T2.1 (tower interval splice)**, cycle-tower supplement. -/
theorem intervalSplice : IntervalSpliceStatement := by
  intro d c A hA tw r hr0 hrT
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
    obtain ⟨cycTop, hcycTop, keepTop, _, _⟩ := singleton_ear_splice
      (properSegmentVertices c r lo n) R.cycle R.hamilton eTop heTop
      (topLiftVertex c r) hzTop hleftTop hrightTop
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
      have heBotR : EdgeOnCycle eBot R.cycle := by
        exact R.lower_on hsBotLo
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
          have hrank : oldProperRank tw hsBotLo = oldProperRank tw hsTop := by
            apply Subtype.ext
            simp only [oldProperRank]
            omega
          exact tower_ports_endpoint_distinct_of_rank_eq tw _ _ hrank hsameOld
        · apply translated_edges_ne_of_rank_ne tw hsBotLo hsTop
          omega
      have heBot : EdgeOnCycle eBot cycTop := keepTop eBot heBotR hneEnds
      have hendsBot := translatedOldEdge_endpoints tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have hearBot := tw.bottom_singleton
      have hrankBot : oldProperRank tw hsBotLo =
          bottomRank c tw.capacity_nontrivial := by
        apply Subtype.ext
        simp only [oldProperRank, bottomRank]
        omega
      have hportBot := lowerPort_endpoints_eq_of_rank_eq tw _ _ hrankBot
      have hleftBot : (Gamma (appendCapacity c A) r).Adj
          eBot.left (bottomLiftVertex (d := d) r) := by
        rw [hendsBot.1]
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
          rw [hportBot.1]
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
          rw [hportBot.2]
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
        · exact bottomLiftVertex_not_segment hlo (by simpa [hhin] using hhir)
      obtain ⟨cyc, hcyc, _, _, _⟩ := singleton_ear_splice
        (insert (topLiftVertex c r)
          (properSegmentVertices c r (liftLo C A r) n))
        cycTop hcycTop eBot heBot (bottomLiftVertex (d := d) r)
        hzBot hleftBot hrightBot
      refine ⟨cyc, ?_⟩
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_pos htop, if_pos hbot] at hpop
      rw [← hpop] at hcyc
      exact hcyc
    · refine ⟨cycTop, ?_⟩
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_pos htop, if_neg hbot] at hpop
      rw [← hpop] at hcycTop
      exact hcycTop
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
      have heBot : EdgeOnCycle eBot R.cycle := by
        exact R.lower_on hsBotLo
      have hendsBot := translatedOldEdge_endpoints tw hsBotLo
        (tw.lowerPort (oldProperRank tw hsBotLo))
      have hearBot := tw.bottom_singleton
      have hrankBot : oldProperRank tw hsBotLo =
          bottomRank c tw.capacity_nontrivial := by
        apply Subtype.ext
        simp only [oldProperRank, bottomRank]
        omega
      have hportBot := lowerPort_endpoints_eq_of_rank_eq tw _ _ hrankBot
      have hleftBot : (Gamma (appendCapacity c A) r).Adj
          eBot.left (bottomLiftVertex (d := d) r) := by
        rw [hendsBot.1]
        have hcover : LessDot (fun _ => 0)
            (tw.lowerPort (oldProperRank tw hsBotLo)).left := by
          rw [hportBot.1]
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
          rw [hportBot.2]
          exact hearBot.2
        have hcross := cross_directedUnitTransfer_of_lessDot
          (t := r - 1) hcover
        have hgap : r - 1 + 1 = r := by omega
        simpa [eBot, bottomLiftVertex, hlo1, hgap] using hcross
      have hzBot := bottomLiftVertex_not_segment (c := c) (r := r)
        (lo := liftLo C A r) (n := n) hlo
        (by simpa [hhin] using hhir)
      obtain ⟨cyc, hcyc, _, _, _⟩ := singleton_ear_splice
        (properSegmentVertices c r (liftLo C A r) n)
        R.cycle R.hamilton eBot heBot
        (bottomLiftVertex (d := d) r) hzBot hleftBot hrightBot
      refine ⟨cyc, ?_⟩
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_neg htop, if_pos hbot] at hpop
      rw [← hpop] at hcyc
      exact hcyc
    · refine ⟨R.cycle, ?_⟩
      have hpop := layerVertices_eq_liftPopulation
        tw.capacity_nontrivial hA hr0 hrT
      rw [liftPopulation, if_neg htop, if_neg hbot] at hpop
      have hcyc := R.hamilton
      rw [← hpop] at hcyc
      exact hcyc

#print axioms layerVertices_eq_liftPopulation
#print axioms intervalSplice

end Brualdi.RealizationGraph.CycleTheorem
