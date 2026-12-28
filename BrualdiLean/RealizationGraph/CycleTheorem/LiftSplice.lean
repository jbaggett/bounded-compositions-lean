/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.LiftBasics

/-!
# Recursive splice of the proper slabs

The segment starts at local rank `lo` and contains `n+1` consecutive proper
old ranks.  Its final-coordinate slabs therefore run in the opposite order.
The result records exactly which old port edges were consumed and retains
all other old cycle edges, as well as every installed seam edge.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def OldRankFeasible {d : ℕ} {c : Fin d → ℕ} (tw : CycleTower c)
    (A r s : ℕ) : Prop :=
  0 < s ∧ s < capacity c ∧ s ≤ r ∧ r - s ≤ A

def oldProperRank {d : ℕ} {c : Fin d → ℕ} (tw : CycleTower c)
    {A r s : ℕ} (h : OldRankFeasible tw A r s) : ProperRank c :=
  ⟨s, h.1, h.2.1⟩

def translatedOldEdge {d : ℕ} {c : Fin d → ℕ} (tw : CycleTower c)
    {A r s : ℕ} (h : OldRankFeasible tw A r s) (e : LayerEdge c s) :
    LayerEdge (appendCapacity c A) r :=
  liftLayerEdgeAt e h.2.2.2 (Nat.add_sub_of_le h.2.2.1)

def translatedOldCycle {d : ℕ} {c : Fin d → ℕ} (tw : CycleTower c)
    {A r s : ℕ} (h : OldRankFeasible tw A r s) :
    List (Fin (d + 1) → ℕ) :=
  (tw.cycle (oldProperRank tw h)).map fun x => slabVertex x (r - s)

theorem translatedOldCycle_hamilton {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s) :
    IsHamiltonCycle
      (inducedListedGraph (Gamma (appendCapacity c A) r)
        (slabVertices c s (r - s)))
      (translatedOldCycle tw h) := by
  simpa [translatedOldCycle, oldProperRank, Nat.add_sub_of_le h.2.2.1] using
    (liftCycle_hamilton h.2.2.2 (tw.cycle_hamilton (oldProperRank tw h)))

theorem translatedOldEdge_on_cycle {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e : LayerEdge c s) (he : EdgeOnCycle e (tw.cycle (oldProperRank tw h))) :
    EdgeOnCycle (translatedOldEdge tw h e) (translatedOldCycle tw h) := by
  exact edgeOnCycle_lift e _ h.2.2.2 (Nat.add_sub_of_le h.2.2.1) he

theorem translatedOldEdge_same_iff {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e f : LayerEdge c s) :
    sameEdge (translatedOldEdge tw h e) (translatedOldEdge tw h f) ↔
      sameEdge e f := by
  exact sameEdge_liftLayerEdgeAt_iff e f h.2.2.2
    (Nat.add_sub_of_le h.2.2.1)

theorem translatedOldEdge_endpoints {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : OldRankFeasible tw A r s)
    (e : LayerEdge c s) :
    (translatedOldEdge tw h e).left = slabVertex e.left (r - s) ∧
      (translatedOldEdge tw h e).right = slabVertex e.right (r - s) :=
  liftLayerEdgeAt_endpoints e h.2.2.2 (Nat.add_sub_of_le h.2.2.1)

def InterfaceFeasible {d : ℕ} {c : Fin d → ℕ} (tw : CycleTower c)
    (A r s : ℕ) : Prop :=
  0 < s ∧ s + 1 < capacity c ∧ s + 1 ≤ r ∧ r - s ≤ A

theorem interface_low_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    OldRankFeasible tw A r s := by
  rcases h with ⟨hs, hcap, hr, hA⟩
  exact ⟨hs, by omega, by omega, hA⟩

theorem interface_high_feasible {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    OldRankFeasible tw A r (s + 1) := by
  rcases h with ⟨hs, hcap, hr, hA⟩
  refine ⟨by omega, hcap, hr, ?_⟩
  omega

theorem interface_slab_succ_le {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    r - (s + 1) + 1 ≤ A := by
  rcases h with ⟨_, _, hr, hA⟩
  omega

theorem interface_sub_succ {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    r - (s + 1) + 1 = r - s := by
  rcases h with ⟨_, _, hr, _⟩
  omega

theorem interface_sum {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    (s + 1) + (r - (s + 1)) = r := by
  rcases h with ⟨_, _, hr, _⟩
  omega

def towerInterfaceCompatibility {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    EdgeCompatible
      (tw.upperPort (oldProperRank tw (interface_low_feasible tw h)))
      (tw.lowerPort (oldProperRank tw (interface_high_feasible tw h))) := by
  exact tw.compatible (oldProperRank tw (interface_low_feasible tw h)) h.2.1

noncomputable def translatedSeam {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    LayerEdge (appendCapacity c A) r :=
  seamEdgeAt
    (tw.upperPort (oldProperRank tw (interface_low_feasible tw h)))
    (tw.lowerPort (oldProperRank tw (interface_high_feasible tw h)))
    (towerInterfaceCompatibility tw h) (interface_slab_succ_le tw h)
    (interface_sum tw h)

theorem translatedSeam_endpoints {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (h : InterfaceFeasible tw A r s) :
    let low := tw.upperPort (oldProperRank tw (interface_low_feasible tw h))
    let high := tw.lowerPort (oldProperRank tw (interface_high_feasible tw h))
    let hc := towerInterfaceCompatibility tw h
    (translatedSeam tw h).left =
        slabVertex (portMatching low high hc).high0 (r - (s + 1)) ∧
      (translatedSeam tw h).right =
        slabVertex (portMatching low high hc).low0 (r - (s + 1) + 1) := by
  dsimp only
  exact seamEdgeAt_endpoints _ _ _ (interface_slab_succ_le tw h)
    (interface_sum tw h)

/-- The population of local ranks `lo,lo+1,...,lo+n` in their target-rank
slabs.  The recursion order mirrors the cycle splice order. -/
def properSegmentVertices {d : ℕ} (c : Fin d → ℕ) (r lo : ℕ) :
    ℕ → Finset (Fin (d + 1) → ℕ)
  | 0 => slabVertices c lo (r - lo)
  | n + 1 =>
      properSegmentVertices c r (lo + 1) n ∪
        slabVertices c lo (r - lo)

theorem mem_properSegmentVertices_iff {d : ℕ} {c : Fin d → ℕ}
    {r lo n : ℕ} {z : Fin (d + 1) → ℕ} :
    z ∈ properSegmentVertices c r lo n ↔
      ∃ s, lo ≤ s ∧ s ≤ lo + n ∧ z ∈ slabVertices c s (r - s) := by
  induction n generalizing lo with
  | zero =>
      rw [properSegmentVertices]
      constructor
      · intro hz
        exact ⟨lo, le_rfl, le_rfl, hz⟩
      · rintro ⟨s, hs0, hs1, hz⟩
        have hs : s = lo := by omega
        subst s
        exact hz
  | succ n ih =>
      rw [properSegmentVertices, Finset.mem_union, ih]
      constructor
      · rintro (⟨s, hs0, hs1, hz⟩ | hz)
        · exact ⟨s, by omega, by omega, hz⟩
        · exact ⟨lo, le_rfl, by omega, hz⟩
      · rintro ⟨s, hs0, hs1, hz⟩
        by_cases hs : s = lo
        · exact Or.inr (hs ▸ hz)
        · exact Or.inl ⟨s, by omega, by omega, hz⟩

theorem properSegment_disjoint_of_lt {d : ℕ} {c : Fin d → ℕ}
    {r base q n : ℕ} (hqb : q < base) (hhi : base + n ≤ r) :
    Disjoint (properSegmentVertices c r base n)
      (slabVertices c q (r - q)) := by
  induction n generalizing base with
  | zero =>
      apply slabVertices_disjoint
      omega
  | succ n ih =>
      rw [properSegmentVertices]
      apply Finset.disjoint_union_left.mpr
      constructor
      · exact ih (base := base + 1) (by omega) (by omega)
      · apply slabVertices_disjoint
        omega

theorem properSegment_disjoint_lower {d : ℕ} {c : Fin d → ℕ}
    {r lo n : ℕ} (hhi : lo + n + 1 ≤ r) :
    Disjoint (properSegmentVertices c r (lo + 1) n)
      (slabVertices c lo (r - lo)) :=
  properSegment_disjoint_of_lt (by omega) (by omega)

/-- Data returned by splicing a proper-rank segment.  An old edge at offset
`k` survives unless it is the upper port consumed toward offset `k+1` or
the lower port consumed from offset `k-1`. -/
structure ProperSegmentResult {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) (A r lo n : ℕ) where
  cycle : List (Fin (d + 1) → ℕ)
  hamilton : IsHamiltonCycle
    (inducedListedGraph (Gamma (appendCapacity c A) r)
      (properSegmentVertices c r lo n)) cycle
  lower_on : ∀ (h : OldRankFeasible tw A r lo),
    EdgeOnCycle
      (translatedOldEdge tw h (tw.lowerPort (oldProperRank tw h))) cycle
  upper_on : ∀ (s : ℕ), s = lo + n →
    ∀ (h : OldRankFeasible tw A r s),
      EdgeOnCycle
        (translatedOldEdge tw h (tw.upperPort (oldProperRank tw h))) cycle
  retained : ∀ (s : ℕ), lo ≤ s → s ≤ lo + n →
    ∀ (h : OldRankFeasible tw A r s) (e : LayerEdge c s),
      EdgeOnCycle e (tw.cycle (oldProperRank tw h)) →
      (s < lo + n → ¬sameEdge e (tw.upperPort (oldProperRank tw h))) →
      (lo < s → ¬sameEdge e (tw.lowerPort (oldProperRank tw h))) →
      EdgeOnCycle (translatedOldEdge tw h e) cycle
  seam_on : ∀ (s : ℕ), lo ≤ s → s < lo + n →
    ∀ (h : InterfaceFeasible tw A r s),
      EdgeOnCycle (translatedSeam tw h) cycle

theorem translated_edges_ne_of_rank_ne {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s q : ℕ}
    (hs : OldRankFeasible tw A r s) (hq : OldRankFeasible tw A r q)
    (e : LayerEdge c s) (f : LayerEdge c q) (hsq : s ≠ q) :
    ¬sameEdge (translatedOldEdge tw hs e) (translatedOldEdge tw hq f) := by
  rcases hs with ⟨hs0, hsC, hsr, hsA⟩
  rcases hq with ⟨hq0, hqC, hqr, hqA⟩
  apply liftedEdges_ne_of_slab_ne e f hsA hqA
    (Nat.add_sub_of_le hsr) (Nat.add_sub_of_le hqr)
  omega

theorem translatedSeam_ne_within_slab {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s q : ℕ}
    (hs : InterfaceFeasible tw A r s) (hq : OldRankFeasible tw A r q)
    (e : LayerEdge c q) :
    ¬sameEdge (translatedSeam tw hs) (translatedOldEdge tw hq e) := by
  intro heq
  let low : LayerEdge c s :=
    tw.upperPort (oldProperRank tw (interface_low_feasible tw hs))
  let high : LayerEdge c (s + 1) :=
    tw.lowerPort (oldProperRank tw (interface_high_feasible tw hs))
  let hc : EdgeCompatible low high := towerInterfaceCompatibility tw hs
  have hseam := seamEdgeAt_endpoints low high hc
    (interface_slab_succ_le tw hs) (interface_sum tw hs)
  have hold := liftLayerEdgeAt_endpoints e hq.2.2.2
    (Nat.add_sub_of_le hq.2.2.1)
  rcases heq with heq | heq
  · have h0 := congrFun (hseam.1.symm.trans (heq.1.trans hold.1)) (Fin.last d)
    have h1 := congrFun (hseam.2.symm.trans (heq.2.trans hold.2)) (Fin.last d)
    simp only [slabVertex_last] at h0 h1
    omega
  · have h0 := congrFun (hseam.1.symm.trans (heq.1.trans hold.2)) (Fin.last d)
    have h1 := congrFun (hseam.2.symm.trans (heq.2.trans hold.1)) (Fin.last d)
    simp only [slabVertex_last] at h0 h1
    omega

theorem edgeOnCycle_of_sameUndirectedPair_lift {d : ℕ}
    {c : Fin d → ℕ} {r : ℕ} (e : LayerEdge c r)
    (cyc : List (Fin d → ℕ)) {u v : Fin d → ℕ}
    (hpair : sameUndirectedPair e.left e.right u v)
    (hp : (u, v) ∈ cyclePairs cyc) : EdgeOnCycle e cyc := by
  rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl (by simpa [hl, hr] using hp)
  · exact Or.inr (by simpa [hl, hr] using hp)

/-- One interface splice, with transport of every unconsumed edge and the
first installed seam edge. -/
theorem splice_at_tower_interface {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r s : ℕ} (hif : InterfaceFeasible tw A r s)
    (S : Finset (Fin (d + 1) → ℕ))
    (cycA cycB : List (Fin (d + 1) → ℕ))
    (hA : IsHamiltonCycle
      (inducedListedGraph (Gamma (appendCapacity c A) r) S) cycA)
    (hB : IsHamiltonCycle
      (inducedListedGraph (Gamma (appendCapacity c A) r)
        (slabVertices c s (r - s))) cycB)
    (hhigh : EdgeOnCycle
      (translatedOldEdge tw (interface_high_feasible tw hif)
        (tw.lowerPort (oldProperRank tw (interface_high_feasible tw hif)))) cycA)
    (hlow : EdgeOnCycle
      (translatedOldEdge tw (interface_low_feasible tw hif)
        (tw.upperPort (oldProperRank tw (interface_low_feasible tw hif)))) cycB)
    (hdisj : Disjoint S (slabVertices c s (r - s))) :
    ∃ merged,
      IsHamiltonCycle
        (inducedListedGraph (Gamma (appendCapacity c A) r)
          (S ∪ slabVertices c s (r - s))) merged ∧
      (∀ e : LayerEdge (appendCapacity c A) r, EdgeOnCycle e cycA →
        ¬sameEdge e
          (translatedOldEdge tw (interface_high_feasible tw hif)
            (tw.lowerPort (oldProperRank tw (interface_high_feasible tw hif)))) →
        EdgeOnCycle e merged) ∧
      (∀ e : LayerEdge (appendCapacity c A) r, EdgeOnCycle e cycB →
        ¬sameEdge e
          (translatedOldEdge tw (interface_low_feasible tw hif)
            (tw.upperPort (oldProperRank tw (interface_low_feasible tw hif)))) →
        EdgeOnCycle e merged) ∧
      EdgeOnCycle (translatedSeam tw hif) merged := by
  let lowOld : LayerEdge c s :=
    tw.upperPort (oldProperRank tw (interface_low_feasible tw hif))
  let highOld : LayerEdge c (s + 1) :=
    tw.lowerPort (oldProperRank tw (interface_high_feasible tw hif))
  let M := portMatching
    (tw.upperPort (oldProperRank tw (interface_low_feasible tw hif)))
    (tw.lowerPort (oldProperRank tw (interface_high_feasible tw hif)))
    (towerInterfaceCompatibility tw hif)
  let highEdge := translatedOldEdge tw (interface_high_feasible tw hif) highOld
  let lowEdge := translatedOldEdge tw (interface_low_feasible tw hif) lowOld
  obtain ⟨as, hA', hArot⟩ := expose_edge_oriented highEdge hA hhigh
  rcases M.low_pair with hpair | hpair
  · have hlowEnds : lowEdge.left = slabVertex M.low0 (r - s) ∧
        lowEdge.right = slabVertex M.low1 (r - s) := by
      have hends := translatedOldEdge_endpoints tw
        (interface_low_feasible tw hif) lowOld
      rw [hends.1, hends.2]
      exact ⟨congrArg (fun x => slabVertex x (r - s)) hpair.1.symm,
        congrArg (fun x => slabVertex x (r - s)) hpair.2.symm⟩
    obtain ⟨bs, hB', hBrot⟩ := expose_edge_oriented lowEdge hB hlow
    let merged := lozengeSpliceWord highEdge.left highEdge.right as
      lowEdge.left lowEdge.right bs
    have hcross0 : (Gamma (appendCapacity c A) r).Adj
        highEdge.left lowEdge.left := by
      rw [hlowEnds.1]
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      rw [hhighEnds.1, ← M.high_pair.1, ← interface_sub_succ tw hif]
      exact cross_directedUnitTransfer_of_lessDot M.cover0
    have hcross1 : (Gamma (appendCapacity c A) r).Adj
        lowEdge.right highEdge.right := by
      rw [hlowEnds.2]
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      rw [hhighEnds.2, ← M.high_pair.2, ← interface_sub_succ tw hif]
      exact directedUnitTransfer_symm
        (cross_directedUnitTransfer_of_lessDot M.cover1)
    have hspl := marked_lozenge_splice (Gamma (appendCapacity c A) r)
      S (slabVertices c s (r - s)) highEdge.left highEdge.right
      lowEdge.left lowEdge.right as bs hA' hB' hdisj hcross0 hcross1
    refine ⟨merged, hspl.1, ?_, ?_, ?_⟩
    · intro e he hne
      exact edgeOnCycle_lozengeSplice_left e _ _ _ _ _ _
        ((hArot e).mpr he) (by simpa [sameEdge_iff_sameUndirectedPair] using hne)
    · intro e he hne
      exact edgeOnCycle_lozengeSplice_right e _ _ _ _ _ _
        ((hBrot e).mpr he) (by simpa [sameEdge_iff_sameUndirectedPair] using hne)
    · have hseamEnds := translatedSeam_endpoints tw hif
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      have hseamHigh : (translatedSeam tw hif).left = highEdge.left := by
        calc
          (translatedSeam tw hif).left = slabVertex M.high0 (r - (s + 1)) := by
            simpa [lowOld, highOld, M] using hseamEnds.1
          _ = slabVertex highOld.left (r - (s + 1)) :=
            congrArg (fun x => slabVertex x (r - (s + 1))) M.high_pair.1
          _ = highEdge.left := hhighEnds.1.symm
      have hseamLow : (translatedSeam tw hif).right = lowEdge.left := by
        calc
          (translatedSeam tw hif).right =
              slabVertex M.low0 (r - (s + 1) + 1) := by
            simpa [lowOld, highOld, M] using hseamEnds.2
          _ = slabVertex M.low0 (r - s) := by rw [interface_sub_succ tw hif]
          _ = lowEdge.left := hlowEnds.1.symm
      apply edgeOnCycle_of_sameUndirectedPair_lift (translatedSeam tw hif) merged
        (Or.inl ⟨hseamHigh, hseamLow⟩) hspl.2.1
  · let lowRev : LayerEdge (appendCapacity c A) r :=
      { left := lowEdge.right
        right := lowEdge.left
        left_mem := lowEdge.right_mem
        right_mem := lowEdge.left_mem
        adjacent := directedUnitTransfer_symm lowEdge.adjacent }
    have hlowRev : EdgeOnCycle lowRev cycB := by
      simpa [lowRev, EdgeOnCycle, or_comm] using hlow
    obtain ⟨bs, hB', hBrot⟩ := expose_edge_oriented lowRev hB hlowRev
    let merged := lozengeSpliceWord highEdge.left highEdge.right as
      lowRev.left lowRev.right bs
    have hlowEnds : lowRev.left = slabVertex M.low0 (r - s) ∧
        lowRev.right = slabVertex M.low1 (r - s) := by
      have hends := translatedOldEdge_endpoints tw
        (interface_low_feasible tw hif) lowOld
      simp only [lowRev]
      rw [hends.1, hends.2]
      exact ⟨congrArg (fun x => slabVertex x (r - s)) hpair.1.symm,
        congrArg (fun x => slabVertex x (r - s)) hpair.2.symm⟩
    have hcross0 : (Gamma (appendCapacity c A) r).Adj
        highEdge.left lowRev.left := by
      rw [hlowEnds.1]
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      rw [hhighEnds.1, ← M.high_pair.1, ← interface_sub_succ tw hif]
      exact cross_directedUnitTransfer_of_lessDot M.cover0
    have hcross1 : (Gamma (appendCapacity c A) r).Adj
        lowRev.right highEdge.right := by
      rw [hlowEnds.2]
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      rw [hhighEnds.2, ← M.high_pair.2, ← interface_sub_succ tw hif]
      exact directedUnitTransfer_symm
        (cross_directedUnitTransfer_of_lessDot M.cover1)
    have hspl := marked_lozenge_splice (Gamma (appendCapacity c A) r)
      S (slabVertices c s (r - s)) highEdge.left highEdge.right
      lowRev.left lowRev.right as bs hA' hB' hdisj hcross0 hcross1
    refine ⟨merged, hspl.1, ?_, ?_, ?_⟩
    · intro e he hne
      exact edgeOnCycle_lozengeSplice_left e _ _ _ _ _ _
        ((hArot e).mpr he) (by simpa [sameEdge_iff_sameUndirectedPair] using hne)
    · intro e he hne
      apply edgeOnCycle_lozengeSplice_right e _ _ _ _ _ _
        ((hBrot e).mpr ?_) ?_
      · simpa [lowRev, EdgeOnCycle, or_comm] using he
      · simpa [lowRev, sameEdge, sameUndirectedPair, and_comm, or_comm] using hne
    · have hseamEnds := translatedSeam_endpoints tw hif
      have hhighEnds := translatedOldEdge_endpoints tw
        (interface_high_feasible tw hif) highOld
      have hseamHigh : (translatedSeam tw hif).left = highEdge.left := by
        calc
          (translatedSeam tw hif).left = slabVertex M.high0 (r - (s + 1)) := by
            simpa [lowOld, highOld, M] using hseamEnds.1
          _ = slabVertex highOld.left (r - (s + 1)) :=
            congrArg (fun x => slabVertex x (r - (s + 1))) M.high_pair.1
          _ = highEdge.left := hhighEnds.1.symm
      have hseamLow : (translatedSeam tw hif).right = lowRev.left := by
        calc
          (translatedSeam tw hif).right =
              slabVertex M.low0 (r - (s + 1) + 1) := by
            simpa [lowOld, highOld, M] using hseamEnds.2
          _ = slabVertex M.low0 (r - s) := by rw [interface_sub_succ tw hif]
          _ = lowRev.left := hlowEnds.1.symm
      apply edgeOnCycle_of_sameUndirectedPair_lift (translatedSeam tw hif) merged
        (Or.inl ⟨hseamHigh, hseamLow⟩) hspl.2.1

/-- Recursive proper-slab splice. -/
theorem properSegment_nonempty {d : ℕ} {c : Fin d → ℕ}
    (tw : CycleTower c) {A r lo n : ℕ}
    (hlo : 0 < lo) (hcap : lo + n < capacity c)
    (hr : lo + n ≤ r) (hA : r - lo ≤ A) :
    Nonempty (ProperSegmentResult tw A r lo n) := by
  induction n generalizing lo with
  | zero =>
      have hfeas : OldRankFeasible tw A r lo := ⟨hlo, by simpa using hcap,
        by simpa using hr, hA⟩
      refine ⟨{
        cycle := translatedOldCycle tw hfeas
        hamilton := translatedOldCycle_hamilton tw hfeas
        lower_on := ?_
        upper_on := ?_
        retained := ?_
        seam_on := ?_ }⟩
      · intro h
        simpa only [Subsingleton.elim h hfeas] using
          translatedOldEdge_on_cycle tw hfeas _
            (tw.lower_on_cycle (oldProperRank tw hfeas))
      · intro s hs h
        subst s
        simpa only [Nat.add_zero, Subsingleton.elim h hfeas] using
          translatedOldEdge_on_cycle tw hfeas _
            (tw.upper_on_cycle (oldProperRank tw hfeas))
      · intro s hslo hshi h e he _ _
        have hs : s = lo := by omega
        subst s
        simpa only [Nat.add_zero, Subsingleton.elim h hfeas] using
          translatedOldEdge_on_cycle tw hfeas e he
      · intro s hslo hshi
        omega
  | succ n ih =>
      have hhighCap : lo + 1 + n < capacity c := by omega
      have hhighR : lo + 1 + n ≤ r := by omega
      have hhighA : r - (lo + 1) ≤ A := by omega
      let R := Classical.choice
        (ih (lo := lo + 1) (by omega) hhighCap hhighR hhighA)
      have hif : InterfaceFeasible tw A r lo :=
        ⟨hlo, by omega, by omega, hA⟩
      have hlowFeas := interface_low_feasible tw hif
      let lowCycle := translatedOldCycle tw hlowFeas
      have hlowHam := translatedOldCycle_hamilton tw hlowFeas
      have hhighOn := R.lower_on (interface_high_feasible tw hif)
      have hlowOn := translatedOldEdge_on_cycle tw hlowFeas _
        (tw.upper_on_cycle (oldProperRank tw hlowFeas))
      have hdisj : Disjoint (properSegmentVertices c r (lo + 1) n)
          (slabVertices c lo (r - lo)) :=
        properSegment_disjoint_lower (by omega)
      obtain ⟨merged, hmerged, keepHigh, keepLow, hseam⟩ :=
        splice_at_tower_interface tw hif
          (properSegmentVertices c r (lo + 1) n) R.cycle lowCycle
          R.hamilton hlowHam hhighOn hlowOn hdisj
      refine ⟨{
        cycle := merged
        hamilton := by simpa [properSegmentVertices] using hmerged
        lower_on := ?_
        upper_on := ?_
        retained := ?_
        seam_on := ?_ }⟩
      · intro h
        apply keepLow
        · simpa only [Subsingleton.elim h hlowFeas] using
            translatedOldEdge_on_cycle tw hlowFeas _
              (tw.lower_on_cycle (oldProperRank tw hlowFeas))
        · apply (translatedOldEdge_same_iff tw hlowFeas _ _).not.mpr
          exact tw.ports_distinct (oldProperRank tw hlowFeas)
      · intro s hs h
        have htop : s = lo + 1 + n := by omega
        have hne : ¬sameEdge
            (translatedOldEdge tw h
              (tw.upperPort (oldProperRank tw h)))
            (translatedOldEdge tw (interface_high_feasible tw hif)
              (tw.lowerPort
                (oldProperRank tw (interface_high_feasible tw hif)))) := by
          by_cases hn : n = 0
          · have hsbase : s = lo + 1 := by omega
            subst s
            subst n
            have hbase := interface_high_feasible tw hif
            simpa only [Subsingleton.elim h hbase] using
              (translatedOldEdge_same_iff tw hbase
                (tw.upperPort (oldProperRank tw hbase))
                (tw.lowerPort (oldProperRank tw hbase))).not.mpr
                  (fun heq => tw.ports_distinct (oldProperRank tw hbase)
                    (sameEdge_symm_generic heq))
          · apply translated_edges_ne_of_rank_ne tw h
              (interface_high_feasible tw hif)
            intro heq
            omega
        exact keepHigh _ (R.upper_on s htop h) hne
      · intro s hslo hshi h e he hupper hlower
        by_cases hslow : s = lo
        · subst s
          apply keepLow
          · simpa only [Subsingleton.elim h hlowFeas] using
              translatedOldEdge_on_cycle tw hlowFeas e he
          · apply (translatedOldEdge_same_iff tw hlowFeas _ _).not.mpr
            exact hupper (by omega)
        · have held : EdgeOnCycle (translatedOldEdge tw h e) R.cycle := by
            apply R.retained s (by omega) (by omega) h e he
            · intro hsTop
              exact hupper (by omega)
            · intro hsLow
              exact hlower (by omega)
          apply keepHigh _ held
          by_cases hsbase : s = lo + 1
          · subst s
            have hbase := interface_high_feasible tw hif
            simpa only [Subsingleton.elim h hbase] using
              (translatedOldEdge_same_iff tw hbase e
                (tw.lowerPort (oldProperRank tw hbase))).not.mpr
                  (hlower (by omega))
          · apply translated_edges_ne_of_rank_ne tw h
              (interface_high_feasible tw hif)
            omega
      · intro s hslo hshi h
        by_cases hslow : s = lo
        · subst s
          simpa only [Subsingleton.elim h hif] using hseam
        · have held := R.seam_on s (by omega) (by omega) h
          apply keepHigh _ held
          exact translatedSeam_ne_within_slab tw h
            (interface_high_feasible tw hif) _

#print axioms translatedOldCycle_hamilton
#print axioms properSegment_disjoint_lower
#print axioms splice_at_tower_interface
#print axioms properSegment_nonempty

end Brualdi.RealizationGraph.CycleTheorem
