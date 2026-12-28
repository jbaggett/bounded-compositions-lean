/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BlockPorts

/-!
# T2 block-chain assembly

The definitions here package the parallel/skew interface choice and then
iterate the marked lozenge surgery.  No graph axiom or opaque existence
claim is introduced.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem rowLower_mem {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    rowLower a s F t ∈ rowValues a s F t := by
  rw [mem_rowValues_iff]
  exact ⟨ht.1, ht.2.1, le_rfl, ht.2.2⟩

theorem rowUpper_mem {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    rowUpper a s F t ∈ rowValues a s F t := by
  rw [mem_rowValues_iff]
  exact ⟨ht.1, ht.2.1, ht.2.2, le_rfl⟩

theorem rowLower_succ_mem {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (hlen : 2 ≤ (rowVertices a s F t).length) :
    rowLower a s F t + 1 ∈ rowValues a s F t := by
  have hgap : rowLower a s F t + 1 ≤ rowUpper a s F t := by
    rw [rowVertices_length F ht] at hlen
    omega
  rw [mem_rowValues_iff]
  exact ⟨ht.1, ht.2.1, by omega, hgap⟩

theorem rowUpper_pred_mem {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (hlen : 2 ≤ (rowVertices a s F t).length) :
    rowUpper a s F t - 1 ∈ rowValues a s F t := by
  have hgap : rowLower a s F t + 1 ≤ rowUpper a s F t := by
    rw [rowVertices_length F ht] at hlen
    omega
  rw [mem_rowValues_iff]
  exact ⟨ht.1, ht.2.1, by omega, by omega⟩

/-- The exact data consumed by one application of `marked_lozenge_splice`.
The two horizontal edges are oriented in the same inward direction. -/
structure InterfaceLozenge {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t : ℕ) (mark : Option (LayerEdge a s)) where
  lower : LayerEdge a s
  upper : LayerEdge a s
  lower_horizontal : ∃ y, ∃ hy : y ∈ rowValues a s F t,
    ∃ hy' : y + 1 ∈ rowValues a s F t,
      lower = horizontalLayerEdge F hy hy'
  upper_horizontal : ∃ y, ∃ hy : y ∈ rowValues a s F (t + 1),
    ∃ hy' : y + 1 ∈ rowValues a s F (t + 1),
      upper = horizontalLayerEdge F hy hy'
  lower_row : lower.left F.rowCoord = t ∧ lower.right F.rowCoord = t
  upper_row : upper.left F.rowCoord = t + 1 ∧
    upper.right F.rowCoord = t + 1
  cross₀ : (Gamma a s).Adj lower.left upper.left
  cross₁ : (Gamma a s).Adj upper.right lower.right
  selected : ∀ e, mark = some e →
    sameUndirectedPair e.left e.right lower.left upper.left ∨
      sameUndirectedPair e.left e.right upper.right lower.right

theorem unmarked_interfaceLozenge {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1))
    (hlen0 : 2 ≤ (rowVertices a s F t).length)
    (hlen1 : 2 ≤ (rowVertices a s F (t + 1)).length) :
    Nonempty (InterfaceLozenge (a := a) (s := s) F t
      (none : Option (LayerEdge a s))) := by
  rcases rowLower_succ a s F t with heq | heq
  · let h0 := rowLower_mem F ht
    let h0in := rowLower_succ_mem F ht hlen0
    let h1 : rowLower a s F t ∈ rowValues a s F (t + 1) := by
      simpa [heq] using rowLower_mem F ht1
    let h1in : rowLower a s F t + 1 ∈ rowValues a s F (t + 1) := by
      simpa [heq] using rowLower_succ_mem F ht1 hlen1
    let geo := parallel_lozenge_geometry F h0 h0in h1 h1in
    exact ⟨
      { lower := horizontalLayerEdge F h0 h0in
        upper := horizontalLayerEdge F h1 h1in
        lower_horizontal := ⟨_, h0, h0in, rfl⟩
        upper_horizontal := ⟨_, h1, h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := directedUnitTransfer_symm geo.2.2.2
        selected := by simp }⟩
  · have hpos : 0 < rowLower a s F t := by omega
    let h0 := rowLower_mem F ht
    let h0in := rowLower_succ_mem F ht hlen0
    let h1 : rowLower a s F t - 1 ∈ rowValues a s F (t + 1) := by
      simpa [show rowLower a s F t - 1 = rowLower a s F (t + 1) by omega]
        using rowLower_mem F ht1
    let h1in : rowLower a s F t ∈ rowValues a s F (t + 1) := by
      have hs : rowLower a s F (t + 1) + 1 = rowLower a s F t := by omega
      simpa [hs] using rowLower_succ_mem F ht1 hlen1
    let geo := skew_lozenge_geometry F hpos h0 h0in h1 h1in
    have hsucc : (rowLower a s F t - 1) + 1 = rowLower a s F t := by omega
    exact ⟨
      { lower := horizontalLayerEdge F h0 h0in
        upper := horizontalLayerEdge F h1 (by simpa [hsucc] using h1in)
        lower_horizontal := ⟨_, h0, h0in, rfl⟩
        upper_horizontal := ⟨_, h1, by simpa [hsucc] using h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := by
          change DirectedUnitTransfer
            (rowPoint F (t + 1) ((rowLower a s F t - 1) + 1)
              (s - (t + 1) - ((rowLower a s F t - 1) + 1)))
            (rowPoint F t (rowLower a s F t + 1)
              (s - t - (rowLower a s F t + 1)))
          simpa [hsucc] using directedUnitTransfer_symm geo.2.2.2
        selected := by simp }⟩

theorem sameUndirectedPair_swap_right {V : Type*} {x y u v : V}
    (h : sameUndirectedPair x y u v) : sameUndirectedPair x y v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem marked_interfaceLozenge {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1))
    (hlen0 : 2 ≤ (rowVertices a s F t).length)
    (hlen1 : 2 ≤ (rowVertices a s F (t + 1)).length)
    (e : LayerEdge a s) (he : ExtremeCrossEdgeAt a s F t e) :
    Nonempty (InterfaceLozenge (a := a) (s := s) F t (some e)) := by
  rcases he with
    ⟨y, hy, hy1, heq, hL | hR⟩ |
    ⟨y, hy, hy1, hypos, heq, hL | hR⟩
  · let h0in : y + 1 ∈ rowValues a s F t := by
      simpa [hL.1] using rowLower_succ_mem F ht hlen0
    let h1in : y + 1 ∈ rowValues a s F (t + 1) := by
      simpa [hL.2] using rowLower_succ_mem F ht1 hlen1
    let geo := parallel_lozenge_geometry F hy h0in hy1 h1in
    exact ⟨
      { lower := horizontalLayerEdge F hy h0in
        upper := horizontalLayerEdge F hy1 h1in
        lower_horizontal := ⟨_, hy, h0in, rfl⟩
        upper_horizontal := ⟨_, hy1, h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := directedUnitTransfer_symm geo.2.2.2
        selected := by
          intro e' he'
          have he'e : e' = e := by simpa using he'.symm
          subst e'
          have hpair :=
            (sameEdge_iff_sameUndirectedPair e
              (straightCrossLayerEdge F hy hy1)).mp heq
          exact Or.inl (by
            simpa [horizontalLayerEdge, straightCrossLayerEdge] using hpair) }⟩
  · have hypos' : 0 < y := by
      have hgap : rowLower a s F t + 1 ≤ rowUpper a s F t := by
        rw [rowVertices_length F ht] at hlen0
        omega
      rw [hR.1]
      omega
    have hpred : (y - 1) + 1 = y := by omega
    let h0 : y - 1 ∈ rowValues a s F t := by
      simpa [hR.1] using rowUpper_pred_mem F ht hlen0
    let h0in : (y - 1) + 1 ∈ rowValues a s F t := by
      simpa [hpred] using hy
    let h1 : y - 1 ∈ rowValues a s F (t + 1) := by
      simpa [hR.2] using rowUpper_pred_mem F ht1 hlen1
    let h1in : (y - 1) + 1 ∈ rowValues a s F (t + 1) := by
      simpa [hpred] using hy1
    let geo := parallel_lozenge_geometry F h0 h0in h1 h1in
    exact ⟨
      { lower := horizontalLayerEdge F h0 h0in
        upper := horizontalLayerEdge F h1 h1in
        lower_horizontal := ⟨_, h0, h0in, rfl⟩
        upper_horizontal := ⟨_, h1, h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := directedUnitTransfer_symm geo.2.2.2
        selected := by
          intro e' he'
          have he'e : e' = e := by simpa using he'.symm
          subst e'
          have hpair := sameUndirectedPair_swap_right
            ((sameEdge_iff_sameUndirectedPair e
              (straightCrossLayerEdge F hy hy1)).mp heq)
          exact Or.inr (by
            simpa [horizontalLayerEdge, straightCrossLayerEdge, hpred]
              using hpair) }⟩
  · let h0in : y + 1 ∈ rowValues a s F t := by
      simpa [hL.1] using rowLower_succ_mem F ht hlen0
    let h1in : y ∈ rowValues a s F (t + 1) := by
      have hs : rowLower a s F (t + 1) + 1 = y := by omega
      simpa [hs] using rowLower_succ_mem F ht1 hlen1
    have hpred : (y - 1) + 1 = y := by omega
    let geo := skew_lozenge_geometry F hypos hy h0in hy1 h1in
    exact ⟨
      { lower := horizontalLayerEdge F hy h0in
        upper := horizontalLayerEdge F hy1 (by simpa [hpred] using h1in)
        lower_horizontal := ⟨_, hy, h0in, rfl⟩
        upper_horizontal := ⟨_, hy1, by simpa [hpred] using h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := by
          change DirectedUnitTransfer
            (rowPoint F (t + 1) ((y - 1) + 1)
              (s - (t + 1) - ((y - 1) + 1)))
            (rowPoint F t (y + 1) (s - t - (y + 1)))
          simpa [hpred] using directedUnitTransfer_symm geo.2.2.2
        selected := by
          intro e' he'
          have he'e : e' = e := by simpa using he'.symm
          subst e'
          have hpair :=
            (sameEdge_iff_sameUndirectedPair e
              (skewCrossLayerEdge F hy hy1 hypos)).mp heq
          exact Or.inl (by
            simpa [horizontalLayerEdge, skewCrossLayerEdge] using hpair) }⟩
  · have hzpos : 0 < y - 1 := by
      have hgap : rowLower a s F (t + 1) + 1 ≤
          rowUpper a s F (t + 1) := by
        rw [rowVertices_length F ht1] at hlen1
        omega
      rw [← hR.2] at hgap
      omega
    have hpred : (y - 1) + 1 = y := by omega
    have hpred2 : (y - 1) - 1 + 1 = y - 1 := by omega
    let h0 : y - 1 ∈ rowValues a s F t := by
      simpa [hR.1] using rowUpper_pred_mem F ht hlen0
    let h0in : (y - 1) + 1 ∈ rowValues a s F t := by
      simpa [hpred] using hy
    let h1 : (y - 1) - 1 ∈ rowValues a s F (t + 1) := by
      simpa [hR.2] using rowUpper_pred_mem F ht1 hlen1
    let h1in : y - 1 ∈ rowValues a s F (t + 1) := hy1
    let geo := skew_lozenge_geometry F hzpos h0 h0in h1 h1in
    exact ⟨
      { lower := horizontalLayerEdge F h0 h0in
        upper := horizontalLayerEdge F h1 (by simpa [hpred2] using h1in)
        lower_horizontal := ⟨_, h0, h0in, rfl⟩
        upper_horizontal := ⟨_, h1, by simpa [hpred2] using h1in, rfl⟩
        lower_row := by simp [horizontalLayerEdge]
        upper_row := by simp [horizontalLayerEdge]
        cross₀ := geo.2.2.1
        cross₁ := by
          change DirectedUnitTransfer
            (rowPoint F (t + 1) (((y - 1) - 1) + 1)
              (s - (t + 1) - (((y - 1) - 1) + 1)))
            (rowPoint F t ((y - 1) + 1) (s - t - ((y - 1) + 1)))
          simpa [hpred, hpred2] using directedUnitTransfer_symm geo.2.2.2
        selected := by
          intro e' he'
          have he'e : e' = e := by simpa using he'.symm
          subst e'
          have hpair := sameUndirectedPair_swap_right
            ((sameEdge_iff_sameUndirectedPair e
              (skewCrossLayerEdge F hy hy1 hypos)).mp heq)
          exact Or.inr (by
            simpa [horizontalLayerEdge, skewCrossLayerEdge, hpred, hpred2]
              using hpair) }⟩

theorem edgeOnCycle_of_sameUndirectedPair {d : ℕ} {c : Fin d → ℕ}
    {r : ℕ} (e : LayerEdge c r) (cyc : List (Fin d → ℕ))
    {u v : Fin d → ℕ} (hpair : sameUndirectedPair e.left e.right u v)
    (hp : (u, v) ∈ cyclePairs cyc) : EdgeOnCycle e cyc := by
  rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl (by simpa [hl, hr] using hp)
  · exact Or.inr (by simpa [hl, hr] using hp)

/-- One induction step of the block chain.  Besides the merged Hamilton
cycle, it exports transport maps for every unconsumed old edge and retention
of the optional interface mark. -/
theorem splice_at_interfaceLozenge {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} {mark : Option (LayerEdge a s)}
    (L : InterfaceLozenge F t mark)
    (S T : Finset (Fin 3 → ℕ))
    (cycA cycB : List (Fin 3 → ℕ))
    (hA : IsHamiltonCycle (inducedListedGraph (Gamma a s) S) cycA)
    (hB : IsHamiltonCycle (inducedListedGraph (Gamma a s) T) cycB)
    (hLower : EdgeOnCycle L.lower cycA)
    (hUpper : EdgeOnCycle L.upper cycB) (hST : Disjoint S T) :
    ∃ merged,
      IsHamiltonCycle (inducedListedGraph (Gamma a s) (S ∪ T)) merged ∧
      (∀ e : LayerEdge a s, EdgeOnCycle e cycA →
        ¬ sameUndirectedPair e.left e.right L.lower.left L.lower.right →
        EdgeOnCycle e merged) ∧
      (∀ e : LayerEdge a s, EdgeOnCycle e cycB →
        ¬ sameUndirectedPair e.left e.right L.upper.left L.upper.right →
        EdgeOnCycle e merged) ∧
      ∀ e : LayerEdge a s, mark = some e → EdgeOnCycle e merged := by
  obtain ⟨as, hA', hArot⟩ := expose_edge_oriented L.lower hA hLower
  obtain ⟨bs, hB', hBrot⟩ := expose_edge_oriented L.upper hB hUpper
  let merged := lozengeSpliceWord L.lower.left L.lower.right as
    L.upper.left L.upper.right bs
  have hs := marked_lozenge_splice (Gamma a s) S T
    L.lower.left L.lower.right L.upper.left L.upper.right as bs
    hA' hB' hST L.cross₀ L.cross₁
  refine ⟨merged, hs.1, ?_, ?_, ?_⟩
  · intro e he hne
    exact edgeOnCycle_lozengeSplice_left e _ _ _ _ _ _
      ((hArot e).mpr he) hne
  · intro e he hne
    exact edgeOnCycle_lozengeSplice_right e _ _ _ _ _ _
      ((hBrot e).mpr he) hne
  · intro e he
    rcases L.selected e he with hfirst | hsecond
    · exact edgeOnCycle_of_sameUndirectedPair e merged hfirst hs.2.1
    · exact edgeOnCycle_of_sameUndirectedPair e merged hsecond hs.2.2

theorem crossesRowGap_ne_sameRowPair {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {g : ℕ} {e h : LayerEdge a s}
    (he : CrossesRowGap F g e)
    (hrow : h.left F.rowCoord = h.right F.rowCoord) :
    ¬ sameUndirectedPair e.left e.right h.left h.right := by
  intro hp
  rcases he with he | he <;> rcases hp with hp | hp
  · have h0 := congrArg (fun x => x F.rowCoord) hp.1
    have h1 := congrArg (fun x => x F.rowCoord) hp.2
    omega
  · have h0 := congrArg (fun x => x F.rowCoord) hp.1
    have h1 := congrArg (fun x => x F.rowCoord) hp.2
    omega
  · have h0 := congrArg (fun x => x F.rowCoord) hp.1
    have h1 := congrArg (fun x => x F.rowCoord) hp.2
    omega
  · have h0 := congrArg (fun x => x F.rowCoord) hp.1
    have h1 := congrArg (fun x => x F.rowCoord) hp.2
    omega

theorem sameRowPairs_ne {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {e f : LayerEdge a s} {u v : ℕ}
    (he : e.left F.rowCoord = u ∧ e.right F.rowCoord = u)
    (hf : f.left F.rowCoord = v ∧ f.right F.rowCoord = v)
    (huv : u ≠ v) : ¬ sameUndirectedPair e.left e.right f.left f.right := by
  intro hp
  rcases hp with hp | hp
  · have h := congrArg (fun x => x F.rowCoord) hp.1
    exact huv (by omega)
  · have h := congrArg (fun x => x F.rowCoord) hp.1
    exact huv (by omega)

theorem crossesRowGap_congr {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {g : ℕ} {e f : LayerEdge a s}
    (hef : sameEdge e f) : CrossesRowGap F g e ↔ CrossesRowGap F g f := by
  rcases hef with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp only [CrossesRowGap]
    simp [hl, hr]
  · simp only [CrossesRowGap]
    simp [hl, hr, and_comm, or_comm]

theorem extremeCrossEdge_crossesRowGap {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {g : ℕ} {e : LayerEdge a s}
    (he : ExtremeCrossEdgeAt a s F g e) : CrossesRowGap F g e := by
  rcases he with ⟨y, hy, hy1, heq, _⟩ |
    ⟨y, hy, hy1, hypos, heq, _⟩
  · apply (crossesRowGap_congr F heq).mpr
    simp [CrossesRowGap, straightCrossLayerEdge]
  · apply (crossesRowGap_congr F heq).mpr
    simp [CrossesRowGap, skewCrossLayerEdge]

theorem mem_stripVertices_iff {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t n : ℕ} {x : Fin 3 → ℕ} :
    x ∈ stripVertices a s F t n ↔
      ∃ u, u ∈ List.range' t n ∧ x ∈ rowVertices a s F u := by
  simp [stripVertices, List.mem_flatMap]

theorem stripVertices_disjoint_adjacent {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t n m : ℕ) :
    Disjoint (stripVertices a s F t n) (stripVertices a s F (t + n) m) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_stripVertices_iff F] at hx hy
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hxv⟩ := hy
  have huc := (mem_rowVertices_iff F).mp hxu |>.2
  have hvc := (mem_rowVertices_iff F).mp hxv |>.2
  have hub := List.mem_range'.mp hu
  have hvb := List.mem_range'.mp hv
  omega

theorem stripVertices_union_adjacent {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t n m : ℕ) :
    stripVertices a s F t n ∪ stripVertices a s F (t + n) m =
      stripVertices a s F t (n + m) := by
  simp only [stripVertices, ← List.toFinset_append, ← List.flatMap_append]
  rw [List.range'_append_1]

def PairInternalGap (t k g : ℕ) : Prop :=
  ∃ i, i < k ∧ g = t + 2 * i

def BoundaryHorizontalPorts {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t n : ℕ) (cyc : List (Fin 3 → ℕ)) : Prop :=
  (∀ y (hy : y ∈ rowValues a s F t)
      (hy' : y + 1 ∈ rowValues a s F t),
      EdgeOnCycle (horizontalLayerEdge F hy hy') cyc) ∧
  ∀ y (hy : y ∈ rowValues a s F (t + n - 1))
      (hy' : y + 1 ∈ rowValues a s F (t + n - 1)),
      EdgeOnCycle (horizontalLayerEdge F hy hy') cyc

/-- Induction over a chain of consecutive two-row blocks.  Every even
internal gap retains both extremes; an optional selected edge is retained at
each odd interface. -/
theorem pairBlockChain {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (hhor : 0 < a F.horizontalCoord) (hrem : 0 < a F.remainingCoord)
    (t k : ℕ) (hk : 0 < k)
    (hrows : ∀ u, t ≤ u → u < t + 2 * k → NonemptyRow a s F u)
    (mark : ℕ → Option (LayerEdge a s))
    (hmark : ∀ g e, mark g = some e → ExtremeCrossEdgeAt a s F g e) :
    ∃ cyc,
      IsHamiltonCycle (inducedListedGraph (Gamma a s)
        (stripVertices a s F t (2 * k))) cyc ∧
      BoundaryHorizontalPorts (a := a) (s := s) F t (2 * k) cyc ∧
      ∀ g e, t ≤ g → g + 1 < t + 2 * k →
        ExtremeCrossEdgeAt a s F g e →
        (PairInternalGap t k g ∨ mark g = some e) → EdgeOnCycle e cyc := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        have ht := hrows t (by omega) (by omega)
        have ht1 := hrows (t + 1) (by omega) (by omega)
        refine ⟨twoRowBoundary a s F t, ?_, ?_, ?_⟩
        · simpa [stripVertices, List.range'] using
            two_row_cycle F hhor hrem ht ht1
        · constructor
          · intro y hy hy'
            exact horizontalLayerEdge_on_twoRowBoundary_first F hy hy'
          · intro y hy hy'
            simpa using horizontalLayerEdge_on_twoRowBoundary_last F hy hy'
        · intro g e htg hgend he _
          have hgt : g = t := by omega
          subst g
          exact extremeCrossEdge_on_twoRowBoundary F ht ht1 he
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let u := t + 2 * k
        have hu_pred : u - 1 + 1 = u := by
          dsimp [u]
          omega
        have hu_predpred : u - 2 + 1 = u - 1 := by
          dsimp [u]
          omega
        have hu_predpred_two : u - 2 + 2 = u := by
          dsimp [u]
          omega
        have hrowsOld : ∀ r, t ≤ r → r < t + 2 * k →
            NonemptyRow a s F r := by
          intro r hr0 hr1
          exact hrows r hr0 (by omega)
        obtain ⟨cycA, hA, hportsA, hkeepA⟩ :=
          ih t hkpos hrowsOld
        have hu : NonemptyRow a s F u := hrows u (by simp [u]) (by
          dsimp [u]
          omega)
        have hu1 : NonemptyRow a s F (u + 1) := hrows (u + 1) (by
          dsimp [u]
          omega) (by
          dsimp [u]
          omega)
        have hB0 := two_row_cycle F hhor hrem hu hu1
        have hB : IsHamiltonCycle (inducedListedGraph (Gamma a s)
            (stripVertices a s F u 2)) (twoRowBoundary a s F u) := by
          simpa [stripVertices, List.range'] using hB0
        have hlenLower : 2 ≤ (rowVertices a s F (u - 1)).length := by
          have hm2 := hrows (u - 2) (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hm1 := hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hm0 := hrows u (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hm1' : NonemptyRow a s F ((u - 2) + 1) := by
            simpa only [hu_predpred] using hm1
          have hm0' : NonemptyRow a s F ((u - 2) + 2) := by
            simpa only [hu_predpred_two] using hm0
          simpa only [hu_predpred] using
            middle_row_nonsingleton F hhor hrem hm2 hm1' hm0'
        have hlenUpper : 2 ≤ (rowVertices a s F u).length := by
          have hm1 := hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hm0 := hrows u (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hp1 := hrows (u + 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
          have hm0' : NonemptyRow a s F ((u - 1) + 1) := by
            simpa only [hu_pred] using hm0
          have hp1' : NonemptyRow a s F ((u - 1) + 2) := by
            have hu_pred_two : u - 1 + 2 = u + 1 := by omega
            simpa only [hu_pred_two] using hp1
          simpa only [hu_pred] using
            middle_row_nonsingleton F hhor hrem hm1 hm0' hp1'
        have hinterface : Nonempty
            (InterfaceLozenge F (u - 1) (mark (u - 1))) := by
          cases hm : mark (u - 1) with
          | none =>
              have hu' : NonemptyRow a s F ((u - 1) + 1) := by
                simpa only [hu_pred] using hu
              simpa [hm] using unmarked_interfaceLozenge F
                (hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega))
                hu' hlenLower (by simpa only [hu_pred] using hlenUpper)
          | some em =>
              have hu' : NonemptyRow a s F ((u - 1) + 1) := by
                simpa only [hu_pred] using hu
              simpa [hm] using marked_interfaceLozenge F
                (hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega))
                hu' hlenLower (by simpa only [hu_pred] using hlenUpper)
                em (hmark _ _ hm)
        rcases hinterface with ⟨L⟩
        have hLower : EdgeOnCycle L.lower cycA := by
          rcases L.lower_horizontal with ⟨y, hy, hy', hEq⟩
          rw [hEq]
          simpa [u] using hportsA.2 y hy hy'
        have hUpper : EdgeOnCycle L.upper (twoRowBoundary a s F u) := by
          rcases L.upper_horizontal with ⟨y, hy, hy', hEq⟩
          rw [hEq]
          simpa only [hu_pred] using
            horizontalLayerEdge_on_twoRowBoundary_first F hy hy'
        have hdisj : Disjoint (stripVertices a s F t (2 * k))
            (stripVertices a s F u 2) := by
          simpa [u] using stripVertices_disjoint_adjacent F t (2 * k) 2
        obtain ⟨merged, hM, htransA, htransB, hselected⟩ :=
          splice_at_interfaceLozenge F L _ _ cycA
            (twoRowBoundary a s F u) hA hB hLower hUpper hdisj
        refine ⟨merged, ?_, ?_, ?_⟩
        · rw [stripVertices_union_adjacent F t (2 * k) 2] at hM
          simpa [u, Nat.mul_succ] using hM
        · constructor
          · intro y hy hy'
            apply htransA (horizontalLayerEdge F hy hy') (hportsA.1 y hy hy')
            apply sameRowPairs_ne F (u := t) (v := u - 1)
            · simp [horizontalLayerEdge]
            · exact L.lower_row
            · dsimp [u]
              omega
          · intro y hy hy'
            have hlast : t + 2 * (k + 1) - 1 = u + 1 := by
              dsimp [u]
              omega
            rw [hlast] at hy hy'
            have hportB :=
              horizontalLayerEdge_on_twoRowBoundary_last F hy hy'
            apply htransB (horizontalLayerEdge F hy hy') hportB
            apply sameRowPairs_ne F
              (u := t + 2 * (k + 1) - 1) (v := u)
            · constructor <;>
                simpa [horizontalLayerEdge] using hlast.symm
            · constructor
              · simpa only [hu_pred] using L.upper_row.1
              · simpa only [hu_pred] using L.upper_row.2
            · dsimp [u]
              omega
        · intro g e htg hgend he hplan
          by_cases hg0 : g < u - 1
          · apply htransA e
            · apply hkeepA g e htg (by dsimp [u] at hg0 ⊢; omega) he
              rcases hplan with hinternal | hchosen
              · left
                rcases hinternal with ⟨i, hi, hgi⟩
                exact ⟨i, by dsimp [u] at hg0; omega, hgi⟩
              · exact Or.inr hchosen
            · exact crossesRowGap_ne_sameRowPair F
                (extremeCrossEdge_crossesRowGap F he)
                (L.lower_row.1.trans L.lower_row.2.symm)
          · by_cases hgi : g = u - 1
            · subst g
              apply hselected e
              rcases hplan with ⟨i, hi, hEq⟩ | hchosen
              · dsimp [u] at hi hEq
                omega
              · exact hchosen
            · have hgu : g = u := by
                dsimp [u] at hg0 hgi ⊢
                omega
              subst g
              apply htransB e
              · exact extremeCrossEdge_on_twoRowBoundary F hu hu1 he
              · exact crossesRowGap_ne_sameRowPair F
                  (extremeCrossEdge_crossesRowGap F he)
                  (L.upper_row.1.trans L.upper_row.2.symm)

def FirstTerminalInternalGap (t k g : ℕ) : Prop :=
  g = t ∨ g = t + 1 ∨ PairInternalGap (t + 3) k g

/-- An odd strip is a first-terminal three-row block followed by a chain of
two-row blocks.  The terminal block supplies both of its internal marked
gaps, while `mark` supplies the unique edge requested at each splice. -/
theorem firstTerminalPairBlockChain {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (hhor : 0 < a F.horizontalCoord) (hrem : 0 < a F.remainingCoord)
    (t k : ℕ)
    (hrows : ∀ u, t ≤ u → u < t + (3 + 2 * k) → NonemptyRow a s F u)
    (mark : ℕ → Option (LayerEdge a s))
    (hmark : ∀ g e, mark g = some e → ExtremeCrossEdgeAt a s F g e) :
    ∃ cyc,
      IsHamiltonCycle (inducedListedGraph (Gamma a s)
        (stripVertices a s F t (3 + 2 * k))) cyc ∧
      ∀ g e, t ≤ g → g + 1 < t + (3 + 2 * k) →
        ExtremeCrossEdgeAt a s F g e →
        (FirstTerminalInternalGap t k g ∨ mark g = some e) →
        EdgeOnCycle e cyc := by
  have ht := hrows t (by omega) (by omega)
  have ht1 := hrows (t + 1) (by omega) (by omega)
  have ht2 := hrows (t + 2) (by omega) (by omega)
  have hterminal : IsHamiltonCycle (inducedListedGraph (Gamma a s)
      (stripVertices a s F t 3)) (firstTerminalThreeRowWord a s F t) := by
    simpa [stripVertices, List.range'] using
      terminal_three_row_cycle_first F hhor hrem ht ht1 ht2
  by_cases hk0 : k = 0
  · subst k
    refine ⟨firstTerminalThreeRowWord a s F t, ?_, ?_⟩
    · simpa using hterminal
    · intro g e htg hgend he _
      by_cases hg : g = t
      · subst g
        exact extremeCrossEdge_on_firstTerminal_firstGap F ht he
      · have hg1 : g = t + 1 := by omega
        subst g
        exact extremeCrossEdge_on_firstTerminal_lastGap F ht2 he
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hrowsPair : ∀ u, t + 3 ≤ u → u < t + 3 + 2 * k →
        NonemptyRow a s F u := by
      intro u hu0 hu1
      exact hrows u (by omega) (by omega)
    obtain ⟨cycB, hB, hportsB, hkeepB⟩ :=
      pairBlockChain F hhor hrem (t + 3) k hk hrowsPair mark hmark
    have ht3 := hrows (t + 3) (by omega) (by omega)
    have ht4 := hrows (t + 4) (by omega) (by
      have : 2 ≤ 2 * k := by omega
      omega)
    have hlenLower : 2 ≤ (rowVertices a s F (t + 2)).length := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        middle_row_nonsingleton F hhor hrem ht1 ht2 ht3
    have hlenUpper : 2 ≤ (rowVertices a s F (t + 3)).length := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        middle_row_nonsingleton F hhor hrem ht2 ht3 ht4
    have hinterface : Nonempty
        (InterfaceLozenge F (t + 2) (mark (t + 2))) := by
      cases hm : mark (t + 2) with
      | none =>
          simpa [hm] using unmarked_interfaceLozenge F ht2 ht3
            hlenLower hlenUpper
      | some em =>
          simpa [hm] using marked_interfaceLozenge F ht2 ht3
            hlenLower hlenUpper em (hmark _ _ hm)
    rcases hinterface with ⟨L⟩
    have hLower : EdgeOnCycle L.lower
        (firstTerminalThreeRowWord a s F t) := by
      rcases L.lower_horizontal with ⟨y, hy, hy', hEq⟩
      rw [hEq]
      simpa only using horizontalLayerEdge_on_firstTerminal_last F hy hy'
    have hUpper : EdgeOnCycle L.upper cycB := by
      rcases L.upper_horizontal with ⟨y, hy, hy', hEq⟩
      rw [hEq]
      simpa only [Nat.add_assoc] using hportsB.1 y hy hy'
    have hdisj : Disjoint (stripVertices a s F t 3)
        (stripVertices a s F (t + 3) (2 * k)) := by
      simpa only using stripVertices_disjoint_adjacent F t 3 (2 * k)
    obtain ⟨merged, hM, htransA, htransB, hselected⟩ :=
      splice_at_interfaceLozenge F L _ _
        (firstTerminalThreeRowWord a s F t) cycB
        hterminal hB hLower hUpper hdisj
    refine ⟨merged, ?_, ?_⟩
    · rw [stripVertices_union_adjacent F t 3 (2 * k)] at hM
      exact hM
    · intro g e htg hgend he hplan
      by_cases hgb : g < t + 2
      · apply htransA e
        · by_cases hg : g = t
          · subst g
            exact extremeCrossEdge_on_firstTerminal_firstGap F ht he
          · have hg1 : g = t + 1 := by omega
            subst g
            exact extremeCrossEdge_on_firstTerminal_lastGap F ht2 he
        · exact crossesRowGap_ne_sameRowPair F
            (extremeCrossEdge_crossesRowGap F he)
            (L.lower_row.1.trans L.lower_row.2.symm)
      · by_cases hgi : g = t + 2
        · subst g
          apply hselected e
          rcases hplan with hinternal | hchosen
          · rcases hinternal with hEq | hEq | ⟨i, hi, hEq⟩
            · omega
            · omega
            · omega
          · exact hchosen
        · apply htransB e
          · apply hkeepB g e (by omega) (by omega) he
            rcases hplan with hinternal | hchosen
            · rcases hinternal with hEq | hEq | hpair
              · omega
              · omega
              · exact Or.inl hpair
            · exact Or.inr hchosen
          · exact crossesRowGap_ne_sameRowPair F
              (extremeCrossEdge_crossesRowGap F he)
              (L.upper_row.1.trans L.upper_row.2.symm)

#print axioms InterfaceLozenge
#print axioms unmarked_interfaceLozenge
#print axioms marked_interfaceLozenge
#print axioms splice_at_interfaceLozenge
#print axioms crossesRowGap_ne_sameRowPair
#print axioms pairBlockChain
#print axioms firstTerminalPairBlockChain

end Brualdi.RealizationGraph.CycleTheorem
