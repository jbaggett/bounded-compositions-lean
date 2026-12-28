/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2Assembly

/-!
# The different-row-gap case of T2

Two marked gaps can select at most one lozenge side apiece.  The even strip
is assembled from two-row blocks; the odd strip starts with the proved
three-row terminal block and then uses two-row blocks.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem horizontalCoord_mem_rowValues_of_layer_mem
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {x : Fin 3 → ℕ} {t : ℕ}
    (hx : x ∈ layerVertices a s) (hrow : x F.rowCoord = t) :
    x F.horizontalCoord ∈ rowValues a s F t := by
  have hxrow : x ∈ rowVertices a s F t :=
    (mem_rowVertices_iff F).mpr ⟨hx, hrow⟩
  rw [rowVertices, List.mem_map] at hxrow
  obtain ⟨y, hy, hxy⟩ := hxrow
  have hyx : y = x F.horizontalCoord := by
    simpa using congrFun hxy F.horizontalCoord
  simpa [hyx] using hy

theorem rowPoint_eq_of_layer_mem_row {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {x : Fin 3 → ℕ} {t : ℕ}
    (hx : x ∈ layerVertices a s) (hrow : x F.rowCoord = t) :
    x = rowPoint F t (x F.horizontalCoord)
      (s - t - x F.horizontalCoord) := by
  have hsum := (mem_layerVertices_iff.mp hx).2
  have hsum' : x F.rowCoord + x F.horizontalCoord +
      x F.remainingCoord = s := by
    calc
      x F.rowCoord + x F.horizontalCoord + x F.remainingCoord =
          ∑ q, rowPoint F (x F.rowCoord) (x F.horizontalCoord)
            (x F.remainingCoord) q :=
        (sum_rowPoint F _ _ _).symm
      _ = ∑ q, x q := by rw [rowPoint_coordinates F x]
      _ = s := hsum
  have hrem : x F.remainingCoord = s - t - x F.horizontalCoord := by
    omega
  calc
    x = rowPoint F (x F.rowCoord) (x F.horizontalCoord)
        (x F.remainingCoord) := (rowPoint_coordinates F x).symm
    _ = rowPoint F t (x F.horizontalCoord)
        (s - t - x F.horizontalCoord) := by rw [hrow, hrem]

private theorem crossEdgeAt_of_oriented_transfer
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    {e : LayerEdge a s}
    (hleft : e.left F.rowCoord = t)
    (hright : e.right F.rowCoord = t + 1)
    (hadj : DirectedUnitTransfer e.left e.right) :
    CrossEdgeAt a s F t e := by
  rcases hadj with ⟨i, j, hij, hi, hj, hrest⟩
  have hjrow : j ≠ F.rowCoord := by
    intro h
    subst j
    omega
  have hirow : i = F.rowCoord := by
    by_contra hne
    have hs := hrest F.rowCoord (fun h => hne h.symm)
      (fun h => hjrow h.symm)
    omega
  subst i
  have hy := horizontalCoord_mem_rowValues_of_layer_mem F
    e.left_mem hleft
  have hleftPoint := rowPoint_eq_of_layer_mem_row F e.left_mem hleft
  rcases F.eq_coord j with hjrow' | hjhor | hjrem
  · exact (hjrow hjrow').elim
  · subst j
    have hypos : 0 < e.left F.horizontalCoord := by omega
    have hpred : e.left F.horizontalCoord - 1 =
        e.right F.horizontalCoord := by omega
    have hy' : e.left F.horizontalCoord - 1 ∈
        rowValues a s F (t + 1) := by
      simpa only [hpred] using
        horizontalCoord_mem_rowValues_of_layer_mem F e.right_mem hright
    have hrightPoint := rowPoint_eq_of_layer_mem_row F e.right_mem hright
    refine Or.inr ⟨e.left F.horizontalCoord, hy, hy', hypos, Or.inl ⟨?_, ?_⟩⟩
    · simpa only [skewCrossLayerEdge] using hleftPoint
    · rw [skewCrossLayerEdge]
      calc
        e.right = rowPoint F (t + 1) (e.right F.horizontalCoord)
            (s - (t + 1) - e.right F.horizontalCoord) := hrightPoint
        _ = rowPoint F (t + 1) (e.left F.horizontalCoord - 1)
            (s - (t + 1) - (e.left F.horizontalCoord - 1)) := by
              rw [hpred]
  · subst j
    have hhorizontal : e.right F.horizontalCoord =
        e.left F.horizontalCoord := by
      apply hrest F.horizontalCoord
      · exact F.row_ne_horizontal.symm
      · exact F.horizontal_ne_remaining
    have hy' : e.left F.horizontalCoord ∈
        rowValues a s F (t + 1) := by
      simpa only [hhorizontal] using
        horizontalCoord_mem_rowValues_of_layer_mem F e.right_mem hright
    have hrightPoint := rowPoint_eq_of_layer_mem_row F e.right_mem hright
    refine Or.inl ⟨e.left F.horizontalCoord, hy, hy', Or.inl ⟨?_, ?_⟩⟩
    · simpa only [straightCrossLayerEdge] using hleftPoint
    · rw [straightCrossLayerEdge]
      calc
        e.right = rowPoint F (t + 1) (e.right F.horizontalCoord)
            (s - (t + 1) - e.right F.horizontalCoord) := hrightPoint
        _ = rowPoint F (t + 1) (e.left F.horizontalCoord)
            (s - (t + 1) - e.left F.horizontalCoord) := by
              rw [hhorizontal]

theorem crossEdgeAt_of_crossesRowGap {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} {e : LayerEdge a s}
    (he : CrossesRowGap F t e) : CrossEdgeAt a s F t e := by
  rcases he with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact crossEdgeAt_of_oriented_transfer F hl hr e.adjacent
  · let rev : LayerEdge a s :=
      { left := e.right
        right := e.left
        left_mem := e.right_mem
        right_mem := e.left_mem
        adjacent := directedUnitTransfer_symm e.adjacent }
    have herev : sameEdge e rev := Or.inr ⟨rfl, rfl⟩
    rcases crossEdgeAt_of_oriented_transfer F (e := rev) hr hl rev.adjacent with
      hstraight | hskew
    · rcases hstraight with ⟨y, hy, hy', heq⟩
      exact Or.inl ⟨y, hy, hy', sameEdge_trans herev heq⟩
    · rcases hskew with ⟨y, hy, hy', hypos, heq⟩
      exact Or.inr ⟨y, hy, hy', hypos, sameEdge_trans herev heq⟩

theorem nonemptyRow_of_layer_mem_row {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {x : Fin 3 → ℕ} {t : ℕ}
    (hx : x ∈ layerVertices a s) (hrow : x F.rowCoord = t) :
    NonemptyRow a s F t := by
  have hy := horizontalCoord_mem_rowValues_of_layer_mem F hx hrow
  rw [mem_rowValues_iff] at hy
  exact ⟨hy.1, hy.2.1, le_trans hy.2.2.1 hy.2.2.2⟩

theorem crossesRowGap_nonemptyRows {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} {e : LayerEdge a s}
    (he : CrossesRowGap F t e) :
    NonemptyRow a s F t ∧ NonemptyRow a s F (t + 1) := by
  rcases he with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact ⟨nonemptyRow_of_layer_mem_row F e.left_mem hl,
      nonemptyRow_of_layer_mem_row F e.right_mem hr⟩
  · exact ⟨nonemptyRow_of_layer_mem_row F e.right_mem hr,
      nonemptyRow_of_layer_mem_row F e.left_mem hl⟩

theorem stripVertices_full {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (hfl : rowFirst a s F ≤ rowLast a s F) :
    stripVertices a s F (rowFirst a s F)
      (rowLast a s F + 1 - rowFirst a s F) = layerVertices a s := by
  ext x
  constructor
  · intro hx
    rw [mem_stripVertices_iff F] at hx
    obtain ⟨u, _, hxu⟩ := hx
    exact (mem_rowVertices_iff F).mp hxu |>.1
  · intro hx
    let u := x F.rowCoord
    have hurow : x ∈ rowVertices a s F u :=
      (mem_rowVertices_iff F).mpr ⟨hx, rfl⟩
    have hne := nonemptyRow_of_layer_mem_row F hx (t := u) rfl
    have hub := (nonemptyRow_iff F).mp hne
    rw [mem_stripVertices_iff F]
    refine ⟨u, ?_, hurow⟩
    rw [List.mem_range']
    refine ⟨u - rowFirst a s F, ?_, ?_⟩ <;> omega

def distinctGapMarks {a : Fin 3 → ℕ} {s : ℕ}
    (p q : ℕ) (e f : LayerEdge a s) (g : ℕ) : Option (LayerEdge a s) :=
  if g = p then some e else if g = q then some f else none

theorem t2DifferentGaps : T2DifferentGapsResidue := by
  intro a ha s hs hsc e f heper hfper _ F p q hep hfq hpq
  have hecross := crossEdgeAt_of_crossesRowGap F hep
  have hfcross := crossEdgeAt_of_crossesRowGap F hfq
  have heext : ExtremeCrossEdgeAt a s F p e :=
    (crossEdge_perimeter_iff_extreme F hecross).mp heper
  have hfext : ExtremeCrossEdgeAt a s F q f :=
    (crossEdge_perimeter_iff_extreme F hfcross).mp hfper
  have hprows := crossesRowGap_nonemptyRows F hep
  have hqrows := crossesRowGap_nonemptyRows F hfq
  let first := rowFirst a s F
  let last := rowLast a s F
  let m := last + 1 - first
  have hfl : first ≤ last := by
    have := (nonemptyRow_iff F).mp hprows.1
    dsimp [first, last]
    omega
  have hm2 : 2 ≤ m := by
    have hp0 := (nonemptyRow_iff F).mp hprows.1
    have hp1 := (nonemptyRow_iff F).mp hprows.2
    dsimp [first, last, m] at *
    omega
  have hrows : ∀ u, first ≤ u → u < first + m →
      NonemptyRow a s F u := by
    intro u hu0 hu1
    rw [nonemptyRow_iff F]
    dsimp [first, last, m] at *
    omega
  have hp0 : first ≤ p := by
    exact (nonemptyRow_iff F).mp hprows.1 |>.1
  have hp1 : p + 1 < first + m := by
    have := (nonemptyRow_iff F).mp hprows.2
    dsimp [first, last, m] at *
    omega
  have hq0 : first ≤ q := by
    exact (nonemptyRow_iff F).mp hqrows.1 |>.1
  have hq1 : q + 1 < first + m := by
    have := (nonemptyRow_iff F).mp hqrows.2
    dsimp [first, last, m] at *
    omega
  let mark := distinctGapMarks p q e f
  have hmark : ∀ g z, mark g = some z →
      ExtremeCrossEdgeAt a s F g z := by
    intro g z hm
    by_cases hgp : g = p
    · subst g
      have hz : z = e := by
        simpa [mark, distinctGapMarks] using hm.symm
      subst z
      exact heext
    · by_cases hgq : g = q
      · subst g
        have hz : z = f := by
          simpa [mark, distinctGapMarks, hgp] using hm.symm
        subst z
        exact hfext
      · simp [mark, distinctGapMarks, hgp, hgq] at hm
  have hmarkp : mark p = some e := by
    simp [mark, distinctGapMarks]
  have hmarkq : mark q = some f := by
    have hqp : q ≠ p := Ne.symm hpq
    simp [mark, distinctGapMarks, hqp]
  rcases Nat.even_or_odd' m with ⟨k, hmk | hmk⟩
  · have hk : 0 < k := by omega
    have hrowsEven : ∀ u, first ≤ u → u < first + 2 * k →
        NonemptyRow a s F u := by
      intro u hu0 hu1
      exact hrows u hu0 (by omega)
    obtain ⟨cyc, hcyc, _, hkeep⟩ :=
      pairBlockChain F (ha F.horizontalCoord) (ha F.remainingCoord)
        first k hk hrowsEven mark hmark
    have hepcyc : EdgeOnCycle e cyc :=
      hkeep p e hp0 (by omega) heext (Or.inr hmarkp)
    have hfqcyc : EdgeOnCycle f cyc :=
      hkeep q f hq0 (by omega) hfext (Or.inr hmarkq)
    have hfull : stripVertices a s F first (2 * k) =
        layerVertices a s := by
      change stripVertices a s F (rowFirst a s F) (2 * k) =
        layerVertices a s
      dsimp [m, first, last] at hmk
      rw [← hmk]
      exact stripVertices_full F (by simpa [first, last] using hfl)
    rw [hfull] at hcyc
    refine ⟨cyc, ?_, hepcyc, hfqcyc⟩
    simpa [inducedListedGraph, Gamma] using hcyc
  · have hk : 0 < k := by omega
    let j := k - 1
    have hmj : m = 3 + 2 * j := by
      dsimp [j]
      omega
    have hrowsOdd : ∀ u, first ≤ u → u < first + (3 + 2 * j) →
        NonemptyRow a s F u := by
      intro u hu0 hu1
      exact hrows u hu0 (by omega)
    obtain ⟨cyc, hcyc, hkeep⟩ :=
      firstTerminalPairBlockChain F (ha F.horizontalCoord)
        (ha F.remainingCoord) first j hrowsOdd mark hmark
    have hepcyc : EdgeOnCycle e cyc :=
      hkeep p e hp0 (by omega) heext (Or.inr hmarkp)
    have hfqcyc : EdgeOnCycle f cyc :=
      hkeep q f hq0 (by omega) hfext (Or.inr hmarkq)
    have hfull : stripVertices a s F first (3 + 2 * j) =
        layerVertices a s := by
      change stripVertices a s F (rowFirst a s F) (3 + 2 * j) =
        layerVertices a s
      dsimp [m, first, last] at hmj
      rw [← hmj]
      exact stripVertices_full F (by simpa [first, last] using hfl)
    rw [hfull] at hcyc
    refine ⟨cyc, ?_, hepcyc, hfqcyc⟩
    simpa [inducedListedGraph, Gamma] using hcyc

#print axioms horizontalCoord_mem_rowValues_of_layer_mem
#print axioms rowPoint_eq_of_layer_mem_row
#print axioms crossEdgeAt_of_crossesRowGap
#print axioms nonemptyRow_of_layer_mem_row
#print axioms crossesRowGap_nonemptyRows
#print axioms stripVertices_full
#print axioms distinctGapMarks
#print axioms t2DifferentGaps

end Brualdi.RealizationGraph.CycleTheorem
