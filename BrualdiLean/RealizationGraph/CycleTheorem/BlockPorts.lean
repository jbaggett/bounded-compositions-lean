/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BlockChain
import Mathlib.Data.List.Intervals

/-!
# Exposed ports of the T2 strip cycles

This module turns the explicit cycle words from Lemmas 3.1 and 3.2 into the
port facts needed by the block-chain induction.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Population of `n` consecutive rows beginning with row `t`. -/
def stripVertices (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame)
    (t n : ℕ) : Finset (Fin 3 → ℕ) :=
  (List.flatMap (fun u => rowVertices a s F u) (List.range' t n)).toFinset

theorem rowValues_eq_Ico {a : Fin 3 → ℕ} {s : ℕ} {F : RowFrame}
    {t : ℕ} (ht : NonemptyRow a s F t) :
    rowValues a s F t =
      List.Ico (rowLower a s F t) (rowUpper a s F t + 1) := by
  simp only [rowValues, ht.1, ht.2.1, and_self, if_pos, List.Ico]

theorem pair_mem_pathPairs_Ico {lo hi y : ℕ}
    (hlo : lo ≤ y) (hhi : y + 1 < hi) :
    (y, y + 1) ∈ pathPairs (List.Ico lo hi) := by
  have hy2 : y + 2 ≤ hi := by omega
  have hdecomp : List.Ico lo hi =
      List.Ico lo y ++ List.Ico y (y + 2) ++ List.Ico (y + 2) hi := by
    rw [List.Ico.append_consecutive hlo (by omega),
      List.Ico.append_consecutive (by omega) hy2]
  rw [hdecomp]
  have hmid : List.Ico y (y + 2) = [y, y + 1] := by
    rw [List.Ico, show y + 2 - y = 2 by omega]
    rfl
  rw [hmid]
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    (pair_mem_pathPairs_of_append (List.Ico lo y)
      (List.Ico (y + 2) hi) y (y + 1))

theorem horizontal_pair_mem_pathPairs_rowVertices
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy' : y + 1 ∈ rowValues a s F t) :
    (rowPoint F t y (s - t - y),
        rowPoint F t (y + 1) (s - t - (y + 1))) ∈
      pathPairs (rowVertices a s F t) := by
  have ht : NonemptyRow a s F t := by
    have h := mem_rowValues_iff.mp hy
    exact ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2⟩
  have hlo : rowLower a s F t ≤ y := (mem_rowValues_iff.mp hy).2.2.1
  have hhi : y + 1 < rowUpper a s F t + 1 := by
    exact Nat.lt_succ_of_le (mem_rowValues_iff.mp hy').2.2.2
  rw [rowVertices, rowValues_eq_Ico ht]
  obtain ⟨pre, post, hword⟩ :=
    mem_pathPairs_iff_append.mp (pair_mem_pathPairs_Ico hlo hhi)
  rw [hword, List.map_append]
  simp only [List.map_cons]
  exact pair_mem_pathPairs_of_append (pre.map fun z =>
    rowPoint F t z (s - t - z)) (post.map fun z =>
    rowPoint F t z (s - t - z)) _ _

theorem horizontalLayerEdge_on_row_cycle
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy' : y + 1 ∈ rowValues a s F t) :
    EdgeOnCycle (horizontalLayerEdge F hy hy') (rowVertices a s F t) := by
  exact Or.inl (pathPairs_subset_cyclePairs
    (horizontal_pair_mem_pathPairs_rowVertices F hy hy'))

theorem reverse_pathPairs_mem {V : Type*} {word : List V} {u v : V}
    (hp : (u, v) ∈ pathPairs word) :
    (v, u) ∈ pathPairs word.reverse := by
  obtain ⟨pre, post, rfl⟩ := mem_pathPairs_iff_append.mp hp
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc]
  exact pair_mem_pathPairs_of_append post.reverse pre.reverse v u

theorem pathPairs_mem_of_append_left {V : Type*} {p : V × V}
    (pre : List V) {word : List V} (hp : p ∈ pathPairs word) :
    p ∈ pathPairs (pre ++ word) := by
  obtain ⟨inside, post, rfl⟩ := mem_pathPairs_iff_append.mp hp
  rw [← List.append_assoc]
  exact pair_mem_pathPairs_of_append (pre ++ inside) post p.1 p.2

theorem horizontalLayerEdge_on_twoRowBoundary_first
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy' : y + 1 ∈ rowValues a s F t) :
    EdgeOnCycle (horizontalLayerEdge F hy hy')
      (twoRowBoundary a s F t) := by
  have hp := horizontal_pair_mem_pathPairs_rowVertices F hy hy'
  have hp' := pathPairs_mem_of_append_right
    (rowVertices a s F (t + 1)).reverse hp
  change (rowPoint F t y (s - t - y),
      rowPoint F t (y + 1) (s - t - (y + 1))) ∈
        cyclePairs (twoRowBoundary a s F t) ∨ _
  exact Or.inl (by
    simpa only [twoRowBoundary] using pathPairs_subset_cyclePairs hp')

theorem horizontalLayerEdge_on_twoRowBoundary_last
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F (t + 1))
    (hy' : y + 1 ∈ rowValues a s F (t + 1)) :
    EdgeOnCycle (horizontalLayerEdge F hy hy')
      (twoRowBoundary a s F t) := by
  have hp := horizontal_pair_mem_pathPairs_rowVertices F hy hy'
  have hpRev := reverse_pathPairs_mem hp
  have hpActual :
      (rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1)),
        rowPoint F (t + 1) y (s - (t + 1) - y)) ∈
        pathPairs (rowVertices a s F t ++
          (rowVertices a s F (t + 1)).reverse) := by
    exact pathPairs_mem_of_append_left (rowVertices a s F t) hpRev
  change _ ∨
    (rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1)),
      rowPoint F (t + 1) y (s - (t + 1) - y)) ∈
        cyclePairs (twoRowBoundary a s F t)
  exact Or.inr (by
    simpa only [twoRowBoundary] using
      pathPairs_subset_cyclePairs hpActual)

theorem horizontalLayerEdge_on_firstTerminal_last
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F (t + 2))
    (hy' : y + 1 ∈ rowValues a s F (t + 2)) :
    EdgeOnCycle (horizontalLayerEdge F hy hy')
      (firstTerminalThreeRowWord a s F t) := by
  have hpRev := reverse_pathPairs_mem
    (horizontal_pair_mem_pathPairs_rowVertices F hy hy')
  have hpPrefix := pathPairs_mem_of_cons
    (rowPoint F (t + 1) (rowUpper a s F (t + 1))
      (s - (t + 1) - rowUpper a s F (t + 1))) hpRev
  have hpAll := pathPairs_mem_of_append_right
    [rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1))] hpPrefix
  have hfull :
      (rowPoint F (t + 2) (y + 1) (s - (t + 2) - (y + 1)),
        rowPoint F (t + 2) y (s - (t + 2) - y)) ∈ pathPairs
        (firstEarPath a s F t ++
          (rowPoint F (t + 1) (rowUpper a s F (t + 1))
            (s - (t + 1) - rowUpper a s F (t + 1)) ::
          (rowVertices a s F (t + 2)).reverse ++
          [rowPoint F (t + 1) (rowLower a s F (t + 1))
            (s - (t + 1) - rowLower a s F (t + 1))])) := by
    exact pathPairs_mem_of_append_left (firstEarPath a s F t) hpAll
  change _ ∨
    (rowPoint F (t + 2) (y + 1) (s - (t + 2) - (y + 1)),
      rowPoint F (t + 2) y (s - (t + 2) - y)) ∈
        cyclePairs (firstTerminalThreeRowWord a s F t)
  exact Or.inr (by
    simpa only [firstTerminalThreeRowWord, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append] using
      pathPairs_subset_cyclePairs hfull)

theorem horizontalLayerEdge_on_lastTerminal_first
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t y : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy' : y + 1 ∈ rowValues a s F t) :
    EdgeOnCycle (horizontalLayerEdge F hy hy')
      (lastTerminalThreeRowWord a s F t) := by
  have hp := horizontal_pair_mem_pathPairs_rowVertices F hy hy'
  have hpAll := pathPairs_mem_of_append_right
    ([rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))] ++
      (lastEarPath a s F t).reverse ++
      [rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))]) hp
  change (rowPoint F t y (s - t - y),
      rowPoint F t (y + 1) (s - t - (y + 1))) ∈
        cyclePairs (lastTerminalThreeRowWord a s F t) ∨ _
  exact Or.inl (by
    simpa only [lastTerminalThreeRowWord, List.append_assoc] using
      pathPairs_subset_cyclePairs hpAll)

theorem pair_mem_cyclePairs_append_boundary {V : Type*}
    {A B : List V} {u v : V} (hu : A.getLast? = some u)
    (hv : B.head? = some v) : (u, v) ∈ cyclePairs (A ++ B) := by
  have huMem : u ∈ A.getLast? := by simp [hu]
  have hA := List.dropLast_append_getLast? u huMem
  cases hB : B with
  | nil => simp [hB] at hv
  | cons x xs =>
      have hx : x = v := by simpa [hB] using hv
      subst x
      rw [← hA, List.append_assoc]
      exact pair_mem_cyclePairs_of_append A.dropLast xs u v

theorem pair_mem_pathPairs_append_boundary {V : Type*}
    {A B : List V} {u v : V} (hu : A.getLast? = some u)
    (hv : B.head? = some v) : (u, v) ∈ pathPairs (A ++ B) := by
  have huMem : u ∈ A.getLast? := by simp [hu]
  have hA := List.dropLast_append_getLast? u huMem
  cases hB : B with
  | nil => simp [hB] at hv
  | cons x xs =>
      have hx : x = v := by simpa [hB] using hv
      subst x
      rw [← hA, List.append_assoc]
      exact pair_mem_pathPairs_of_append A.dropLast xs u v

theorem closing_pair_mem_cyclePairs_append {V : Type*}
    {A B : List V} {u v : V} (hu : A.head? = some u)
    (hv : B.getLast? = some v) : (v, u) ∈ cyclePairs (A ++ B) := by
  cases hA : A with
  | nil => simp [hA] at hu
  | cons x xs =>
      have hx : x = u := by simpa [hA] using hu
      subst x
      have hvMem : v ∈ B.getLast? := by simp [hv]
      have hB := List.dropLast_append_getLast? v hvMem
      rw [← hB]
      have hclose := closing_pair_mem_cyclePairs u
        (xs ++ B.dropLast ++ [v])
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hclose
      simpa only [List.cons_append, List.append_assoc,
        List.getLast?_singleton, Option.getD_some] using hclose

theorem right_extreme_pair_twoRowBoundary
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1)) :
    (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t),
      rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))) ∈
      cyclePairs (twoRowBoundary a s F t) := by
  rw [twoRowBoundary]
  apply pair_mem_cyclePairs_append_boundary
  · exact rowVertices_getLast? F ht
  · rw [List.head?_reverse, rowVertices_getLast? F ht1]

theorem left_extreme_pair_twoRowBoundary
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1)) :
    (rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1)),
      rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) ∈
      cyclePairs (twoRowBoundary a s F t) := by
  rw [twoRowBoundary]
  apply closing_pair_mem_cyclePairs_append
  · exact rowVertices_head? F ht
  · rw [List.getLast?_reverse, rowVertices_head? F ht1]

/-- Every one of the two extreme cross-edges of a two-row block is retained
by the boundary cycle of Lemma 3.1. -/
theorem extremeCrossEdge_on_twoRowBoundary
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1))
    {e : LayerEdge a s} (he : ExtremeCrossEdgeAt a s F t e) :
    EdgeOnCycle e (twoRowBoundary a s F t) := by
  rcases he with
    ⟨y, hy, hy1, heq, hleft | hright⟩ |
    ⟨y, hy, hy1, hypos, heq, hleft | hright⟩
  · have hlit : EdgeOnCycle (straightCrossLayerEdge F hy hy1)
        (twoRowBoundary a s F t) := by
      apply Or.inr
      change (rowPoint F (t + 1) y (s - (t + 1) - y),
        rowPoint F t y (s - t - y)) ∈ _
      have hb : rowLower a s F t = rowLower a s F (t + 1) :=
        hleft.1.symm.trans hleft.2
      rw [hleft.1]
      convert left_extreme_pair_twoRowBoundary F ht ht1 using 1 <;>
        rw [hb]
    exact (edgeOnCycle_congr heq _).mpr hlit
  · have hlit : EdgeOnCycle (straightCrossLayerEdge F hy hy1)
        (twoRowBoundary a s F t) := by
      apply Or.inl
      change (rowPoint F t y (s - t - y),
        rowPoint F (t + 1) y (s - (t + 1) - y)) ∈ _
      have hb : rowUpper a s F t = rowUpper a s F (t + 1) :=
        hright.1.symm.trans hright.2
      rw [hright.1]
      convert right_extreme_pair_twoRowBoundary F ht ht1 using 1 <;>
        rw [hb]
    exact (edgeOnCycle_congr heq _).mpr hlit
  · have hlit : EdgeOnCycle (skewCrossLayerEdge F hy hy1 hypos)
        (twoRowBoundary a s F t) := by
      apply Or.inr
      change (rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1)),
        rowPoint F t y (s - t - y)) ∈ _
      have hb : rowLower a s F t - 1 = rowLower a s F (t + 1) := by
        rw [← hleft.1]
        exact hleft.2
      rw [hleft.1, hb]
      exact left_extreme_pair_twoRowBoundary F ht ht1
    exact (edgeOnCycle_congr heq _).mpr hlit
  · have hlit : EdgeOnCycle (skewCrossLayerEdge F hy hy1 hypos)
        (twoRowBoundary a s F t) := by
      apply Or.inl
      change (rowPoint F t y (s - t - y),
        rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1))) ∈ _
      have hb : rowUpper a s F t - 1 = rowUpper a s F (t + 1) := by
        rw [← hright.1]
        exact hright.2
      rw [hright.1, hb]
      exact right_extreme_pair_twoRowBoundary F ht ht1
    exact (edgeOnCycle_congr heq _).mpr hlit

/-- Turn the two literal extreme boundary pairs at a gap into retention of
every `ExtremeCrossEdgeAt` declaration at that gap. -/
theorem extremeCrossEdge_onCycle_of_boundary_pairs
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (cyc : List (Fin 3 → ℕ))
    (hleft :
      (rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1)),
        rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)) ∈ cyclePairs cyc)
    (hright :
      (rowPoint F t (rowUpper a s F t)
          (s - t - rowUpper a s F t),
        rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1))) ∈ cyclePairs cyc)
    {e : LayerEdge a s} (he : ExtremeCrossEdgeAt a s F t e) :
    EdgeOnCycle e cyc := by
  rcases he with
    ⟨y, hy, hy1, heq, hL | hR⟩ |
    ⟨y, hy, hy1, hypos, heq, hL | hR⟩
  · apply (edgeOnCycle_congr heq _).mpr
    apply Or.inr
    change (rowPoint F (t + 1) y (s - (t + 1) - y),
      rowPoint F t y (s - t - y)) ∈ _
    have hb : rowLower a s F t = rowLower a s F (t + 1) :=
      hL.1.symm.trans hL.2
    rw [hL.1]
    convert hleft using 1 <;> rw [hb]
  · apply (edgeOnCycle_congr heq _).mpr
    apply Or.inl
    change (rowPoint F t y (s - t - y),
      rowPoint F (t + 1) y (s - (t + 1) - y)) ∈ _
    have hb : rowUpper a s F t = rowUpper a s F (t + 1) :=
      hR.1.symm.trans hR.2
    rw [hR.1]
    convert hright using 1 <;> rw [hb]
  · apply (edgeOnCycle_congr heq _).mpr
    apply Or.inr
    change (rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1)),
      rowPoint F t y (s - t - y)) ∈ _
    have hb : rowLower a s F t - 1 = rowLower a s F (t + 1) := by
      rw [← hL.1]
      exact hL.2
    rw [hL.1, hb]
    exact hleft
  · apply (edgeOnCycle_congr heq _).mpr
    apply Or.inl
    change (rowPoint F t y (s - t - y),
      rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1))) ∈ _
    have hb : rowUpper a s F t - 1 = rowUpper a s F (t + 1) := by
      rw [← hR.1]
      exact hR.2
    rw [hR.1, hb]
    exact hright

theorem firstTerminal_right_pair_first_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t),
      rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))) ∈
      cyclePairs (firstTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t),
        rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1))) ∈
        pathPairs (firstEarPath a s F t ++
          [rowPoint F (t + 1) (rowUpper a s F (t + 1))
            (s - (t + 1) - rowUpper a s F (t + 1))]) :=
    pair_mem_pathPairs_append_boundary (firstEarPath_getLast? F ht) (by simp)
  have hp' := pathPairs_mem_of_append_right
    ((rowVertices a s F (t + 2)).reverse ++
      [rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))]) hp
  simpa only [firstTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp'

theorem firstTerminal_left_pair_first_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    (rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1)),
      rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) ∈
      cyclePairs (firstTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1)),
        rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) ∈
        cyclePairs (firstEarPath a s F t ++
          ([rowPoint F (t + 1) (rowUpper a s F (t + 1))
              (s - (t + 1) - rowUpper a s F (t + 1))] ++
            (rowVertices a s F (t + 2)).reverse ++
            [rowPoint F (t + 1) (rowLower a s F (t + 1))
              (s - (t + 1) - rowLower a s F (t + 1))])) := by
    apply closing_pair_mem_cyclePairs_append
    · exact firstEarPath_head? F ht
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  simpa only [firstTerminalThreeRowWord, List.append_assoc] using hp

theorem firstTerminal_right_pair_last_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) :
    (rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1)),
      rowPoint F (t + 2) (rowUpper a s F (t + 2))
        (s - (t + 2) - rowUpper a s F (t + 2))) ∈
      cyclePairs (firstTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1)),
        rowPoint F (t + 2) (rowUpper a s F (t + 2))
          (s - (t + 2) - rowUpper a s F (t + 2))) ∈
        pathPairs
          ([rowPoint F (t + 1) (rowUpper a s F (t + 1))
            (s - (t + 1) - rowUpper a s F (t + 1))] ++
          (rowVertices a s F (t + 2)).reverse) :=
    pair_mem_pathPairs_append_boundary (by simp) (by
      rw [List.head?_reverse, rowVertices_getLast? F ht2])
  have hp' := pathPairs_mem_of_append_right
    [rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1))] hp
  have hp'' := pathPairs_mem_of_append_left (firstEarPath a s F t) hp'
  simpa only [firstTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp''

theorem firstTerminal_left_pair_last_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) :
    (rowPoint F (t + 2) (rowLower a s F (t + 2))
        (s - (t + 2) - rowLower a s F (t + 2)),
      rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))) ∈
      cyclePairs (firstTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 2) (rowLower a s F (t + 2))
          (s - (t + 2) - rowLower a s F (t + 2)),
        rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1))) ∈
        pathPairs ((rowVertices a s F (t + 2)).reverse ++
          [rowPoint F (t + 1) (rowLower a s F (t + 1))
            (s - (t + 1) - rowLower a s F (t + 1))]) :=
    pair_mem_pathPairs_append_boundary (by
      rw [List.getLast?_reverse, rowVertices_head? F ht2]) (by simp)
  have hp' := pathPairs_mem_of_append_left
    (firstEarPath a s F t ++
      [rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))]) hp
  simpa only [firstTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp'

theorem extremeCrossEdge_on_firstTerminal_firstGap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) {e : LayerEdge a s}
    (he : ExtremeCrossEdgeAt a s F t e) :
    EdgeOnCycle e (firstTerminalThreeRowWord a s F t) :=
  extremeCrossEdge_onCycle_of_boundary_pairs F _
    (firstTerminal_left_pair_first_gap F ht)
    (firstTerminal_right_pair_first_gap F ht) he

theorem extremeCrossEdge_on_firstTerminal_lastGap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) {e : LayerEdge a s}
    (he : ExtremeCrossEdgeAt a s F (t + 1) e) :
    EdgeOnCycle e (firstTerminalThreeRowWord a s F t) :=
  extremeCrossEdge_onCycle_of_boundary_pairs F _
    (firstTerminal_left_pair_last_gap F ht2)
    (firstTerminal_right_pair_last_gap F ht2) he

#print axioms stripVertices
#print axioms horizontalLayerEdge_on_twoRowBoundary_first
#print axioms horizontalLayerEdge_on_twoRowBoundary_last
#print axioms horizontalLayerEdge_on_firstTerminal_last
#print axioms horizontalLayerEdge_on_lastTerminal_first
#print axioms extremeCrossEdge_on_twoRowBoundary

end Brualdi.RealizationGraph.CycleTheorem
