/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2DifferentGaps

/-!
# Reflected terminal ports for the T2 same-gap assembly

The Wave 3 port module exported the horizontal splice side of the reflected
terminal word, but not its four extreme cross-edges.  This file supplies the
literal boundary-pair statements and packages them as `EdgeOnCycle` facts.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem lastTerminal_right_pair_first_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t),
      rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))) ∈
      cyclePairs (lastTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t),
        rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1))) ∈
        pathPairs (rowVertices a s F t ++
          [rowPoint F (t + 1) (rowUpper a s F (t + 1))
            (s - (t + 1) - rowUpper a s F (t + 1))]) :=
    pair_mem_pathPairs_append_boundary (rowVertices_getLast? F ht) (by simp)
  have hp' := pathPairs_mem_of_append_right
    ((lastEarPath a s F t).reverse ++
      [rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))]) hp
  simpa only [lastTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp'

theorem lastTerminal_left_pair_first_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) :
    (rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1)),
      rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) ∈
      cyclePairs (lastTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1)),
        rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) ∈
        cyclePairs (rowVertices a s F t ++
          ([rowPoint F (t + 1) (rowUpper a s F (t + 1))
              (s - (t + 1) - rowUpper a s F (t + 1))] ++
            (lastEarPath a s F t).reverse ++
            [rowPoint F (t + 1) (rowLower a s F (t + 1))
              (s - (t + 1) - rowLower a s F (t + 1))])) := by
    apply closing_pair_mem_cyclePairs_append
    · exact rowVertices_head? F ht
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  simpa only [lastTerminalThreeRowWord, List.append_assoc] using hp

theorem lastTerminal_right_pair_last_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) :
    (rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1)),
      rowPoint F (t + 2) (rowUpper a s F (t + 2))
        (s - (t + 2) - rowUpper a s F (t + 2))) ∈
      cyclePairs (lastTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1)),
        rowPoint F (t + 2) (rowUpper a s F (t + 2))
          (s - (t + 2) - rowUpper a s F (t + 2))) ∈
        pathPairs
          ([rowPoint F (t + 1) (rowUpper a s F (t + 1))
            (s - (t + 1) - rowUpper a s F (t + 1))] ++
          (lastEarPath a s F t).reverse) :=
    pair_mem_pathPairs_append_boundary (by simp) (by
      rw [List.head?_reverse, lastEarPath_getLast? F ht2])
  have hp' := pathPairs_mem_of_append_right
    [rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1))] hp
  have hp'' := pathPairs_mem_of_append_left (rowVertices a s F t) hp'
  simpa only [lastTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp''

theorem lastTerminal_left_pair_last_gap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) :
    (rowPoint F (t + 2) (rowLower a s F (t + 2))
        (s - (t + 2) - rowLower a s F (t + 2)),
      rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))) ∈
      cyclePairs (lastTerminalThreeRowWord a s F t) := by
  have hp :
      (rowPoint F (t + 2) (rowLower a s F (t + 2))
          (s - (t + 2) - rowLower a s F (t + 2)),
        rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1))) ∈
        pathPairs ((lastEarPath a s F t).reverse ++
          [rowPoint F (t + 1) (rowLower a s F (t + 1))
            (s - (t + 1) - rowLower a s F (t + 1))]) :=
    pair_mem_pathPairs_append_boundary (by
      rw [List.getLast?_reverse, lastEarPath_head? F ht2]) (by simp)
  have hp' := pathPairs_mem_of_append_left
    (rowVertices a s F t ++
      [rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))]) hp
  simpa only [lastTerminalThreeRowWord, List.append_assoc] using
    pathPairs_subset_cyclePairs hp'

theorem extremeCrossEdge_on_lastTerminal_firstGap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht : NonemptyRow a s F t) {e : LayerEdge a s}
    (he : ExtremeCrossEdgeAt a s F t e) :
    EdgeOnCycle e (lastTerminalThreeRowWord a s F t) :=
  extremeCrossEdge_onCycle_of_boundary_pairs F _
    (lastTerminal_left_pair_first_gap F ht)
    (lastTerminal_right_pair_first_gap F ht) he

theorem extremeCrossEdge_on_lastTerminal_lastGap
    {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (ht2 : NonemptyRow a s F (t + 2)) {e : LayerEdge a s}
    (he : ExtremeCrossEdgeAt a s F (t + 1) e) :
    EdgeOnCycle e (lastTerminalThreeRowWord a s F t) :=
  extremeCrossEdge_onCycle_of_boundary_pairs F _
    (lastTerminal_left_pair_last_gap F ht2)
    (lastTerminal_right_pair_last_gap F ht2) he

#print axioms lastTerminal_right_pair_first_gap
#print axioms lastTerminal_left_pair_first_gap
#print axioms lastTerminal_right_pair_last_gap
#print axioms lastTerminal_left_pair_last_gap
#print axioms extremeCrossEdge_on_lastTerminal_firstGap
#print axioms extremeCrossEdge_on_lastTerminal_lastGap

end Brualdi.RealizationGraph.CycleTheorem
