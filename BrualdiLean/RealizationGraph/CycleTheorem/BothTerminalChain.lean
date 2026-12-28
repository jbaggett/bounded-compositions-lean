/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.LastTerminalChain

/-!
# First-terminal, pairs, last-terminal chain

This is case 3 of Theorem 4.1.  The first terminal block is spliced to the
already assembled pairs-then-last-terminal tail.  Every odd relative gap is
internal to one of those blocks.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def BothTerminalInternalGap (t k g : ℕ) : Prop :=
  g = t ∨ g = t + 1 ∨ LastTerminalInternalGap (t + 3) k g

theorem bothTerminalPairBlockChain {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (hhor : 0 < a F.horizontalCoord) (hrem : 0 < a F.remainingCoord)
    (t k : ℕ)
    (hrows : ∀ u, t ≤ u → u < t + (3 + 2 * k + 3) →
      NonemptyRow a s F u) :
    ∃ cyc,
      IsHamiltonCycle (inducedListedGraph (Gamma a s)
        (stripVertices a s F t (3 + 2 * k + 3))) cyc ∧
      ∀ g e, t ≤ g → g + 1 < t + (3 + 2 * k + 3) →
        ExtremeCrossEdgeAt a s F g e →
        BothTerminalInternalGap t k g → EdgeOnCycle e cyc := by
  have ht := hrows t (by omega) (by omega)
  have ht1 := hrows (t + 1) (by omega) (by omega)
  have ht2 := hrows (t + 2) (by omega) (by omega)
  have hA : IsHamiltonCycle (inducedListedGraph (Gamma a s)
      (stripVertices a s F t 3)) (firstTerminalThreeRowWord a s F t) := by
    simpa [stripVertices, List.range'] using
      terminal_three_row_cycle_first F hhor hrem ht ht1 ht2
  have hrowsTail : ∀ u, t + 3 ≤ u →
      u < t + 3 + (2 * k + 3) → NonemptyRow a s F u := by
    intro u hu0 hu1
    exact hrows u (by omega) (by omega)
  obtain ⟨cycB, hB, hportsB, hkeepB⟩ :=
    lastTerminalPairBlockChain F hhor hrem (t + 3) k hrowsTail
  have ht3 := hrows (t + 3) (by omega) (by omega)
  have ht4 := hrows (t + 4) (by omega) (by omega)
  have hlenLower : 2 ≤ (rowVertices a s F (t + 2)).length := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      middle_row_nonsingleton F hhor hrem ht1 ht2 ht3
  have hlenUpper : 2 ≤ (rowVertices a s F (t + 3)).length := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      middle_row_nonsingleton F hhor hrem ht2 ht3 ht4
  obtain ⟨L⟩ := unmarked_interfaceLozenge F ht2 ht3 hlenLower hlenUpper
  have hLower : EdgeOnCycle L.lower
      (firstTerminalThreeRowWord a s F t) := by
    rcases L.lower_horizontal with ⟨y, hy, hy', hEq⟩
    rw [hEq]
    exact horizontalLayerEdge_on_firstTerminal_last F hy hy'
  have hUpper : EdgeOnCycle L.upper cycB := by
    rcases L.upper_horizontal with ⟨y, hy, hy', hEq⟩
    rw [hEq]
    simpa only [Nat.add_assoc] using hportsB y hy hy'
  have hdisj : Disjoint (stripVertices a s F t 3)
      (stripVertices a s F (t + 3) (2 * k + 3)) := by
    simpa only using stripVertices_disjoint_adjacent F t 3 (2 * k + 3)
  obtain ⟨merged, hM, htransA, htransB, _⟩ :=
    splice_at_interfaceLozenge F L _ _
      (firstTerminalThreeRowWord a s F t) cycB
      hA hB hLower hUpper hdisj
  refine ⟨merged, ?_, ?_⟩
  · rw [stripVertices_union_adjacent F t 3 (2 * k + 3)] at hM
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
      · rcases hplan with hEq | hEq | htail
        · omega
        · omega
        · rcases htail with hpair | hEq | hEq
          · rcases hpair with ⟨i, hi, hEq'⟩
            omega
          · omega
          · omega
      · apply htransB e
        · apply hkeepB g e (by omega) (by omega) he
          rcases hplan with hEq | hEq | htail
          · omega
          · omega
          · exact htail
        · exact crossesRowGap_ne_sameRowPair F
            (extremeCrossEdge_crossesRowGap F he)
            (L.upper_row.1.trans L.upper_row.2.symm)

#print axioms BothTerminalInternalGap
#print axioms bothTerminalPairBlockChain

end Brualdi.RealizationGraph.CycleTheorem
