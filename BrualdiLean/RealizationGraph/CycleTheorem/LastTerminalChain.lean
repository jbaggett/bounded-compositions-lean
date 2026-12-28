/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.LastTerminalPorts

/-!
# Pairs followed by a last-terminal three-row block

This is the missing reflected chain from the Wave 3 frontier.  Its invariant
keeps every gap internal to a two-row block and both gaps of the terminal
block.  Only the first-row horizontal ports are exported, which is exactly
what the two-terminal assembly consumes.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def LastTerminalInternalGap (t k g : ℕ) : Prop :=
  PairInternalGap t k g ∨ g = t + 2 * k ∨ g = t + 2 * k + 1

theorem lastTerminalPairBlockChain {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (hhor : 0 < a F.horizontalCoord) (hrem : 0 < a F.remainingCoord)
    (t k : ℕ)
    (hrows : ∀ u, t ≤ u → u < t + (2 * k + 3) →
      NonemptyRow a s F u) :
    ∃ cyc,
      IsHamiltonCycle (inducedListedGraph (Gamma a s)
        (stripVertices a s F t (2 * k + 3))) cyc ∧
      (∀ y (hy : y ∈ rowValues a s F t)
        (hy' : y + 1 ∈ rowValues a s F t),
        EdgeOnCycle (horizontalLayerEdge F hy hy') cyc) ∧
      ∀ g e, t ≤ g → g + 1 < t + (2 * k + 3) →
        ExtremeCrossEdgeAt a s F g e →
        LastTerminalInternalGap t k g → EdgeOnCycle e cyc := by
  let u := t + 2 * k
  have hu := hrows u (by simp [u]) (by dsimp [u]; omega)
  have hu1 := hrows (u + 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
  have hu2 := hrows (u + 2) (by dsimp [u]; omega) (by dsimp [u]; omega)
  have hterminal : IsHamiltonCycle (inducedListedGraph (Gamma a s)
      (stripVertices a s F u 3)) (lastTerminalThreeRowWord a s F u) := by
    simpa [stripVertices, List.range'] using
      terminal_three_row_cycle_last F hhor hrem hu hu1 hu2
  by_cases hk0 : k = 0
  · subst k
    refine ⟨lastTerminalThreeRowWord a s F t, ?_, ?_, ?_⟩
    · simpa [u] using hterminal
    · intro y hy hy'
      exact horizontalLayerEdge_on_lastTerminal_first F hy hy'
    · intro g e htg hgend he _
      by_cases hg : g = t
      · subst g
        exact extremeCrossEdge_on_lastTerminal_firstGap F (hrows t (by omega)
          (by omega)) he
      · have hg1 : g = t + 1 := by omega
        subst g
        exact extremeCrossEdge_on_lastTerminal_lastGap F
          (hrows (t + 2) (by omega) (by omega)) he
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hrowsPair : ∀ r, t ≤ r → r < t + 2 * k →
        NonemptyRow a s F r := by
      intro r hr0 hr1
      exact hrows r hr0 (by omega)
    obtain ⟨cycA, hA, hportsA, hkeepA⟩ :=
      pairBlockChain F hhor hrem t k hk hrowsPair
        (fun _ => none) (by simp)
    have hu_pred : u - 1 + 1 = u := by dsimp [u]; omega
    have hlenLower : 2 ≤ (rowVertices a s F (u - 1)).length := by
      have hm2 := hrows (u - 2) (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hm1 := hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hm0 := hrows u (by dsimp [u]; omega) (by dsimp [u]; omega)
      have h1 : u - 2 + 1 = u - 1 := by dsimp [u]; omega
      have h2 : u - 2 + 2 = u := by dsimp [u]; omega
      simpa only [h1] using middle_row_nonsingleton F hhor hrem hm2
        (by simpa only [h1] using hm1) (by simpa only [h2] using hm0)
    have hlenUpper : 2 ≤ (rowVertices a s F u).length := by
      have hm1 := hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hm0 := hrows u (by dsimp [u]; omega) (by dsimp [u]; omega)
      have hp1 := hrows (u + 1) (by dsimp [u]; omega) (by dsimp [u]; omega)
      have h2 : u - 1 + 2 = u + 1 := by omega
      simpa only [hu_pred] using middle_row_nonsingleton F hhor hrem hm1
        (by simpa only [hu_pred] using hm0) (by simpa only [h2] using hp1)
    obtain ⟨L⟩ := unmarked_interfaceLozenge F
      (hrows (u - 1) (by dsimp [u]; omega) (by dsimp [u]; omega))
      (by simpa only [hu_pred] using hu) hlenLower
      (by simpa only [hu_pred] using hlenUpper)
    have hLower : EdgeOnCycle L.lower cycA := by
      rcases L.lower_horizontal with ⟨y, hy, hy', hEq⟩
      rw [hEq]
      simpa [u] using hportsA.2 y hy hy'
    have hUpper : EdgeOnCycle L.upper
        (lastTerminalThreeRowWord a s F u) := by
      rcases L.upper_horizontal with ⟨y, hy, hy', hEq⟩
      rw [hEq]
      simpa only [hu_pred] using
        horizontalLayerEdge_on_lastTerminal_first F hy hy'
    have hdisj : Disjoint (stripVertices a s F t (2 * k))
        (stripVertices a s F u 3) := by
      simpa [u] using stripVertices_disjoint_adjacent F t (2 * k) 3
    obtain ⟨merged, hM, htransA, htransB, _⟩ :=
      splice_at_interfaceLozenge F L _ _ cycA
        (lastTerminalThreeRowWord a s F u)
        hA hterminal hLower hUpper hdisj
    refine ⟨merged, ?_, ?_, ?_⟩
    · rw [stripVertices_union_adjacent F t (2 * k) 3] at hM
      exact hM
    · intro y hy hy'
      apply htransA (horizontalLayerEdge F hy hy') (hportsA.1 y hy hy')
      apply sameRowPairs_ne F (u := t) (v := u - 1)
      · simp [horizontalLayerEdge]
      · exact L.lower_row
      · dsimp [u]
        omega
    · intro g e htg hgend he hplan
      by_cases hgb : g < u - 1
      · apply htransA e
        · apply hkeepA g e htg (by dsimp [u] at hgb ⊢; omega) he
          left
          rcases hplan with hpair | hEq | hEq
          · exact hpair
          · omega
          · omega
        · exact crossesRowGap_ne_sameRowPair F
            (extremeCrossEdge_crossesRowGap F he)
            (L.lower_row.1.trans L.lower_row.2.symm)
      · by_cases hgi : g = u - 1
        · rcases hplan with hpair | hEq | hEq
          · rcases hpair with ⟨i, hi, hEq'⟩
            omega
          · omega
          · omega
        · apply htransB e
          · by_cases hg : g = u
            · subst g
              exact extremeCrossEdge_on_lastTerminal_firstGap F hu he
            · have hg1 : g = u + 1 := by
                dsimp [u] at hgb hgi hgend ⊢
                omega
              subst g
              exact extremeCrossEdge_on_lastTerminal_lastGap F hu2 he
          · exact crossesRowGap_ne_sameRowPair F
              (extremeCrossEdge_crossesRowGap F he)
              (L.upper_row.1.trans L.upper_row.2.symm)

#print axioms LastTerminalInternalGap
#print axioms lastTerminalPairBlockChain

end Brualdi.RealizationGraph.CycleTheorem
