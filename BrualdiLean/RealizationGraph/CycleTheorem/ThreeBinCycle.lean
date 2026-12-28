/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2DifferentGaps
import BrualdiLean.RealizationGraph.CycleTheorem.TripleTower

/-!
# Lemma 3.1 of the paper: every proper three-bin graph has a Hamilton cycle

This follows the paper's proof.  Fix the view whose row coordinate is coordinate `0`.  Cut its
rows into blocks of two consecutive rows, with one block of three at the bottom when the number
of rows is odd.  Build a cycle on each block and join neighboring blocks by a switch at a
lozenge.  The two chains of blocks are `pairBlockChain` (an even number of rows) and
`firstTerminalPairBlockChain` (an odd number), used here with no marked edge.  With marked edges
the same chains prove `T2Statement`, the cycle-tower supplement's Lemma T1.2 (a stronger Lemma 3.1).
-/

set_option autoImplicit false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- **Lemma 3.1.** Every proper three-bin graph has a Hamilton cycle. -/
theorem threeBin_hamiltonCycle (a : Fin 3 → ℕ) (ha : ∀ i, 0 < a i) (s : ℕ) (hs : 0 < s)
    (hsc : s < capacity a) : ∃ cyc, IsHamiltonCycle (Gamma a s) cyc := by
  obtain ⟨F⟩ : Nonempty RowFrame := ⟨standardRowFrame0⟩
  have hlt : rowFirst a s F < rowLast a s F := rowFirst_lt_rowLast ha hs hsc F
  have hrows : ∀ u, rowFirst a s F ≤ u →
      u < rowFirst a s F + (rowLast a s F + 1 - rowFirst a s F) →
      NonemptyRow a s F u := by
    intro u hu0 hu1
    rw [nonemptyRow_iff F]
    omega
  have hfull := stripVertices_full F hlt.le
  -- No edge is marked: the chains then keep only the edges every block cycle keeps.
  let mark : ℕ → Option (LayerEdge a s) := fun _ => none
  have hmark : ∀ g e, mark g = some e → ExtremeCrossEdgeAt a s F g e := by
    intro g e h
    simp [mark] at h
  rcases Nat.even_or_odd' (rowLast a s F + 1 - rowFirst a s F) with ⟨k, hk | hk⟩
  · -- An even number of rows: blocks of two.
    obtain ⟨cyc, hcyc, -, -⟩ :=
      pairBlockChain F (ha F.horizontalCoord) (ha F.remainingCoord) (rowFirst a s F) k
        (by omega) (fun u hu0 hu1 => hrows u hu0 (by omega)) mark hmark
    rw [← hk, hfull] at hcyc
    exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc⟩
  · -- An odd number of rows: a block of three at the bottom, then blocks of two.
    obtain ⟨cyc, hcyc, -⟩ :=
      firstTerminalPairBlockChain F (ha F.horizontalCoord) (ha F.remainingCoord)
        (rowFirst a s F) (k - 1) (fun u hu0 hu1 => hrows u hu0 (by omega)) mark hmark
    have hcount : 3 + 2 * (k - 1) = rowLast a s F + 1 - rowFirst a s F := by omega
    rw [hcount, hfull] at hcyc
    exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc⟩

/-- Lemma 3.1 for a capacity vector indexed by `Fin d` with `d = 3`. -/
theorem hasHamiltonCycle_of_dimension_three (d : ℕ) (c : Fin d → ℕ) (hd : d = 3)
    (hc : ∀ i, 0 < c i) (r : ℕ) (hr : 0 < r) (hrc : r < capacity c) :
    HasHamiltonCycle c r := by
  subst hd
  exact threeBin_hamiltonCycle c hc r hr hrc

#print axioms threeBin_hamiltonCycle
#print axioms hasHamiltonCycle_of_dimension_three

end Brualdi.RealizationGraph.CycleTheorem
