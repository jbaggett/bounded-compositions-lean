/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.FourRowBridge

/-!
# The same-row-gap case of T2

The parity-selected partitions from `T2.lean` are realized by the Wave 3
pair/first-terminal chain and the reflected chains proved in this wave.  The
only partition exception is the explicit four-row bridge.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem t2SameGap : T2SameGapResidue := by
  intro a ha s hs hsc e f heper hfper hne F p hep hfp
  have heext : ExtremeCrossEdgeAt a s F p e :=
    (crossEdge_perimeter_iff_extreme F
      (crossEdgeAt_of_crossesRowGap F hep)).mp heper
  have hfext : ExtremeCrossEdgeAt a s F p f :=
    (crossEdge_perimeter_iff_extreme F
      (crossEdgeAt_of_crossesRowGap F hfp)).mp hfper
  have hprows := crossesRowGap_nonemptyRows F hep
  let first := rowFirst a s F
  let last := rowLast a s F
  let m := last + 1 - first
  let r := p - first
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
  have hp0 : first ≤ p :=
    (nonemptyRow_iff F).mp hprows.1 |>.1
  have hp1 : p + 1 < first + m := by
    have := (nonemptyRow_iff F).mp hprows.2
    dsimp [first, last, m] at *
    omega
  have hpr : p = first + r := by
    dsimp [r]
    omega
  have hrange : r + 1 < m := by
    dsimp [r] at *
    omega
  rcases Nat.even_or_odd' m with ⟨k, hmk | hmk⟩
  · have hk : 0 < k := by omega
    rcases Nat.even_or_odd' r with ⟨l, hrl | hrl⟩
    · have hrowsEven : ∀ u, first ≤ u → u < first + 2 * k →
          NonemptyRow a s F u := by
        intro u hu0 hu1
        exact hrows u hu0 (by omega)
      obtain ⟨cyc, hcyc, _, hkeep⟩ :=
        pairBlockChain F (ha F.horizontalCoord) (ha F.remainingCoord)
          first k hk hrowsEven (fun _ => none) (by simp)
      have hinternal : PairInternalGap first k p := by
        exact ⟨l, by omega, by rw [hpr, hrl]⟩
      have hecyc := hkeep p e hp0 (by omega) heext (Or.inl hinternal)
      have hfcyc := hkeep p f hp0 (by omega) hfext (Or.inl hinternal)
      have hfull : stripVertices a s F first (2 * k) = layerVertices a s := by
        change stripVertices a s F (rowFirst a s F) (2 * k) =
          layerVertices a s
        dsimp [m, first, last] at hmk
        rw [← hmk]
        exact stripVertices_full F (by simpa [first, last] using hfl)
      rw [hfull] at hcyc
      exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc,
        hecyc, hfcyc⟩
    · by_cases hk2 : k = 2
      · subst k
        have hr1 : r = 1 := by omega
        have hp : p = first + 1 := by omega
        have hbridgeRows : ∀ u, first ≤ u → u ≤ first + 3 →
            NonemptyRow a s F u := by
          intro u hu0 hu1
          exact hrows u hu0 (by omega)
        obtain ⟨cyc, hcyc, hecyc, hfcyc⟩ :=
          fourRowMiddleGapBridge a s F first ha hbridgeRows e f heper hfper
            (by simpa [hp] using hep) (by simpa [hp] using hfp) hne
        change IsHamiltonCycle (inducedListedGraph (Gamma a s)
          (stripVertices a s F first 4)) cyc at hcyc
        have hfull : stripVertices a s F first 4 = layerVertices a s := by
          change stripVertices a s F (rowFirst a s F) 4 = layerVertices a s
          dsimp [m, first, last] at hmk
          rw [← hmk]
          exact stripVertices_full F (by simpa [first, last] using hfl)
        rw [hfull] at hcyc
        exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc,
          hecyc, hfcyc⟩
      · have hk3 : 3 ≤ k := by omega
        let j := k - 3
        have hmj : m = 3 + 2 * j + 3 := by
          dsimp [j]
          omega
        have hrowsBoth : ∀ u, first ≤ u →
            u < first + (3 + 2 * j + 3) → NonemptyRow a s F u := by
          intro u hu0 hu1
          exact hrows u hu0 (by omega)
        obtain ⟨cyc, hcyc, hkeep⟩ :=
          bothTerminalPairBlockChain F (ha F.horizontalCoord)
            (ha F.remainingCoord) first j hrowsBoth
        have hinternal : BothTerminalInternalGap first j p := by
          by_cases hl0 : l = 0
          · right; left
            omega
          · let i := l - 1
            have hri : r = 3 + 2 * i := by
              dsimp [i]
              omega
            right; right
            by_cases hij : i < j
            · left
              exact ⟨i, hij, by rw [hpr, hri]; omega⟩
            · right; left
              dsimp [i, j] at hij ⊢
              omega
        have hecyc := hkeep p e hp0 (by omega) heext hinternal
        have hfcyc := hkeep p f hp0 (by omega) hfext hinternal
        have hfull : stripVertices a s F first (3 + 2 * j + 3) =
            layerVertices a s := by
          change stripVertices a s F (rowFirst a s F) (3 + 2 * j + 3) =
            layerVertices a s
          dsimp [m, first, last] at hmj
          rw [← hmj]
          exact stripVertices_full F (by simpa [first, last] using hfl)
        rw [hfull] at hcyc
        exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc,
          hecyc, hfcyc⟩
  · have hk : 0 < k := by omega
    let j := k - 1
    have hmj : m = 3 + 2 * j := by
      dsimp [j]
      omega
    rcases Nat.even_or_odd' r with ⟨l, hrl | hrl⟩
    · have hmjLast : m = 2 * j + 3 := by omega
      have hrowsLast : ∀ u, first ≤ u → u < first + (2 * j + 3) →
          NonemptyRow a s F u := by
        intro u hu0 hu1
        exact hrows u hu0 (by omega)
      obtain ⟨cyc, hcyc, _, hkeep⟩ :=
        lastTerminalPairBlockChain F (ha F.horizontalCoord)
          (ha F.remainingCoord) first j hrowsLast
      have hinternal : LastTerminalInternalGap first j p := by
        by_cases hlj : l < j
        · left
          exact ⟨l, hlj, by rw [hpr, hrl]⟩
        · right; left
          omega
      have hecyc := hkeep p e hp0 (by omega) heext hinternal
      have hfcyc := hkeep p f hp0 (by omega) hfext hinternal
      have hfull : stripVertices a s F first (2 * j + 3) =
          layerVertices a s := by
        change stripVertices a s F (rowFirst a s F) (2 * j + 3) =
          layerVertices a s
        dsimp [m, first, last] at hmjLast
        rw [← hmjLast]
        exact stripVertices_full F (by simpa [first, last] using hfl)
      rw [hfull] at hcyc
      exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc,
        hecyc, hfcyc⟩
    · have hrowsFirst : ∀ u, first ≤ u → u < first + (3 + 2 * j) →
          NonemptyRow a s F u := by
        intro u hu0 hu1
        exact hrows u hu0 (by omega)
      obtain ⟨cyc, hcyc, hkeep⟩ :=
        firstTerminalPairBlockChain F (ha F.horizontalCoord)
          (ha F.remainingCoord) first j hrowsFirst
          (fun _ => none) (by simp)
      have hinternal : FirstTerminalInternalGap first j p := by
        by_cases hl0 : l = 0
        · right; left
          omega
        · right; right
          let i := l - 1
          exact ⟨i, by dsimp [i]; omega, by dsimp [i]; rw [hpr, hrl]; omega⟩
      have hecyc := hkeep p e hp0 (by omega) heext (Or.inl hinternal)
      have hfcyc := hkeep p f hp0 (by omega) hfext (Or.inl hinternal)
      have hfull : stripVertices a s F first (3 + 2 * j) =
          layerVertices a s := by
        change stripVertices a s F (rowFirst a s F) (3 + 2 * j) =
          layerVertices a s
        dsimp [m, first, last] at hmj
        rw [← hmj]
        exact stripVertices_full F (by simpa [first, last] using hfl)
      rw [hfull] at hcyc
      exact ⟨cyc, by simpa [inducedListedGraph, Gamma] using hcyc,
        hecyc, hfcyc⟩

#print axioms t2SameGap

end Brualdi.RealizationGraph.CycleTheorem
