/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.LiftSplice

/-! # A singleton ear on a selected cycle edge -/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Insert `z` between the displayed endpoints of a selected edge. -/
def earSpliceWord {V : Type*} (a z b : V) (rest : List V) : List V :=
  a :: z :: b :: rest

/-- A singleton outside a selected cycle can be inserted on any selected
edge adjacent to both of its endpoints.  Every other old edge survives. -/
theorem singleton_ear_splice {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (S : Finset (Fin d → ℕ)) (cyc : List (Fin d → ℕ))
    (hcyc : IsHamiltonCycle (inducedListedGraph (Gamma c r) S) cyc)
    (e : LayerEdge c r) (he : EdgeOnCycle e cyc)
    (z : Fin d → ℕ) (hz : z ∉ S)
    (hleft : (Gamma c r).Adj e.left z)
    (hright : (Gamma c r).Adj z e.right) :
    ∃ merged,
      IsHamiltonCycle
        (inducedListedGraph (Gamma c r) (insert z S)) merged ∧
      (∀ f : LayerEdge c r, EdgeOnCycle f cyc → ¬sameEdge f e →
        EdgeOnCycle f merged) ∧
      (e.left, z) ∈ cyclePairs merged ∧
      (z, e.right) ∈ cyclePairs merged := by
  obtain ⟨rest, hexposed, hrot⟩ := expose_edge_oriented e hcyc he
  let merged := earSpliceWord e.left z e.right rest
  have hzword : z ∉ (e.left :: e.right :: rest) := by
    intro hzw
    exact hz ((hexposed.2.2.1 z).mp hzw)
  have hnodup : merged.Nodup := by
    have hold := hexposed.1
    simp only [List.nodup_cons] at hold
    have hzparts : z ≠ e.left ∧ z ≠ e.right ∧ z ∉ rest := by
      simpa only [List.mem_cons, not_or] using hzword
    dsimp only [merged, earSpliceWord]
    simp only [List.nodup_cons]
    refine ⟨?_, ?_, hold.2⟩
    · intro ha
      simp only [List.mem_cons] at ha
      rcases ha with ha | ha
      · exact hzparts.1 ha.symm
      · exact hold.1 (by simpa only [List.mem_cons] using ha)
    · intro hzmem
      simp only [List.mem_cons] at hzmem
      rcases hzmem with hzmem | hzmem
      · exact hzparts.2.1 hzmem
      · exact hzparts.2.2 hzmem
  have hlen : 3 ≤ merged.length := by
    simp [merged, earSpliceWord]
  have hpop : ∀ x, x ∈ merged ↔ x ∈ insert z S := by
    intro x
    have hold := hexposed.2.2.1 x
    simp only [merged, earSpliceWord, List.mem_cons, Finset.mem_insert]
    simp only [List.mem_cons] at hold
    tauto
  have hadj : ∀ p, p ∈ cyclePairs merged →
      (Gamma c r).Adj p.1 p.2 := by
    intro p hp
    simp only [merged, earSpliceWord, cyclePairs, cyclePairsAux,
      List.mem_cons] at hp
    rcases hp with hp | hp | hp
    · subst p
      exact hleft
    · subst p
      exact hright
    · exact hexposed.2.2.2 p (by
        simp only [cyclePairs, cyclePairsAux, List.mem_cons]
        exact Or.inr hp)
  refine ⟨merged, ⟨hnodup, hlen, hpop, hadj⟩, ?_, ?_, ?_⟩
  · intro f hf hne
    have hf' := (hrot f).mpr hf
    have hpairNe : ¬sameUndirectedPair f.left f.right e.left e.right := by
      simpa [sameEdge_iff_sameUndirectedPair] using hne
    rcases hf' with hf' | hf'
    · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at hf'
      rcases hf' with hp | hp
      · apply (hpairNe (Or.inl
          ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)).elim
      · exact Or.inl (by
          simp only [merged, earSpliceWord, cyclePairs, cyclePairsAux,
            List.mem_cons]
          exact Or.inr (Or.inr hp))
    · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at hf'
      rcases hf' with hp | hp
      · apply (hpairNe (Or.inr
          ⟨congrArg Prod.snd hp, congrArg Prod.fst hp⟩)).elim
      · exact Or.inr (by
          simp only [merged, earSpliceWord, cyclePairs, cyclePairsAux,
            List.mem_cons]
          exact Or.inr (Or.inr hp))
  · simp [merged, earSpliceWord, cyclePairs, cyclePairsAux]
  · simp [merged, earSpliceWord, cyclePairs, cyclePairsAux]

#print axioms singleton_ear_splice

end Brualdi.RealizationGraph.CycleTheorem
