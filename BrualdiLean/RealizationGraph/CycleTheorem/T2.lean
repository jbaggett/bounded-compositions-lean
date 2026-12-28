/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.TerminalThreeRowsLast

/-!
# T2 block plans and exact assembly residues

This module formalizes all parity block partitions from Theorem 4.1.  The
remaining graph-level assembly claims are proposition definitions, not
assertions.  This makes the proof frontier machine-readable without adding
an axiom or a vacuous hypothesis.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- The four block patterns used in Theorem 4.1.  The parameter counts the
two-row blocks. -/
inductive T2BlockPlan : ℕ → Type
  | allPairs (k : ℕ) : T2BlockPlan (2 * k)
  | firstThree (k : ℕ) : T2BlockPlan (3 + 2 * k)
  | lastThree (k : ℕ) : T2BlockPlan (2 * k + 3)
  | bothThree (k : ℕ) : T2BlockPlan (3 + 2 * k + 3)

/-- Literal consecutive block sizes for a T2 plan. -/
def T2BlockPlan.sizes {m : ℕ} : T2BlockPlan m → List ℕ
  | .allPairs k => List.replicate k 2
  | .firstThree k => 3 :: List.replicate k 2
  | .lastThree k => List.replicate k 2 ++ [3]
  | .bothThree k => 3 :: (List.replicate k 2 ++ [3])

/-- A size list is an honest partition into only two- and three-row blocks. -/
def ValidT2BlockSizes (m : ℕ) (bs : List ℕ) : Prop :=
  bs.sum = m ∧ ∀ b ∈ bs, b = 2 ∨ b = 3

theorem t2BlockPlan_valid {m : ℕ} (P : T2BlockPlan m) :
    ValidT2BlockSizes m P.sizes := by
  cases P <;>
    simp [T2BlockPlan.sizes, ValidT2BlockSizes, Nat.mul_comm,
      Nat.add_assoc] <;> aesop

/-- The gaps made internal by a plan.  Besides the parity class needed by
Theorem 4.1, a terminal three-row block can internalize one harmless extra
gap; the definition records those extras too. -/
def T2BlockPlan.InternalGap {m : ℕ} (P : T2BlockPlan m) (p : ℕ) : Prop :=
  p + 1 < m ∧
    match P with
    | .allPairs _ => Even p
    | .firstThree _ => p = 0 ∨ Odd p
    | .lastThree _ => Even p ∨ p + 2 = m
    | .bothThree _ => p = 0 ∨ Odd p ∨ p + 2 = m

theorem allPairs_internal_even {k p : ℕ} (hp : p + 1 < 2 * k)
    (heven : Even p) :
    (T2BlockPlan.allPairs k).InternalGap p :=
  ⟨hp, heven⟩

theorem firstThree_internal_odd {k p : ℕ}
    (hp : p + 1 < 3 + 2 * k) (hodd : Odd p) :
    (T2BlockPlan.firstThree k).InternalGap p :=
  ⟨hp, Or.inr hodd⟩

theorem lastThree_internal_even {k p : ℕ}
    (hp : p + 1 < 2 * k + 3) (heven : Even p) :
    (T2BlockPlan.lastThree k).InternalGap p :=
  ⟨hp, Or.inl heven⟩

theorem bothThree_internal_odd {k p : ℕ}
    (hp : p + 1 < 3 + 2 * k + 3) (hodd : Odd p) :
    (T2BlockPlan.bothThree k).InternalGap p :=
  ⟨hp, Or.inr (Or.inl hodd)⟩

/-- Case 1, odd row count and odd marked gap: first terminal block. -/
theorem parity_case_one_odd_gap {m p : ℕ} (hm : Odd m)
    (hm3 : 3 ≤ m) (hp : p + 1 < m) (hodd : Odd p) :
    ∃ k, m = 3 + 2 * k ∧
      (T2BlockPlan.firstThree k).InternalGap p := by
  rcases hm with ⟨j, hj⟩
  have hjpos : 0 < j := by omega
  refine ⟨j - 1, ?_, ?_⟩
  · omega
  · simpa [hj] using firstThree_internal_odd
      (k := j - 1) (p := p) (by omega) hodd

/-- Case 1, odd row count and even marked gap: last terminal block. -/
theorem parity_case_one_even_gap {m p : ℕ} (hm : Odd m)
    (hm3 : 3 ≤ m) (hp : p + 1 < m) (heven : Even p) :
    ∃ k, m = 2 * k + 3 ∧
      (T2BlockPlan.lastThree k).InternalGap p := by
  rcases hm with ⟨j, hj⟩
  have hjpos : 0 < j := by omega
  refine ⟨j - 1, ?_, ?_⟩
  · omega
  · simpa [hj] using lastThree_internal_even
      (k := j - 1) (p := p) (by omega) heven

/-- Case 2, even row count and even marked gap: all pairs. -/
theorem parity_case_two {m p : ℕ} (hm : Even m)
    (hp : p + 1 < m) (heven : Even p) :
    ∃ k, m = 2 * k ∧
      (T2BlockPlan.allPairs k).InternalGap p := by
  rcases hm with ⟨k, rfl⟩
  refine ⟨k, by omega, ?_⟩
  exact allPairs_internal_even (by omega) heven

/-- Case 3, even row count at least six and odd marked gap: terminal
three-row blocks at both ends. -/
theorem parity_case_three {m p : ℕ} (hm : Even m)
    (hm6 : 6 ≤ m) (hp : p + 1 < m) (hodd : Odd p) :
    ∃ k, m = 3 + 2 * k + 3 ∧
      (T2BlockPlan.bothThree k).InternalGap p := by
  rcases hm with ⟨j, hj⟩
  have hj3 : 3 ≤ j := by omega
  refine ⟨j - 3, ?_, ?_⟩
  · omega
  · simpa [hj] using bothThree_internal_odd
      (k := j - 3) (p := p) (by omega) hodd

/-- An undirected layer edge crosses row gap `p` in the selected frame. -/
def CrossesRowGap {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    (p : ℕ) (e : LayerEdge a s) : Prop :=
  (e.left F.rowCoord = p ∧ e.right F.rowCoord = p + 1) ∨
    (e.right F.rowCoord = p ∧ e.left F.rowCoord = p + 1)

/-- Exact graph-level different-gap claim still required to instantiate the
block-chain splice assembly.  This is a definition of a proposition and
therefore contributes no theorem or axiom. -/
def T2DifferentGapsResidue : Prop :=
  ∀ (a : Fin 3 → ℕ), (∀ i, 0 < a i) →
    ∀ (s : ℕ), 0 < s → s < capacity a →
      ∀ (e f : LayerEdge a s), PerimeterEdge e → PerimeterEdge f →
        ¬sameEdge e f →
        ∀ (F : RowFrame) (p q : ℕ), CrossesRowGap F p e →
          CrossesRowGap F q f → p ≠ q →
          ∃ cyc, IsHamiltonCycle (Gamma a s) cyc ∧
            EdgeOnCycle e cyc ∧ EdgeOnCycle f cyc

/-- Exact same-gap residue: both distinct extremes at one gap, including the
`m=4,p=1` direct bridge.  Again this is only a proposition definition. -/
def T2SameGapResidue : Prop :=
  ∀ (a : Fin 3 → ℕ), (∀ i, 0 < a i) →
    ∀ (s : ℕ), 0 < s → s < capacity a →
      ∀ (e f : LayerEdge a s), PerimeterEdge e → PerimeterEdge f →
        ¬sameEdge e f →
        ∀ (F : RowFrame) (p : ℕ), CrossesRowGap F p e →
          CrossesRowGap F p f →
          ∃ cyc, IsHamiltonCycle (Gamma a s) cyc ∧
            EdgeOnCycle e cyc ∧ EdgeOnCycle f cyc

/-- The isolated exceptional bridge obligation from Theorem 4.1. -/
def FourRowMiddleGapBridgeResidue : Prop :=
  ∀ (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ),
    (∀ i, 0 < a i) →
    (∀ u, t ≤ u → u ≤ t + 3 → NonemptyRow a s F u) →
    ∀ (e f : LayerEdge a s), PerimeterEdge e → PerimeterEdge f →
      CrossesRowGap F (t + 1) e → CrossesRowGap F (t + 1) f →
      ¬sameEdge e f →
      ∃ cyc, IsHamiltonCycle
        (inducedListedGraph (Gamma a s)
          ((List.flatMap (fun u => rowVertices a s F u)
            (List.range' t 4)).toFinset)) cyc ∧
        EdgeOnCycle e cyc ∧ EdgeOnCycle f cyc

#print axioms T2BlockPlan
#print axioms T2BlockPlan.sizes
#print axioms ValidT2BlockSizes
#print axioms t2BlockPlan_valid
#print axioms T2BlockPlan.InternalGap
#print axioms allPairs_internal_even
#print axioms firstThree_internal_odd
#print axioms lastThree_internal_even
#print axioms bothThree_internal_odd
#print axioms parity_case_one_odd_gap
#print axioms parity_case_one_even_gap
#print axioms parity_case_two
#print axioms parity_case_three
#print axioms CrossesRowGap
#print axioms T2DifferentGapsResidue
#print axioms T2SameGapResidue
#print axioms FourRowMiddleGapBridgeResidue

end Brualdi.RealizationGraph.CycleTheorem
