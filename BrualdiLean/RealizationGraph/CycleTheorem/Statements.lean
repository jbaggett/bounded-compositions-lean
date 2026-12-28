/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.FourVertices

/-!
# Honest statement ledger for the cycle-theorem chain

The declarations in this file are definitions of propositions.  They do not
assert the deferred mathematical results and introduce no axioms.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Lemma 3.1: a tower splices every proper layer after one coordinate is
appended. -/
def IntervalSpliceStatement : Prop :=
  ∀ (d : ℕ) (c : Fin d → ℕ) (A : ℕ), 0 < A → CycleTower c →
    ∀ r, 0 < r → r < capacity (appendCapacity c A) →
      HasHamiltonCycle (appendCapacity c A) r

/-- Lemma 4.2: a two-buffered tower remains two-buffered after appending an
arbitrary positive coordinate. -/
def TwoBufferStabilityStatement : Prop :=
  ∀ (d : ℕ) (c : Fin d → ℕ) (A : ℕ), 0 < A →
    BufferedCycleTower c 2 → Nonempty (BufferedCycleTower (appendCapacity c A) 2)

/-- Lemma 4.3: the first lift from a three-coordinate tower creates a
two-buffered four-coordinate tower. -/
def OneBufferFirstLiftStatement : Prop :=
  ∀ (c : Fin 3 → ℕ) (A : ℕ), 0 < A → CycleTower c →
    Nonempty (BufferedCycleTower (appendCapacity c A) 2)

/-- Merged lift.  Appending a positive coordinate to ANY cycle tower yields a
two-buffered tower, whatever the tower carried before.

This is the single statement behind both `TwoBufferStabilityStatement` and
`OneBufferFirstLiftStatement`.  The two were separate because the three-coordinate
tower comes out one buffer short: at rank one a positive triple is a triangle with
exactly three edges, which is two ports plus one buffer.  The separation was
unnecessary.  The buffers of the *input* tower are never used; the new buffers are
selected fresh from the lifted cycle, which has at least four edges because the
appended coordinate puts the effective dimension at four or more. -/
def BufferedLiftStatement : Prop :=
  ∀ (d : ℕ) (c : Fin d → ℕ) (A : ℕ), 0 < A → CycleTower c →
    Nonempty (BufferedCycleTower (appendCapacity c A) 2)

/-- T2: two distinct prescribed perimeter edges occur on one selected
Hamilton cycle of the three-coordinate layer. -/
def T2Statement : Prop :=
  ∀ (a : Fin 3 → ℕ), (∀ i, 0 < a i) →
    ∀ (s : ℕ), 0 < s → s < capacity a →
      ∀ (e f : LayerEdge a s), PerimeterEdge e → PerimeterEdge f →
        (¬ sameEdge e f) →
        ∃ cyc, IsHamiltonCycle (Gamma a s) cyc ∧
          EdgeOnCycle e cyc ∧ EdgeOnCycle f cyc

/-- TRIPLE TOWER: simultaneous compatible, distinct ports at every proper
rank of every positive triple. -/
def TripleTowerStatement : Prop :=
  ∀ a : Fin 3 → ℕ, (∀ i, 0 < a i) → Nonempty (CycleTower a)

/-- Theorem 4.4, stated with exactly the audited population: after deleting
zero capacities, effective dimension at least three, and `0 < r < C`. -/
def DimensionReductionStatement : Prop :=
  TripleTowerStatement →
    ∀ (d : ℕ) (c : Fin d → ℕ) (r : ℕ),
      NonPathPopulation c r → HasHamiltonCycle c r

/-- Final non-path bounded-composition Hamilton-cycle theorem. -/
def FinalCycleTheoremStatement : Prop :=
  ∀ (d : ℕ) (c : Fin d → ℕ) (r : ℕ),
    NonPathPopulation c r → HasHamiltonCycle c r

#print axioms IntervalSpliceStatement
#print axioms TwoBufferStabilityStatement
#print axioms OneBufferFirstLiftStatement
#print axioms T2Statement
#print axioms TripleTowerStatement
#print axioms DimensionReductionStatement
#print axioms FinalCycleTheoremStatement

end Brualdi.RealizationGraph.CycleTheorem
