/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Assembly
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Infrastructure
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Distant
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.PeelLift
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.PeelBlocked
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.ExceptionalShape
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.NeitherApplies
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.SmallGraphs

/-!
# Theorem 1.3 by the printed route (the declaration keeps its earlier number, 6.8)

`theorem_6_8` is the three-bin characterization proved as Section 6 of the paper proves it: cut
between distant terminals (Lemma 6.3), else peel two rows (Lemma 6.5), else every capacity is at
most six (Proposition 6.6) and the finite computation of Lemma 6.7 applies. Its statement is
`PlanarCharacterizationStatement`, the statement of `theorem_1_2_dimension_three` in
`MainTheorems.lean`.

It depends on one certificate, `smallGraphsSweep_checked`, and on none of the eight certificates
of the earlier formal proof.

`smallGraphs` is Lemma 6.7 as printed, for every unblocked pair of every small graph. A small
graph is a proper three-bin graph, so it is a special case of `theorem_6_8`. This is not circular:
`theorem_6_8` uses only the restricted form `smallGraphsReached`. The paper proves Lemma 6.7 first,
by computing all 13,308 representative paths; here the printed form comes after Theorem 1.3.

`section6_statements` collects every statement of `Statements.lean`, so that the lemmas the
assembly uses only indirectly are on record too.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

/-- **Theorem 1.3 (three bins)**, in its negative form, by the route of Section 6. -/
theorem theorem_6_8 : PlanarCharacterizationStatement :=
  planarCharacterization_of_route distantTerminals peelSetup peelLift neitherApplies
    smallGraphsReached normalization trimmedExtrema

/-- **Lemma 6.7 (small graphs)**, as printed, obtained from Theorem 1.3. -/
theorem smallGraphs : SmallGraphsStatement := by
  intro layer u v _ hthree _ hu hv hne hbad
  obtain ⟨hpositive, hproper, hdimension⟩ := hthree
  by_contra hnoPath
  exact hbad ((theorem_6_8 layer u v hpositive hproper hdimension hu hv hne).mp hnoPath)

/-- Every statement of Section 6, as formalized in `Statements.lean`. -/
theorem section6_statements :
    RejectionLowerStatement ∧ RejectionUpperStatement ∧ RailStatement ∧
    DistantTerminalsStatement ∧ PeelSetupStatement ∧ ReroutingStatement ∧
    PeelLiftStatement ∧ PeelBlockedStatement ∧ ExceptionalShapeStatement ∧
    NeitherAppliesStatement ∧ SmallGraphsReachedStatement ∧ SmallGraphsStatement ∧
    NormalizationStatement ∧ TrimmedExtremaStatement :=
  ⟨rejectionLower, rejectionUpper, rail, distantTerminals, peelSetup, rerouting, peelLift,
    peelBlocked, exceptionalShape, neitherApplies, smallGraphsReached, smallGraphs,
    normalization, trimmedExtrema⟩

end PeelRoute

end BrualdiInterchange.TraversalT2
