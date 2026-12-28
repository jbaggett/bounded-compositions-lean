/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleBridge
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Final
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton

/-!
# Hamilton path endpoints in Theorems 1.2 and 1.3

`theorem_1_2_short_of` combines the Hamilton-connectedness conclusion of Theorem 1.2
with Theorem 1.3. The latter enters through `PlanarCharacterizationStatement`.
`theorem_1_2_short` retains the earlier proof by peeling for existing callers.
`theorem_1_2_and_1_3` in the file `ShortSectionSeven.lean` uses the row proof.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- Theorems 1.2 and 1.3 for Hamilton path endpoints, given the three-bin
characterization of blocked pairs. -/
theorem theorem_1_2_short_of (h : PlanarCharacterizationStatement) :
    UnifiedCharacterizationStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne
  constructor
  · intro hnoPath
    have hthree : layer.dimension = 3 := by
      by_contra hnotThree
      exact hnoPath (corollary_1_3_short layer hpositive hproper (by omega)
        left right hleft hright hne)
    exact ⟨hthree, (h layer left right hpositive hproper
      hthree hleft hright hne).mp hnoPath⟩
  · rintro ⟨hthree, hbad⟩
    exact badStarNecessity layer left right hpositive hproper hthree hne hbad

/-- Theorems 1.2 and 1.3 for Hamilton path endpoints, using the earlier proof by peeling. -/
theorem theorem_1_2_short : UnifiedCharacterizationStatement :=
  theorem_1_2_short_of PeelRoute.theorem_6_8

#print axioms theorem_1_2_short

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
