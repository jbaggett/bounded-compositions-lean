/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.MainTheorems
import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleTheorem
import BrualdiLean.RealizationGraph.TraversalT2.ShortEndpointTheorem

/-!
# The formal proofs of each main theorem prove one proposition

`theorem_1_1_short` (Sections 3 and 4 of the paper), `theorem_1_1_tower` (the cycle-tower
supplement) and `theorem_1_1_cycle` (an earlier route) are proofs of propositions. By proof
irrelevance an equation between two of them elaborates, and then closes by `rfl`, exactly when the
two statements are definitionally equal. `ShortCycleTheorem.lean` checks the first two against each
other; this file checks both against the third. It also checks `theorem_1_2_short` (the route of
the paper) against `theorem_1_2_all_dimensions` (the earlier proof), and `PeelRoute.theorem_6_8`
(Section 6 of the paper) against `theorem_1_2_dimension_three` (the earlier proof, by the route of
the three-bin supplement). It declares nothing, so no axiom trace changes.

This file imports `MainTheorems`, which `ShortCycleTheorem` deliberately does not: the short proofs
do not depend on the earlier proofs in it.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

example : @theorem_1_1_short = @theorem_1_1_cycle := rfl

example : @theorem_1_1_tower = @theorem_1_1_cycle := rfl

example : @theorem_1_2_short = @theorem_1_2_all_dimensions := rfl

example : @PeelRoute.theorem_6_8 = @theorem_1_2_dimension_three := rfl

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
