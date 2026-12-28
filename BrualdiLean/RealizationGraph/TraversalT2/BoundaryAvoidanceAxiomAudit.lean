/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.MainTheorems

/-!
# Axiom audit for four-dimensional boundary avoidance

Every `native_decide` in `BoundaryAvoidance` has a syntactically bounded
carrier:

* `boundary_active_form_and_configuration_counts` evaluates closed literal
  lists (26 active forms and 955 both-planar configurations).
* `boundary_finite_decision` evaluates the closed 955-element both-planar
  configuration list.
* `boundary_finite_decision_mode_minima` evaluates the same closed list of
  length 955.
* `boundary_active_forms_inclusion_exclusion_count` evaluates the closed
  26-form list; the unbounded stable tails are handled by a proved strip
  bijection, not by native evaluation.
* `boundary_small_active_partner_bound` evaluates the closed list of 64 active
  presentations containing the four exceptional small-factor graphs.
* `boundary_eight_small_rank_classification` quantifies only over `r < 5` and
  `a,b,c < r+2`.

The one-planar boundary cases (cut bin of capacity at least two) use no
finite decision: `fourDimensionalBoundaryAvoidance_onePlanar` depends only on
the three standard axioms.  The former ten-form table, its 441 one-planar
configurations, and the certificate `boundary_five_small_rank_classification`
have been retired.

In particular, no native decision procedure ranges over an arbitrary parent
layer, capacity list, or terminal.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2
namespace BoundedCompositionLayer

#print axioms boundary_active_form_and_configuration_counts
#print axioms boundary_finite_decision
#print axioms boundary_finite_decision_mode_minima
#print axioms boundary_active_forms_inclusion_exclusion_count
#print axioms boundary_triple_correction_vanishes
#print axioms boundary_tail_inclusion_exclusion_count
#print axioms boundary_small_active_partner_bound
#print axioms boundary_eight_small_rank_classification
#print axioms boundaryBoxPoint_chain_data
#print axioms exists_saturated_matching_below_middle
#print axioms exists_residual_edge
#print axioms exists_two_unblocked_partners
#print axioms boundaryResidualEdge_onePlanar
#print axioms fourDimensionalBoundaryAvoidance_onePlanar
#print axioms fourDimensionalBoundaryAvoidance
#print axioms theorem_1_2_all_dimensions
#print axioms theorem_1_1_cycle

end BoundedCompositionLayer
end BrualdiInterchange.TraversalT2
