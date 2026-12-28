/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
/-
The two main theorems of the bounded-composition traversal paper, assembled
unconditionally.  Proposition 6.4 is supplied by
`fourDimensionalBoundaryAvoidance`.

The chain consists of:
  * `planarSelection`               -- dim-3 cut selection (paper Prop 5.5), UNCONDITIONAL
  * `planarCharacterization`        -- dim-3 endpoint characterization (Thm 1.2 at dim 3)
  * `planarHalfPathGlue`            -- half-path concatenation
  * `fourDimensionalBoundaryInduction`, `higherDimensionalReduction`, `unifiedAssembly`
  * `cycleTheorem`, `exists_adjacent_not_badStar`
NOTE: the Lean route to Theorem 1.1 DIFFERS from the paper's Section 3 constructive
perimeter-cycle/splice proof: here a Hamilton cycle is obtained as a spanning path between two
adjacent vertices (via Theorem 1.2) plus the closing edge. This is deliberate.
-/
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly
import BrualdiLean.RealizationGraph.TraversalT2.CycleTheorem
import BrualdiLean.RealizationGraph.TraversalT2.BoundaryAvoidance
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinDirectRescue
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton

namespace BrualdiInterchange.TraversalT2
namespace BoundedCompositionLayer

/-- **Theorem 1.2 (endpoint characterization), all dimensions ≥ 3.** -/
theorem theorem_1_2_all_dimensions : UnifiedCharacterizationStatement :=
  unifiedAssembly
    (planarCharacterization planarSelection)
    planarHalfPathGlue
    (fourDimensionalBoundaryAvoidance (planarCharacterization planarSelection))
    fourDimensionalBoundaryInduction
    higherDimensionalReduction

/-- **Theorem 1.1 (cycle theorem).** Every positive proper layer of effective dimension ≥ 3 that is
not a nontrivial path has a Hamilton cycle. -/
theorem theorem_1_1_cycle
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) (hnotpath : ¬ layer.IsNontrivialPathLayer) :
    layer.HasHamiltonCycle :=
  cycleTheorem theorem_1_2_all_dimensions layer hpositive hproper hdimension hnotpath

/-- **Theorem 1.2 at dimension three is UNCONDITIONAL** (no boundary-avoidance hypothesis). -/
theorem theorem_1_2_dimension_three : PlanarCharacterizationStatement :=
  planarCharacterization planarSelection

end BoundedCompositionLayer
end BrualdiInterchange.TraversalT2
