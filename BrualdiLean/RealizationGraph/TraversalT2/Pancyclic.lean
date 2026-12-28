/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PancyclicHigher
import BrualdiLean.RealizationGraph.TraversalT2.PancyclicPlanar

/-! # Pancyclicity of bounded-composition layers

Every positive proper bounded-composition layer of dimension at least three
has a cycle of every length from three to its number of vertices.  The
three-bin case is `pancyclic_planar`; the step to four or more bins is
`pancyclic_of_planar`.  Both rest on Theorems 1.2 and 1.3 only.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- **Theorem P (pancyclicity).** -/
theorem pancyclic (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.Pancyclic :=
  pancyclic_of_planar pancyclic_planar layer hpositive hproper hdimension

/-- Sanity: the longest cycle supplied by pancyclicity is a Hamilton cycle
in the existing sense. -/
theorem hasHamiltonCycle_of_pancyclic (layer : BoundedCompositionLayer)
    (hpancyclic : layer.Pancyclic) (hthree : 3 ≤ layer.vertices.length) :
    layer.HasHamiltonCycle :=
  hpancyclic.hasHamiltonCycle hthree

/-- Pancyclicity recovers the cycle theorem, with no non-path hypothesis. -/
theorem hasHamiltonCycle_of_positive_proper (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) : layer.HasHamiltonCycle :=
  (pancyclic layer hpositive hproper hdimension).hasHamiltonCycle
    (vertices_length_at_least_three layer hpositive hproper hdimension)

/-! Non-vacuity: the hypotheses hold at `Γ((1,1,1,1),2)`, the octahedron,
which therefore has cycles of lengths three through six. -/

example :
    ({ capacities := [1, 1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).Pancyclic := by
  apply pancyclic
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide

example :
    ({ capacities := [1, 1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).HasCycleOfLength 5 := by
  have hlength :
      ({ capacities := [1, 1, 1, 1], rank := 2 } :
        BoundedCompositionLayer).vertices.length = 6 := by
    decide
  refine pancyclic _ ?_ ?_ ?_ 5 (by omega) (by rw [hlength]; omega)
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
