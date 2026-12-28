import BrualdiLean.RealizationGraph.TraversalT2.ShortThreeBins
import BrualdiLean.RealizationGraph.TraversalT2.NumericalCriterion

/-!
# Consequences of the three-bin theorem for Paper-compositions

The proofs below use the row proof of Theorem 1.3 through `planarCharacterization_short`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- **Theorems 1.2 and 1.3 (Hamilton path endpoints).** Let $d\ge3$ and let $s$ be proper.
Two distinct vertices fail to be the ends of a Hamilton path if and only if $d = 3$ and
they form a blocked pair. -/
theorem theorem_1_2_and_1_3 : UnifiedCharacterizationStatement :=
  theorem_1_2_short_of planarCharacterization_short

/-- **Corollary 7.1 (row lengths).** A proper three-bin graph is Hamilton-connected
if and only if no view has an internal row of length two. -/
theorem corollary_7_1 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔ layer.NoInternalTwoRow :=
  corollary_2_3_sharp_of planarCharacterization_short layer hpositive hproper hdimension

/-- **Corollary 7.2 (numerical criterion).** Put $m=\min(s,A-s)$. A proper three-bin graph
is Hamilton-connected if and only if $m=1$ or $m>\max(a_1,a_2,a_3)$. -/
theorem corollary_7_2
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔
      let m := min layer.rank (layer.totalCapacity - layer.rank)
      m = 1 ∨
        (layer.capacity 0 < m ∧
          layer.capacity 1 < m ∧ layer.capacity 2 < m) :=
  corollary_2_4_of planarCharacterization_short layer hpositive hproper hdimension

/-- **Theorem 7.3 (pairs that disconnect the graph).** Let $d\ge3$ and let $s$ be proper.
Then $\Gamma(a,s)$ is Hamilton-connected if and only if no two vertices disconnect it. -/
theorem theorem_7_3 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    layer.HamiltonConnected ↔
      ∀ left right : Vertex, layer.IsVertex left → layer.IsVertex right → left ≠ right →
        ¬ layer.TwoVertexCut left right :=
  corollary_4_4_of planarCharacterization_short layer hpositive hproper hdimension

/-- **Corollary 7.7 (edges on Hamilton cycles).** Let $d\ge3$ and let $s$ be proper.
An edge of $\Gamma(a,s)$ lies on a Hamilton cycle if and only if its ends do not form
a corridor pair. -/
theorem corollary_7_7
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (left right : Vertex)
    (hadjacent : layer.Adjacent left right) :
    layer.HasHamiltonCycleThroughEdge left right ↔
      ¬ layer.Corridor left right :=
  corollary_4_5_of planarCharacterization_short
    layer hpositive hproper hdimension left right hadjacent

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
