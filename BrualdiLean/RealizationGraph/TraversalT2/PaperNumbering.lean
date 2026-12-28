import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleTheorem
import BrualdiLean.RealizationGraph.TraversalT2.ShortSectionSeven
import BrualdiLean.Panconnected.Theorem
import BrualdiLean.Panconnected.Cycles

/-!
# The main theorems of Paper-compositions, under the paper's numbering

The numbered statements use the definitions of `BoundedCompositionLayer`.
The dimension is `layer.dimension`, the order is `layer.vertices.length`, and
`PositiveCapacities` and `ProperRank` express the standing hypotheses.
A Hamilton path is a `HasSpanningPath` witness and a blocked pair satisfies
`BadStar`. A path of length $k$ has $k$ edges and $k+1$ distinct vertices.
The distance `transferDistance u v` counts the balls in excess of $v$ at $u$,
or equivalently $\tfrac12\sum_i |u_i-v_i|$.

| Paper-compositions | Lean proof |
|---|---|
| Theorem 1.1 (three bins) | `threeBin_hamiltonCycle_short` |
| Theorem 1.1 (more bins) | `hasHamiltonCycle_of_hamiltonConnected` applied to Theorem 1.2 |
| Theorem 1.2 (four or more bins) | `pathLengths_iff` and `hamiltonConnected_of_pathLengths` |
| Theorem 1.3 (three bins) | `ThreeBins.theorem_1_3` |
| Theorem 1.4 | `theorem_1_1`, `IsCyclicOrder.rotate` and Corollary 7.11 (`edge_cycles`) |
| Theorem 1.5 (path lengths) | `pathLengths_interval` |
| Lemma 3.2 (extreme rows) | `extremeRow_spanningPath` via `ThreeBins.bot` and `ThreeBins.top` |
| Corollary 3.3 (three-bin cycles) | `threeBin_hamiltonCycle_short` via Lemma 3.2 |
| Theorems 1.2 and 1.3 (endpoints) | `theorem_1_2_and_1_3` via `theorem_1_2_short_of` |
| Corollary 7.1 (row lengths) | `corollary_7_1` via `corollary_2_3_sharp_of` |
| Corollary 7.2 (numerical criterion) | `corollary_7_2` via `corollary_2_4_of` |
| Theorem 7.3 (two-vertex cuts) | `theorem_7_3` via `corollary_4_4_of` |
| Corollary 7.7 (edges on Hamilton cycles) | `corollary_7_7` via `corollary_4_5_of` |

The last five declarations are in `ShortSectionSeven`. Each uses
`planarCharacterization_short`, the negative form of `ThreeBins.theorem_1_3`.
-/

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- **Theorem 1.1 (cycle theorem).** If $d\ge3$ and $s$ is proper, then $\Gamma(a,s)$ has a
Hamilton cycle. With three bins this is Corollary 3.3. With more it closes a Hamilton path of
Theorem 1.2 along an edge (Section 4.4). -/
theorem theorem_1_1 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    layer.HasHamiltonCycle := by
  by_cases hthree : layer.dimension = 3
  · exact threeBin_hamiltonCycle_short layer hpositive hproper hthree
  · exact hasHamiltonCycle_of_hamiltonConnected layer hpositive hproper hdimension
      (hamiltonConnected_of_pathLengths layer hpositive hproper (by omega))

/-- **Theorem 1.2 (four or more bins).** Let $d\ge4$ and let $s$ be proper. Then any two distinct
vertices of $\Gamma(a,s)$ are joined by a path of every length from their distance to $n-1$, where
$n$ is the order of the graph. -/
theorem theorem_1_2 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 4 ≤ layer.dimension)
    {start finish : Vertex} (hstart : layer.IsVertex start) (hfinish : layer.IsVertex finish)
    (hne : start ≠ finish) (k : Nat)
    (hdistance : transferDistance start finish ≤ k) (horder : k + 1 ≤ layer.vertices.length) :
    layer.HasPathOfLength start finish k :=
  (pathLengths_iff layer hpositive hproper hdimension hstart hfinish hne k).mpr
    ⟨hdistance, horder⟩

/-- **Theorem 1.2, last sentence.** In particular $\Gamma(a,s)$ is Hamilton-connected. -/
theorem theorem_1_2_hamiltonConnected (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 4 ≤ layer.dimension) :
    layer.HamiltonConnected :=
  hamiltonConnected_of_pathLengths layer hpositive hproper hdimension

/-- **Theorem 1.3 (three bins).** If $d=3$ and $s$ is proper, then two distinct vertices of
$\Gamma(a,s)$ are the ends of a Hamilton path if and only if they do not form a blocked pair. -/
theorem theorem_1_3 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3)
    (left right : BoundedCompositionLayer.Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) (hne : left ≠ right) :
    layer.HasSpanningPath left right ↔ ¬ layer.BadStar left right :=
  ThreeBins.theorem_1_3 layer hpositive hproper hthree left right hleft hright hne

/-- **Theorem 1.4 (vertex-pancyclicity).** If $d\ge3$ and $s$ is proper, then $\Gamma(a,s)$ is
vertex-pancyclic. Section 7.3 applies Corollary 7.11 to an edge through the prescribed vertex
on the Hamilton cycle of Theorem 1.1. -/
theorem theorem_1_4 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    layer.VertexPancyclic := by
  intro u hu k h3 hk
  obtain ⟨start, finish, order, hedge, ⟨_, _, hhead, hlast, hnodup, hchain, hspan⟩, _⟩ :=
    theorem_1_1 layer hpositive hproper hdimension
  have hcyclic : layer.IsCyclicOrder order := by
    refine ⟨hnodup, (listConsecutive_iff_isChain_t2 _ _).mp hchain, hspan, ?_⟩
    intro first hfirst last hlast'
    simp only [Option.mem_def, hhead, hlast, Option.some.injEq] at hfirst hlast'
    subst first
    subst last
    exact ⟨hedge.2.1, hedge.1, hedge.2.2.symm⟩
  -- Read the cycle starting at u and retain its closing edge vu.
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hspan u).mpr hu)
  have hrot : layer.IsCyclicOrder (u :: (post ++ pre)) :=
    hcyclic.rotate pre (u :: post)
  let v := (u :: (post ++ pre)).getLast (by simp)
  have hv : (u :: (post ++ pre)).getLast? = some v := List.getLast?_eq_some_getLast _
  have hclose : layer.Adjacent v u := hrot.2.2.2 u rfl v hv
  have hpath : layer.HasPathOfLength u v (post ++ pre).length :=
    ⟨_, rfl, hrot.1, rfl, hv, fun w hw => (hrot.2.2.1 w).mp hw,
      (listConsecutive_iff_isChain_t2 _ _).mpr hrot.2.1⟩
  have hperm : (u :: (post ++ pre)).Perm layer.vertices :=
    (List.perm_ext_iff_of_nodup hrot.1 layer.vertices_nodup).mpr hrot.2.2.1
  obtain ⟨l, hlen, hnd, hf, hl, hvertices, hconsec⟩ :=
    layer.edge_cycles hclose hpath h3 (hk.trans_eq hperm.length_eq.symm)
  exact ⟨l, u, v, hlen, hnd, List.mem_of_mem_head? hf, hvertices, hconsec, hf, hl, hclose⟩

/-- **Theorem 1.5 (path lengths).** Let $u$ and $v$ be vertices of a bounded-composition graph, with
any number of bins. If there is a path of length $\ell$ from $u$ to $v$, then there is a path from
$u$ to $v$ of every length from their distance to $\ell$. The printed statement asks that $u$ and
$v$ be distinct; the formal one does not need it. -/
theorem theorem_1_5 (layer : BoundedCompositionLayer) {start finish : Vertex} {l k : Nat}
    (hpath : layer.HasPathOfLength start finish l)
    (hdistance : transferDistance start finish ≤ k) (hk : k ≤ l) :
    layer.HasPathOfLength start finish k :=
  layer.pathLengths_interval hpath hdistance hk

/-- **Lemma 3.2 (extreme rows).** Two distinct vertices of the same extreme row
of a view of a proper three-bin graph are the ends of a Hamilton path. -/
theorem lemma_3_2 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3)
    {u v : Vertex} (hu : layer.IsVertex u) (hv : layer.IsVertex v) (hne : u ≠ v)
    (hrow : ∃ i < layer.dimension, layer.coordinate u i = layer.coordinate v i ∧
      ((∀ w, layer.IsVertex w → layer.coordinate u i ≤ layer.coordinate w i) ∨
       (∀ w, layer.IsVertex w → layer.coordinate w i ≤ layer.coordinate u i))) :
    layer.HasSpanningPath u v :=
  extremeRow_spanningPath layer hpositive hproper hthree hu hv hne hrow

/-- **Corollary 3.3.** Every proper three-bin graph has a Hamilton cycle. -/
theorem corollary_3_3 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3) : layer.HasHamiltonCycle :=
  threeBin_hamiltonCycle_short layer hpositive hproper hthree

/-- The older statement of Theorem 1.1 follows from `theorem_1_1` by forgetting a hypothesis. -/
example (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) (_hnotpath : ¬ layer.IsNontrivialPathLayer) :
    layer.HasHamiltonCycle :=
  theorem_1_1 layer hpositive hproper hdimension

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
