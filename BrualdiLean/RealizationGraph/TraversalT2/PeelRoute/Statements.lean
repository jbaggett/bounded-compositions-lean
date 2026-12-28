/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton
import BrualdiLean.RealizationGraph.TraversalT2.PlanarProperCut
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorReflection
import Mathlib.Tactic

/-!
# Section 6 of the paper, by cutting and peeling: the statements

The paper proves Theorem 1.3 (three bins) by strong induction on the order of
the graph. A pair is handled by a cut between distant terminals (Lemma 6.3), by peeling two rows
at an end of a view (Lemma 6.5), or, when neither applies, by the finite computation of Lemma 6.7
on graphs whose capacities are at most six (Proposition 6.6).

This file states each of those results as a `Prop`, in the vocabulary of `Boundary.lean`, before
any of them is proved. The proofs live in sibling modules. `Assembly.lean` derives the
characterization from seven of these statements alone. The others (Lemmas 6.2, 6.4 and 6.5 (ii),
`RailStatement`, `ExceptionalShapeStatement`) are what the proofs of those seven use.

## Dictionary

| paper | here |
|---|---|
| `G = Γ(a,s)`, a proper three-bin graph | `layer` with `ProperThreeBin layer` |
| coordinate `x_i` of a vertex `z` | `layer.coordinate z i` |
| row extrema `t₀`, `t₁` of (2.4), row coordinate `i` | `layer.t0 i`, `layer.t1 i` |
| cut `(i,c)` | `cut : LayerCut layer` |
| halves `H⁻`, `H⁺` of (6.1), (6.2) | `cut.lowerLayer`, `cut.upperLayer` |
| a vertex of `H⁺`, after subtracting `c+1` from `x_i` | `cut.translateUpper z` |
| proper cut, condition (6.3) | `ProperCut cut` |
| admissible crossing edge `pp'` | `Admissible cut u v p p'` |
| blocked pair | `BadStar` (corridor pair or exceptional pair) |
| exceptional pair | `SmallFactorStar` |
| isomorphic to an exceptional graph | `HasExceptionalPair` |
| peeling the two highest rows, (6.5) | `TopPeel cut u v`, then `H = cut.lowerLayer` |
| peeling the two lowest rows | `BottomPeel cut u v`, then `H = cut.upperLayer` (translated) |
| Hamilton path from `u` to `v` | `HasSpanningPath u v` |

## Differences from the printed text

* **Lemma 6.7** is printed for every unblocked pair of every small graph. The induction uses it
  only for pairs that also satisfy the hypotheses of Proposition 6.6, and
  `SmallGraphsReachedStatement` is that restricted form: 1,000 of the 13,308 representative pairs.
  The printed form is stated as `SmallGraphsStatement`, which implies the restricted one
  (`smallGraphsReached_of_smallGraphs`). It is proved in `Final.lean` (`smallGraphs`) as a
  consequence of Theorem 1.3, so it comes after Theorem 1.3 here rather than before it.
* **"Isomorphic to an exceptional graph"** is `HasExceptionalPair`: the graph has an exceptional
  pair. The two agree (Definition 2.5); where the proofs need the shape of an exceptional graph they
  use `ExceptionalShapeStatement`.
* **The bottom peel** is stated directly, as the upper half of the cut at `t₀ + 1` written after
  subtracting `t₀ + 2` from `x_i`, rather than through the complement map as in the paper.
* **Lemma 6.2** is stated for one terminal at a time; the other terminal plays no part.
* **Statements the paper does not number**: `PeelSetupStatement` (the paragraph before Lemma 6.4),
  `RailStatement` (Lemma 6.1 (ii)), `ExceptionalShapeStatement` (Lemma 2.8, as used in the proofs of
  Lemma 6.5 (ii) and Proposition 6.6), `NormalizationStatement` and `TrimmedExtremaStatement`
  (active normalization, Section 2).
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer (Vertex)

/-! ## Vocabulary -/

/-- Condition (6.3): a cut is *proper* when `t₀ < c` and `c + 1 < t₁` in the view whose row
coordinate is the cut coordinate. By Lemma 6.1 (`halfStructure`), these are exactly the cuts whose
two halves are proper three-bin graphs. -/
def ProperCut {layer : BoundedCompositionLayer} (cut : LayerCut layer) : Prop :=
  layer.t0 cut.coordinate < cut.cut ∧ cut.cut + 1 < layer.t1 cut.coordinate

/-- A graph *isomorphic to an exceptional graph* (Definition 2.5), in the form used here: it has an
exceptional pair. Every exceptional graph has one (Table 1), and a pair is exceptional only in a
graph isomorphic to an exceptional graph, so the two readings agree. -/
def HasExceptionalPair (layer : BoundedCompositionLayer) : Prop :=
  ∃ left right : Vertex, layer.SmallFactorStar left right

/-- Rule 2 of Definition 2.10: for a cut with `u` in the lower half and `v` in the upper half,
the crossing edge `p q` is *admissible*: `p` is not rejected by `u` (it is not `u`, and `{u,p}` is
not blocked in `H⁻`), and `q` is not rejected by `v` (likewise in `H⁺`, whose vertices are written
after subtracting `c+1` from `x_i`, as in (6.2)). -/
def Admissible {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v p q : Vertex) : Prop :=
  cut.CrossingEdge p q ∧
  p ≠ u ∧ ¬ cut.lowerLayer.BadStar u p ∧
  cut.translateUpper q ≠ cut.translateUpper v ∧
  ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v)

/-- The hypotheses of Lemma 6.3 (i), (ii) or (iii) at the cut `cut`, with the pair named so that
`u_i < v_i`, where `i` is the cut coordinate:
* (i) `v_i - u_i ≥ 7` and `c = u_i + 3`;
* (ii) `v_i - u_i ≥ 3`, `u_i > t₀`, `c = u_i`, and either `v_i - u_i ≥ 4` or the upper half is
  not isomorphic to an exceptional graph;
* (iii) `v_i - u_i ≥ 3`, `v_i < t₁`, `c = v_i - 1`, and either `v_i - u_i ≥ 4` or the lower half
  is not isomorphic to an exceptional graph. -/
def DistantCase {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) : Prop :=
  layer.coordinate u cut.coordinate + 3 ≤ layer.coordinate v cut.coordinate ∧
  ((cut.cut = layer.coordinate u cut.coordinate + 3 ∧
      layer.coordinate u cut.coordinate + 7 ≤ layer.coordinate v cut.coordinate) ∨
    (cut.cut = layer.coordinate u cut.coordinate ∧
      layer.t0 cut.coordinate < layer.coordinate u cut.coordinate ∧
      (layer.coordinate u cut.coordinate + 4 ≤ layer.coordinate v cut.coordinate ∨
        ¬ HasExceptionalPair cut.upperLayer)) ∨
    (cut.cut + 1 = layer.coordinate v cut.coordinate ∧
      layer.coordinate v cut.coordinate < layer.t1 cut.coordinate ∧
      (layer.coordinate u cut.coordinate + 4 ≤ layer.coordinate v cut.coordinate ∨
        ¬ HasExceptionalPair cut.lowerLayer)))

/-- Some coordinate satisfies the hypotheses of Lemma 6.3 (i), (ii) or (iii), with the pair named
in either order. -/
def CutStepAvailable (layer : BoundedCompositionLayer) (u v : Vertex) : Prop :=
  ∃ cut : LayerCut layer, DistantCase cut u v ∨ DistantCase cut v u

/-- Condition (6.5) at the top end of the view with row coordinate `i`: `t₁ ≥ max(u_i,v_i) + 3`,
and the cut sits at `c = t₁ - 2`. Its lower half is the graph `H` that peeling the rows
`R_{c+1}` and `R_{t₁}` leaves. -/
def TopPeel {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) : Prop :=
  cut.cut + 2 = layer.t1 cut.coordinate ∧
  layer.coordinate u cut.coordinate + 3 ≤ layer.t1 cut.coordinate ∧
  layer.coordinate v cut.coordinate + 3 ≤ layer.t1 cut.coordinate

/-- The bottom end: `t₀ ≤ min(u_i,v_i) - 3`, and the cut sits at `c = t₀ + 1`. Its upper half,
written after subtracting `t₀ + 2` from `x_i`, is the graph that peeling the rows `R_{t₀}` and
`R_{t₀+1}` leaves. -/
def BottomPeel {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) : Prop :=
  cut.cut = layer.t0 cut.coordinate + 1 ∧
  layer.t0 cut.coordinate + 3 ≤ layer.coordinate u cut.coordinate ∧
  layer.t0 cut.coordinate + 3 ≤ layer.coordinate v cut.coordinate

/-- Some peeling, at either end of some view, leaves `{u,v}` unblocked. -/
def PeelStepAvailable (layer : BoundedCompositionLayer) (u v : Vertex) : Prop :=
  ∃ cut : LayerCut layer,
    (TopPeel cut u v ∧ ¬ cut.lowerLayer.BadStar u v) ∨
    (BottomPeel cut u v ∧
      ¬ cut.upperLayer.BadStar (cut.translateUpper u) (cut.translateUpper v))

/-- The path `order` contains the edge `xy`, in either direction. -/
def UsesEdge (order : List Vertex) (x y : Vertex) : Prop :=
  ∃ before after : List Vertex,
    order = before ++ x :: y :: after ∨ order = before ++ y :: x :: after

/-- A proper three-bin graph: three positive capacities and a proper sum. -/
def ProperThreeBin (layer : BoundedCompositionLayer) : Prop :=
  layer.PositiveCapacities ∧ layer.ProperRank ∧ layer.dimension = 3

/-! ## Lemma 6.2 (rejection and row distance) -/

/-- **Lemma 6.2**, for the terminal `u` of the lower half of a proper cut and a vertex `p` of its
interface row `x_i = c`.
(i) If `u` lies on the interface row, it rejects only itself.
(ii) If the row distance `c - u_i` is at least two, `u` rejects nothing, unless the row distance
is exactly two and `H⁻` is isomorphic to an exceptional graph. -/
def RejectionLowerStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u p : Vertex),
    ProperThreeBin layer →
    ProperCut cut →
    cut.OnLowerSide u →
    layer.IsVertex p →
    layer.coordinate p cut.coordinate = cut.cut →
    (layer.coordinate u cut.coordinate = cut.cut →
        p ≠ u → ¬ cut.lowerLayer.BadStar u p) ∧
    (layer.coordinate u cut.coordinate + 2 ≤ cut.cut →
        ¬ cut.lowerLayer.BadStar u p ∨
          (layer.coordinate u cut.coordinate + 2 = cut.cut ∧
            HasExceptionalPair cut.lowerLayer))

/-- **Lemma 6.2**, for the terminal `v` of the upper half and a vertex `q` of its interface row
`x_i = c + 1`. The row distance of `v` is `v_i - c - 1`. -/
def RejectionUpperStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (v q : Vertex),
    ProperThreeBin layer →
    ProperCut cut →
    cut.OnUpperSide v →
    layer.IsVertex q →
    layer.coordinate q cut.coordinate = cut.cut + 1 →
    (layer.coordinate v cut.coordinate = cut.cut + 1 →
        q ≠ v →
        ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v)) ∧
    (cut.cut + 3 ≤ layer.coordinate v cut.coordinate →
        ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v) ∨
          (cut.cut + 3 = layer.coordinate v cut.coordinate ∧
            HasExceptionalPair cut.upperLayer))

/-! ## Two facts the proofs use -/

/-- The rail of a proper cut (Section 6.1). Its two interface rows are internal rows of the graph,
so each has at least two vertices (R3); the rail then has at least three crossing edges, and a
vertex is an end of at most two of them. Hence for every vertex `z` some crossing edge has lower
end different from `z`, and some crossing edge has upper end different from `z`. -/
def RailStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (z : Vertex),
    ProperThreeBin layer →
    ProperCut cut →
    (∃ p q : Vertex, cut.CrossingEdge p q ∧ p ≠ z) ∧
    (∃ p q : Vertex, cut.CrossingEdge p q ∧ q ≠ z)

/-- The thirteen exceptional presentations of Lemma 2.8 (i), as the proofs of Lemma 6.5 (ii) and
Proposition 6.6 use them: in a proper three-bin graph with an exceptional pair, every coordinate
takes at most five values; and a coordinate takes five values only in the orderings of
`(2,2,4)` with `s = 4`, where its first and last rows are single vertices. -/
def ExceptionalShapeStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ProperThreeBin layer →
    HasExceptionalPair layer →
    ∀ i : Nat, i < 3 →
      layer.t1 i ≤ layer.t0 i + 4 ∧
      (layer.t1 i = layer.t0 i + 4 →
        ∀ x y : Vertex, layer.IsVertex x → layer.IsVertex y →
          ((layer.coordinate x i = layer.t0 i ∧ layer.coordinate y i = layer.t0 i) ∨
            (layer.coordinate x i = layer.t1 i ∧ layer.coordinate y i = layer.t1 i)) →
          x = y)

/-! ## Lemma 6.3 (distant terminals) -/

/-- **Lemma 6.3**: when the hypotheses of (i), (ii) or (iii) hold at a cut, with `u_i < v_i`, the
cut is proper, separates `u` from `v`, and has an admissible crossing edge. -/
def DistantTerminalsStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex),
    ProperThreeBin layer →
    layer.IsVertex u →
    layer.IsVertex v →
    DistantCase cut u v →
    ProperCut cut ∧ cut.Separates u v ∧ ∃ p q : Vertex, Admissible cut u v p q

/-! ## Section 6.3 (peeling two rows) -/

/-- The paragraph before Lemma 6.4: under (6.5), the graph `H` left by peeling is a proper three-bin
graph of smaller order that contains `u` and `v`. The bottom version is stated in the translated
coordinates of the upper half. -/
def PeelSetupStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex),
    ProperThreeBin layer →
    layer.IsVertex u →
    layer.IsVertex v →
    u ≠ v →
    (TopPeel cut u v →
      ProperThreeBin cut.lowerLayer ∧
      cut.lowerLayer.vertices.length < layer.vertices.length ∧
      cut.lowerLayer.IsVertex u ∧ cut.lowerLayer.IsVertex v) ∧
    (BottomPeel cut u v →
      ProperThreeBin cut.upperLayer ∧
      cut.upperLayer.vertices.length < layer.vertices.length ∧
      cut.upperLayer.IsVertex (cut.translateUpper u) ∧
      cut.upperLayer.IsVertex (cut.translateUpper v) ∧
      cut.translateUpper u ≠ cut.translateUpper v)

/-- **Lemma 6.4 (rerouting)**: if the last row `R` of a proper three-bin graph in the view with row
coordinate `i` has at least two vertices, a Hamilton path whose ends are not in `R` can be replaced
by one with the same ends that contains an edge of `R`. -/
def ReroutingStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (i : Nat) (u v : Vertex) (order : List Vertex),
    ProperThreeBin layer →
    i < 3 →
    (∃ x y : Vertex, layer.IsVertex x ∧ layer.IsVertex y ∧ x ≠ y ∧
      layer.coordinate x i = layer.t1 i ∧ layer.coordinate y i = layer.t1 i) →
    layer.SpanningPathOrder u v order →
    layer.coordinate u i ≠ layer.t1 i →
    layer.coordinate v i ≠ layer.t1 i →
    ∃ (order' : List Vertex) (x y : Vertex),
      layer.SpanningPathOrder u v order' ∧
      layer.coordinate x i = layer.t1 i ∧
      layer.coordinate y i = layer.t1 i ∧
      layer.Adjacent x y ∧
      UsesEdge order' x y

/-- **Lemma 6.5 (i)**: a Hamilton path of the peeled graph `H` from `u` to `v` extends to one of
`G`, at either end of the view. -/
def PeelLiftStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex),
    ProperThreeBin layer →
    layer.IsVertex u →
    layer.IsVertex v →
    (TopPeel cut u v →
      cut.lowerLayer.HasSpanningPath u v → layer.HasSpanningPath u v) ∧
    (BottomPeel cut u v →
      cut.upperLayer.HasSpanningPath (cut.translateUpper u) (cut.translateUpper v) →
      layer.HasSpanningPath u v)

/-- **Lemma 6.5 (ii)**: if `{u,v}` is not blocked in `G` but is blocked in the peeled graph `H`,
then `H` is isomorphic to an exceptional graph and `t₁ - t₀ ≤ 6`. -/
def PeelBlockedStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex),
    ProperThreeBin layer →
    layer.IsVertex u →
    layer.IsVertex v →
    u ≠ v →
    ¬ layer.BadStar u v →
    (TopPeel cut u v →
      cut.lowerLayer.BadStar u v →
      HasExceptionalPair cut.lowerLayer ∧
        layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6) ∧
    (BottomPeel cut u v →
      cut.upperLayer.BadStar (cut.translateUpper u) (cut.translateUpper v) →
      HasExceptionalPair cut.upperLayer ∧
        layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6)

/-! ## Section 6.4 (small graphs) -/

/-- **Proposition 6.6 (irreducible pairs)**: if `{u,v}` is not blocked, no coordinate satisfies
the hypotheses of Lemma 6.3, and no peeling leaves `{u,v}` unblocked, then `t₁ - t₀ ≤ 6` in every
view. -/
def NeitherAppliesStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (u v : Vertex),
    ProperThreeBin layer →
    layer.IsVertex u →
    layer.IsVertex v →
    u ≠ v →
    ¬ layer.BadStar u v →
    ¬ CutStepAvailable layer u v →
    ¬ PeelStepAvailable layer u v →
    ∀ i : Nat, i < 3 → layer.t1 i ≤ layer.t0 i + 6

/-- **Lemma 6.7 (small graphs)**, as printed: in an actively normalized proper three-bin graph whose
capacities are at most six, every unblocked pair of distinct vertices is joined by a Hamilton path.
Not used by the induction; see `SmallGraphsReachedStatement`. Proved from Theorem 1.3 as
`smallGraphs` in `Final.lean`. -/
def SmallGraphsStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (u v : Vertex),
    layer.IsActivelyTrimmed →
    ProperThreeBin layer →
    (∀ i : Nat, i < 3 → layer.capacity i ≤ 6) →
    layer.IsVertex u →
    layer.IsVertex v →
    u ≠ v →
    ¬ layer.BadStar u v →
    layer.HasSpanningPath u v

/-- **Lemma 6.7, as the induction uses it**: the same conclusion for the pairs that also satisfy
the hypotheses of Proposition 6.6. -/
def SmallGraphsReachedStatement : Prop :=
  ∀ (layer : BoundedCompositionLayer) (u v : Vertex),
    layer.IsActivelyTrimmed →
    ProperThreeBin layer →
    (∀ i : Nat, i < 3 → layer.capacity i ≤ 6) →
    layer.IsVertex u →
    layer.IsVertex v →
    u ≠ v →
    ¬ layer.BadStar u v →
    ¬ CutStepAvailable layer u v →
    ¬ PeelStepAvailable layer u v →
    layer.HasSpanningPath u v

theorem smallGraphsReached_of_smallGraphs (h : SmallGraphsStatement) :
    SmallGraphsReachedStatement := by
  intro layer u v htrim hthree hcap hu hv hne hbad _ _
  exact h layer u v htrim hthree hcap hu hv hne hbad

/-! ## Active normalization -/

/-- Active normalization (Section 2) is a standard isomorphism, so the induction may assume the
graph actively normalized: the normalized graph is a proper three-bin graph of the same order, and
the normalized words of `u` and `v` are distinct vertices of it, blocked exactly when `{u,v}` is,
and joined by a Hamilton path only if `u` and `v` are. -/
def NormalizationStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ProperThreeBin layer →
    layer.normalizePlanar.IsActivelyTrimmed ∧
    ProperThreeBin layer.normalizePlanar ∧
    layer.normalizePlanar.vertices.length = layer.vertices.length ∧
    ∀ u v : Vertex,
      layer.IsVertex u →
      layer.IsVertex v →
      u ≠ v →
      layer.normalizePlanar.IsVertex (layer.normalizePlanarWord u) ∧
      layer.normalizePlanar.IsVertex (layer.normalizePlanarWord v) ∧
      layer.normalizePlanarWord u ≠ layer.normalizePlanarWord v ∧
      (layer.normalizePlanar.BadStar (layer.normalizePlanarWord u)
          (layer.normalizePlanarWord v) ↔ layer.BadStar u v) ∧
      (layer.normalizePlanar.HasSpanningPath (layer.normalizePlanarWord u)
          (layer.normalizePlanarWord v) → layer.HasSpanningPath u v)

/-- In an actively normalized graph the row extrema of each coordinate are `0` and its
capacity. -/
def TrimmedExtremaStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    layer.IsActivelyTrimmed →
    ProperThreeBin layer →
    ∀ i : Nat, i < 3 → layer.t0 i = 0 ∧ layer.t1 i = layer.capacity i

end PeelRoute

end BrualdiInterchange.TraversalT2
