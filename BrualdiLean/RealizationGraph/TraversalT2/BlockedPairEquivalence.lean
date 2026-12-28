/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport

/-!
# Traversal T2: abstract and literal small blocked pairs

This file formalizes the four exceptional rooted graphs of Table 1 and
Definition 2.5 of the paper.  The abstract definition below is generated from
the nine canonical unordered rooted pairs using exactly the symmetries named
there:

* the six displayed-coordinate permutations in `orderedPlanarViews`;
* rank complementation, which reverses a row presentation; and
* translation after restriction to the actual coordinate ranges, implemented
  by the already existing normalized `rowPosition`.

The finite orbit is computed independently of `badStarLiteralRows`.  A single
closed `native_decide` certificate proves that this orbit consists of exactly
the same eighteen oriented rows as the frozen literal table.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-! ## The four exceptional graph objects and their nine roots -/

/-- The four exceptional layer graphs of Table 1. -/
inductive ExceptionalSmallGraph where
  | sideTwoTriangle
  | sideTwoRhombus
  | cornerTruncatedSideThree
  | sideThreeTriangle
deriving DecidableEq, Repr

namespace ExceptionalSmallGraph

/-- The canonical bounded-composition realization specified in Table 1. -/
def layer : ExceptionalSmallGraph → BoundedCompositionLayer
  | .sideTwoTriangle => ⟨[2, 2, 2], 2⟩
  | .sideTwoRhombus => ⟨[2, 2, 4], 4⟩
  | .cornerTruncatedSideThree => ⟨[2, 3, 3], 3⟩
  | .sideThreeTriangle => ⟨[3, 3, 3], 3⟩

/-- The existing literal-template name corresponding to each abstract graph. -/
def template : ExceptionalSmallGraph → SmallFactorTemplate
  | .sideTwoTriangle => .triangle6
  | .sideTwoRhombus => .parallelogram9
  | .cornerTruncatedSideThree => .trapezoid9
  | .sideThreeTriangle => .triangle10

/-- The manuscript's standard, uncomplemented row presentation. -/
def standardProfile : ExceptionalSmallGraph → List Nat
  | .sideTwoTriangle => [3, 2, 1]
  | .sideTwoRhombus => [3, 3, 3]
  | .cornerTruncatedSideThree => [4, 3, 2]
  | .sideThreeTriangle => [4, 3, 2, 1]

/-- The rhombic profile is fixed by rank complementation; the other three
standard presentations have distinct original and reversed orientations. -/
def standardOrientation : ExceptionalSmallGraph → LiteralOrientation
  | .sideTwoRhombus => .palindromic
  | _ => .original

end ExceptionalSmallGraph

/-- The closed four-graph carrier from Table 1. -/
def exceptionalSmallGraphs : List ExceptionalSmallGraph := [
  .sideTwoTriangle,
  .sideTwoRhombus,
  .cornerTruncatedSideThree,
  .sideThreeTriangle
]

/-- An unordered rooted pair on one of the four canonical exceptional layers. -/
structure ExceptionalRootedPair where
  graph : ExceptionalSmallGraph
  first : BoundedCompositionLayer.Vertex
  second : BoundedCompositionLayer.Vertex
deriving DecidableEq, Repr

/-- The complete nine-pair list of Table 1. -/
def exceptionalRootedPairs : List ExceptionalRootedPair := [
  ⟨.sideTwoTriangle, [0, 0, 2], [1, 1, 0]⟩,
  ⟨.sideTwoTriangle, [0, 2, 0], [1, 0, 1]⟩,
  ⟨.sideTwoTriangle, [2, 0, 0], [0, 1, 1]⟩,
  ⟨.sideTwoRhombus, [0, 1, 3], [1, 2, 1]⟩,
  ⟨.sideTwoRhombus, [1, 0, 3], [2, 1, 1]⟩,
  ⟨.cornerTruncatedSideThree, [1, 0, 2], [1, 2, 0]⟩,
  ⟨.sideThreeTriangle, [0, 1, 2], [2, 1, 0]⟩,
  ⟨.sideThreeTriangle, [0, 2, 1], [2, 0, 1]⟩,
  ⟨.sideThreeTriangle, [1, 0, 2], [1, 2, 0]⟩
]

/-! ## Rooted graph isomorphism and the declared finite symmetry group -/

/-- A concrete unordered rooted layer graph. -/
structure RootedLayerGraph where
  layer : BoundedCompositionLayer
  first : BoundedCompositionLayer.Vertex
  second : BoundedCompositionLayer.Vertex

def ExceptionalRootedPair.toRootedLayerGraph
    (root : ExceptionalRootedPair) : RootedLayerGraph where
  layer := root.graph.layer
  first := root.first
  second := root.second

/-- The two rank orientations explicitly identified in the manuscript:
the displayed rank and its global complement. -/
inductive PaperRankOrientation where
  | original
  | complemented
deriving DecidableEq, Repr

/-- The declared finite presentation symmetries: a coordinate permutation
followed, optionally, by global complementation. -/
structure PaperPlanarSymmetry where
  coordinatePermutation : OrderedPlanarView
  rankOrientation : PaperRankOrientation
deriving DecidableEq, Repr

/-- The closed twelve-element symmetry carrier (`S₃ × C₂`). -/
def paperPlanarSymmetries : List PaperPlanarSymmetry :=
  orderedPlanarViews.flatMap fun view =>
    [⟨view, .original⟩, ⟨view, .complemented⟩]

private def rowPositionLexLE (first second : RowPosition) : Bool :=
  decide (first.row < second.row) ||
    (decide (first.row = second.row) && decide (first.column ≤ second.column))

private def orderedPositions (first second : RowPosition) :
    RowPosition × RowPosition :=
  if rowPositionLexLE first second then (first, second) else (second, first)

private def ExceptionalRootedPair.originalRow
    (root : ExceptionalRootedPair) (view : OrderedPlanarView) :
    BadStarLiteralRow :=
  let positions := orderedPositions
    (root.graph.layer.rowPosition view root.first)
    (root.graph.layer.rowPosition view root.second)
  {
    template := root.graph.template
    orientation := root.graph.standardOrientation
    profile := root.graph.layer.rowProfile view
    first := positions.1
    second := positions.2
  }

private def complementRootedRow (row : BadStarLiteralRow) :
    BadStarLiteralRow :=
  let positions := orderedPositions
    (complementPosition row.profile row.first)
    (complementPosition row.profile row.second)
  {
    template := row.template
    orientation := row.orientation.complement
    profile := row.profile.reverse
    first := positions.1
    second := positions.2
  }

/-- Apply one declared symmetry to a canonical rooted pair.  Coordinate
permutation is evaluated first; complementation then reverses that row
presentation exactly as the complement map (2.3) does. -/
def ExceptionalRootedPair.symmetryRow
    (root : ExceptionalRootedPair) (symmetry : PaperPlanarSymmetry) :
    BadStarLiteralRow :=
  let original := root.originalRow symmetry.coordinatePermutation
  match symmetry.rankOrientation with
  | .original => original
  | .complemented => complementRootedRow original

/-- The standard-presentation restriction from Table 1.  Other views
of the same graph (for example, a five-row view of the rhombus) are not new
orbits: a coordinate permutation returns them to this standard presentation. -/
def ExceptionalRootedPair.IsStandardSymmetry
    (root : ExceptionalRootedPair) (symmetry : PaperPlanarSymmetry) : Bool :=
  decide (root.graph.layer.rowProfile symmetry.coordinatePermutation =
    root.graph.standardProfile)

/-- The deduplicated orbit of one abstract rooted pair under precisely the
twelve declared presentation symmetries. -/
def ExceptionalRootedPair.orientedRows
    (root : ExceptionalRootedPair) : List BadStarLiteralRow :=
  (paperPlanarSymmetries.filterMap fun symmetry =>
    if root.IsStandardSymmetry symmetry then
      some (root.symmetryRow symmetry)
    else
      none).eraseDups

/-- The derived oriented-row orbit of all nine abstract rooted pairs.  This
definition does not mention the frozen literal table. -/
def abstractSmallBlockedOrientedRows : List BadStarLiteralRow :=
  (exceptionalRootedPairs.flatMap ExceptionalRootedPair.orientedRows).eraseDups

/-- Executable validation that every displayed canonical root consists of
two distinct, nonadjacent vertices of its declared exceptional graph. -/
def exceptionalRootedPairDataB : Bool :=
  exceptionalRootedPairs.all fun root =>
    decide (root.first ∈ root.graph.layer.vertices) &&
    decide (root.second ∈ root.graph.layer.vertices) &&
    decide (root.first ≠ root.second) &&
    !root.graph.layer.adjacentB root.first root.second

namespace ExceptionalRootedPair

/-- A target rooted pair has the row presentation of one declared symmetry
of a canonical exceptional rooted pair.  `rowPosition` quotients the
translation forced by restriction to the actual coordinate ranges. -/
def IsomorphicUnderPaperSymmetries
    (root : ExceptionalRootedPair) (target : RootedLayerGraph) : Prop :=
  ∃ view : OrderedPlanarView,
    view ∈ orderedPlanarViews ∧
    ∃ oriented : BadStarLiteralRow,
      oriented ∈ root.orientedRows ∧
      target.layer.rowProfile view = oriented.profile ∧
      ((target.layer.rowPosition view target.first = oriented.first ∧
          target.layer.rowPosition view target.second = oriented.second) ∨
        (target.layer.rowPosition view target.first = oriented.second ∧
          target.layer.rowPosition view target.second = oriented.first))

end ExceptionalRootedPair

namespace BoundedCompositionLayer

/-- The paper's abstract small blocked-pair clause: the pair is rooted
isomorphic, under the declared layer-presentation symmetries, to one of the
nine roots on the four exceptional graph objects. -/
def AbstractSmallBlockedPair (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.dimension = 3 ∧
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  left ≠ right ∧
  ¬ layer.Adjacent left right ∧
  ∃ root : ExceptionalRootedPair,
    root ∈ exceptionalRootedPairs ∧
    root.IsomorphicUnderPaperSymmetries ⟨layer, left, right⟩

end BoundedCompositionLayer

/-! ## Closed orbit certificate and equivalence -/

/-- The one executable, closed finite check used by this module. -/
def abstractSmallBlockedOrbitCertificateB : Bool :=
  decide (
    exceptionalSmallGraphs.length = 4 ∧
    paperPlanarSymmetries.Nodup ∧
    paperPlanarSymmetries.length = 12 ∧
    exceptionalRootedPairs.Nodup ∧
    exceptionalRootedPairs.length = 9 ∧
    exceptionalRootedPairDataB = true ∧
    abstractSmallBlockedOrientedRows.Nodup ∧
    abstractSmallBlockedOrientedRows.length = 18 ∧
    abstractSmallBlockedOrientedRows.Perm badStarLiteralRows)

set_option linter.style.nativeDecide false in
/-- One closed finite certificate simultaneously checks:

* there are four canonical exceptional graph objects;
* the declared symmetry carrier has size twelve;
* the canonical rooted-pair list is valid, duplicate-free, and has size nine;
* the derived oriented orbit is duplicate-free and has size eighteen; and
* that orbit is exactly the frozen literal eighteen-row table.
-/
theorem abstractSmallBlockedOrbit_certificate :
    abstractSmallBlockedOrbitCertificateB = true := by
  native_decide

private theorem abstractSmallBlockedOrbit_facts :
    exceptionalSmallGraphs.length = 4 ∧
    paperPlanarSymmetries.Nodup ∧
    paperPlanarSymmetries.length = 12 ∧
    exceptionalRootedPairs.Nodup ∧
    exceptionalRootedPairs.length = 9 ∧
    exceptionalRootedPairDataB = true ∧
    abstractSmallBlockedOrientedRows.Nodup ∧
    abstractSmallBlockedOrientedRows.length = 18 ∧
    abstractSmallBlockedOrientedRows.Perm badStarLiteralRows := by
  simpa only [abstractSmallBlockedOrbitCertificateB, decide_eq_true_eq] using
    abstractSmallBlockedOrbit_certificate

theorem abstractSmallBlocked_oriented_count :
    abstractSmallBlockedOrientedRows.length = 18 := by
  rcases abstractSmallBlockedOrbit_facts with
    ⟨_, _, _, _, _, _, _, hcount, _⟩
  exact hcount

theorem abstractSmallBlocked_rooted_count :
    exceptionalRootedPairs.length = 9 := by
  rcases abstractSmallBlockedOrbit_facts with
    ⟨_, _, _, _, hcount, _⟩
  exact hcount

theorem exceptionalRootedPairs_valid :
    ∀ root : ExceptionalRootedPair,
      root ∈ exceptionalRootedPairs →
      root.graph.layer.IsVertex root.first ∧
      root.graph.layer.IsVertex root.second ∧
      root.first ≠ root.second ∧
      ¬root.graph.layer.Adjacent root.first root.second := by
  intro root hroot
  rcases abstractSmallBlockedOrbit_facts with
    ⟨_, _, _, _, _, hdata, _⟩
  simp only [exceptionalRootedPairDataB, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hdata
  rcases hdata root hroot with ⟨⟨⟨hfirst, hsecond⟩, hne⟩, hnotAdjacent⟩
  refine ⟨hfirst, hsecond, hne, ?_⟩
  intro hadjacent
  have htrue :=
    (BoundedCompositionLayer.adjacentB_eq_true_iff
      root.graph.layer root.first root.second).2 hadjacent
  cases hvalue : root.graph.layer.adjacentB root.first root.second <;>
    simp_all

namespace BoundedCompositionLayer

/-- The literal eighteen-row predicate in `Boundary.lean` is equivalent to
the abstract four-graph/nine-root definition, Definition 2.5. -/
theorem smallFactorStar_iff_abstract
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    layer.SmallFactorStar left right ↔
      layer.AbstractSmallBlockedPair left right := by
  have horbit :
      ∀ row : BadStarLiteralRow,
        row ∈ abstractSmallBlockedOrientedRows ↔ row ∈ badStarLiteralRows :=
    fun row => abstractSmallBlockedOrbit_facts.2.2.2.2.2.2.2.2.mem_iff
  constructor
  · rintro ⟨hdimension, hleft, hright, hne, hadjacent,
      view, hview, literal, hliteral, hmatch⟩
    have habstract : literal ∈ abstractSmallBlockedOrientedRows :=
      (horbit literal).2 hliteral
    simp only [abstractSmallBlockedOrientedRows, List.mem_eraseDups,
      List.mem_flatMap] at habstract
    obtain ⟨root, hroot, hliteralRoot⟩ := habstract
    exact ⟨hdimension, hleft, hright, hne, hadjacent, root, hroot,
      view, hview, literal, hliteralRoot, hmatch⟩
  · rintro ⟨hdimension, hleft, hright, hne, hadjacent,
      root, hroot, view, hview, oriented, horiented, hmatch⟩
    have habstract : oriented ∈ abstractSmallBlockedOrientedRows := by
      simp only [abstractSmallBlockedOrientedRows, List.mem_eraseDups,
        List.mem_flatMap]
      exact ⟨root, hroot, horiented⟩
    exact ⟨hdimension, hleft, hright, hne, hadjacent,
      view, hview, oriented, (horbit oriented).1 habstract, hmatch⟩

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
