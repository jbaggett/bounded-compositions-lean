/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Bounded-composition layers and cycle towers

This is the foundations layer for Definition 2.1 of
`independent_cycle_attack.md`.  The finite population is represented by the
explicit list `boundedVectors` and the finset `layerVertices`; no `Fintype`
is synthesized for a subtype of functions.  Graphs and selected cycles are
likewise small data-and-predicate records rather than typeclass-driven finite
graphs.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

/-- The total capacity `C = |c|`. -/
def capacity {d : ℕ} (c : Fin d → ℕ) : ℕ :=
  ∑ i, c i

/-- Explicit enumeration of all vectors in the product of chains
`[0,c₀] × ... × [0,c_{d-1}]`. -/
def boundedVectors : (d : ℕ) → (Fin d → ℕ) → List (Fin d → ℕ)
  | 0, _ => [fun i => Fin.elim0 i]
  | d + 1, c =>
      (List.range (c 0 + 1)).flatMap fun z =>
        (boundedVectors d fun i => c i.succ).map (Fin.cons z)

/-- Literal bounded-composition membership predicate.  The paper's lower
bounds are automatic because coordinates are natural numbers. -/
def InLayer {d : ℕ} (c : Fin d → ℕ) (r : ℕ) (x : Fin d → ℕ) : Prop :=
  (∀ i, x i ≤ c i) ∧ ∑ i, x i = r

theorem mem_boundedVectors_iff {d : ℕ} {c x : Fin d → ℕ} :
    x ∈ boundedVectors d c ↔ ∀ i, x i ≤ c i := by
  induction d with
  | zero =>
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        have hx : x = fun i => Fin.elim0 i := by
          funext i
          exact Fin.elim0 i
        simp [boundedVectors, hx]
  | succ d ih =>
      rw [boundedVectors, List.mem_flatMap]
      constructor
      · rintro ⟨z, hz, hx⟩
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using (List.mem_range.mp hz)
        · exact (ih.mp hy) j
      · intro hx
        let z := x 0
        let y : Fin d → ℕ := fun i => x i.succ
        have hz : z ∈ List.range (c 0 + 1) := by
          exact List.mem_range.mpr (Nat.lt_succ_of_le (hx 0))
        refine ⟨z, hz, ?_⟩
        rw [List.mem_map]
        refine ⟨y, ih.mpr (fun i => hx i.succ), ?_⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl

/-- The explicitly enumerated vertex set of `Γ(c,r)`. -/
def layerVertices {d : ℕ} (c : Fin d → ℕ) (r : ℕ) :
    Finset (Fin d → ℕ) :=
  (boundedVectors d c).toFinset.filter fun x => ∑ i, x i = r

@[simp]
theorem mem_layerVertices_iff {d : ℕ} {c x : Fin d → ℕ} {r : ℕ} :
    x ∈ layerVertices c r ↔ InLayer c r x := by
  simp [layerVertices, InLayer, mem_boundedVectors_iff]

/-- A directed unit transfer: `y` is obtained from `x` by moving one unit
from coordinate `j` to the distinct coordinate `i`. -/
def DirectedUnitTransfer {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ y i = x i + 1 ∧ x j = y j + 1 ∧
    ∀ k, k ≠ i → k ≠ j → y k = x k

theorem directedUnitTransfer_symm {d : ℕ} {x y : Fin d → ℕ}
    (h : DirectedUnitTransfer x y) : DirectedUnitTransfer y x := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := h
  refine ⟨j, i, hij.symm, hj, hi, ?_⟩
  intro k hkj hki
  exact (hrest k hki hkj).symm

theorem directedUnitTransfer_irrefl {d : ℕ} (x : Fin d → ℕ) :
    ¬ DirectedUnitTransfer x x := by
  rintro ⟨i, _, _, hi, _, _⟩
  omega

/-- A lightweight listed simple graph.  Only its explicit population and
adjacency relation are stored. -/
structure ListedGraph (V : Type*) [DecidableEq V] where
  vertices : Finset V
  Adj : V → V → Prop
  adj_symm : ∀ {x y}, Adj x y → Adj y x
  loopless : ∀ x, ¬ Adj x x

/-- The bounded-composition unit-transfer graph `Γ(c,r)`. -/
def Gamma {d : ℕ} (c : Fin d → ℕ) (r : ℕ) :
    ListedGraph (Fin d → ℕ) where
  vertices := layerVertices c r
  Adj := DirectedUnitTransfer
  adj_symm := directedUnitTransfer_symm
  loopless := directedUnitTransfer_irrefl

/-- `x` is covered by `y` in the product-of-chains box: exactly one
coordinate increases by one. -/
def LessDot {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  ∃ i, y i = x i + 1 ∧ ∀ j, j ≠ i → y j = x j

/-- An oriented record for an undirected edge of one layer.  `sameEdge`
below quotients away the harmless choice of orientation. -/
structure LayerEdge {d : ℕ} (c : Fin d → ℕ) (r : ℕ) where
  left : Fin d → ℕ
  right : Fin d → ℕ
  left_mem : left ∈ (Gamma c r).vertices
  right_mem : right ∈ (Gamma c r).vertices
  adjacent : (Gamma c r).Adj left right

/-- Equality of the underlying undirected edges. -/
def sameEdge {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e f : LayerEdge c r) : Prop :=
  (e.left = f.left ∧ e.right = f.right) ∨
    (e.left = f.right ∧ e.right = f.left)

/-- Edge compatibility (2.1), allowing either orientation of the upper
edge. -/
def EdgeCompatible {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (f : LayerEdge c (r + 1)) : Prop :=
  (LessDot e.left f.left ∧ LessDot e.right f.right) ∨
    (LessDot e.left f.right ∧ LessDot e.right f.left)

/-- Condition (6.2): an edge lies on a lower or upper box facet. -/
def PerimeterEdge {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) : Prop :=
  ∃ k, (e.left k = 0 ∧ e.right k = 0) ∨
    (e.left k = c k ∧ e.right k = c k)

/-- The lower singleton-ear convention from Definition 2.1(3). -/
def BothCoverZero {d : ℕ} {c : Fin d → ℕ}
    (e : LayerEdge c 1) : Prop :=
  LessDot (fun _ => 0) e.left ∧ LessDot (fun _ => 0) e.right

/-- The upper singleton-ear convention from Definition 2.1(3). -/
def BothCoveredByCapacity {d : ℕ} {c : Fin d → ℕ}
    (e : LayerEdge c (capacity c - 1)) : Prop :=
  LessDot e.left c ∧ LessDot e.right c

/-- Consecutive oriented pairs, closed back to the first entry. -/
def cyclePairsAux {V : Type*} (first previous : V) : List V → List (V × V)
  | [] => [(previous, first)]
  | x :: xs => (previous, x) :: cyclePairsAux first x xs

def cyclePairs {V : Type*} : List V → List (V × V)
  | [] => []
  | x :: xs => cyclePairsAux x x xs

/-- An undirected edge occurs among the consecutive pairs of a selected
cycle list. -/
def EdgeOnCycle {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (cyc : List (Fin d → ℕ)) : Prop :=
  (e.left, e.right) ∈ cyclePairs cyc ∨
    (e.right, e.left) ∈ cyclePairs cyc

/-- A genuine simple spanning cycle: at least three distinct vertices,
exactly the listed graph population, with every consecutive pair adjacent. -/
def IsHamiltonCycle {V : Type*} [DecidableEq V]
    (G : ListedGraph V) (cyc : List V) : Prop :=
  cyc.Nodup ∧ 3 ≤ cyc.length ∧
    (∀ x, x ∈ cyc ↔ x ∈ G.vertices) ∧
    ∀ p, p ∈ cyclePairs cyc → G.Adj p.1 p.2

/-- Proper ranks of a box. -/
def ProperRank {d : ℕ} (c : Fin d → ℕ) :=
  {s : ℕ // 0 < s ∧ s < capacity c}

def bottomRank {d : ℕ} (c : Fin d → ℕ) (hC : 1 < capacity c) : ProperRank c :=
  ⟨1, Nat.zero_lt_one, hC⟩

def topRank {d : ℕ} (c : Fin d → ℕ) (hC : 1 < capacity c) : ProperRank c :=
  ⟨capacity c - 1, by omega, by omega⟩

/-- Definition 2.1.  It stores a simultaneous cycle at every proper rank,
compatible ports across consecutive ranks, both singleton ears, and the
explicit requirement that the two ports at a rank are different undirected
edges. -/
structure CycleTower {d : ℕ} (c : Fin d → ℕ) where
  positive : ∀ i, 0 < c i
  capacity_nontrivial : 1 < capacity c
  cycle : ProperRank c → List (Fin d → ℕ)
  cycle_hamilton : ∀ s, IsHamiltonCycle (Gamma c s.1) (cycle s)
  lowerPort : (s : ProperRank c) → LayerEdge c s.1
  upperPort : (s : ProperRank c) → LayerEdge c s.1
  lower_on_cycle : ∀ s, EdgeOnCycle (lowerPort s) (cycle s)
  upper_on_cycle : ∀ s, EdgeOnCycle (upperPort s) (cycle s)
  ports_distinct : ∀ s, ¬ sameEdge (lowerPort s) (upperPort s)
  compatible : ∀ (s : ProperRank c) (hs : s.1 + 1 < capacity c),
    EdgeCompatible (upperPort s)
      (lowerPort ⟨s.1 + 1, Nat.zero_lt_succ s.1, hs⟩)
  bottom_singleton : BothCoverZero (lowerPort (bottomRank c capacity_nontrivial))
  top_singleton : BothCoveredByCapacity (upperPort (topRank c capacity_nontrivial))

/-- A `k`-buffered tower, including the lead-verified clause that buffers
are mutually distinct and distinct from both ports at the same rank. -/
structure BufferedCycleTower {d : ℕ} (c : Fin d → ℕ) (k : ℕ)
    extends CycleTower c where
  buffer : (s : ProperRank c) → Fin k → LayerEdge c s.1
  buffer_on_cycle : ∀ s i, EdgeOnCycle (buffer s i) (toCycleTower.cycle s)
  buffers_mutually_distinct : ∀ s {i j}, i ≠ j →
    ¬ sameEdge (buffer s i) (buffer s j)
  buffer_ne_lower : ∀ s i, ¬ sameEdge (buffer s i) (toCycleTower.lowerPort s)
  buffer_ne_upper : ∀ s i, ¬ sameEdge (buffer s i) (toCycleTower.upperPort s)

/-- Coordinates left after deleting zero-capacity coordinates. -/
def positiveCoordinates {d : ℕ} (c : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < c i

/-- Dimension after zero-capacity coordinates are deleted. -/
def effectiveDimension {d : ℕ} (c : Fin d → ℕ) : ℕ :=
  (positiveCoordinates c).card

/-- The exact non-path population: effective dimension at least three and
a proper, non-sentinel layer. -/
def NonPathPopulation {d : ℕ} (c : Fin d → ℕ) (r : ℕ) : Prop :=
  3 ≤ effectiveDimension c ∧ 0 < r ∧ r < capacity c

/-- Append a final coordinate of capacity `A`. -/
def appendCapacity {d : ℕ} (c : Fin d → ℕ) (A : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc c A

/-- Foundations-level existence of an honest selected Hamilton cycle. -/
def HasHamiltonCycle {d : ℕ} (c : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ cyc, IsHamiltonCycle (Gamma c r) cyc

/-! ## Three-coordinate row data

The strip proof keeps the coordinate labels explicit.  A `RowFrame` records
the row coordinate, the within-row coordinate, and the remaining coordinate,
without installing any permutation or finite-type instances. -/

/-- An ordering `(i,j,k)` of the three coordinate labels. -/
structure RowFrame where
  rowCoord : Fin 3
  horizontalCoord : Fin 3
  remainingCoord : Fin 3
  row_ne_horizontal : rowCoord ≠ horizontalCoord
  row_ne_remaining : rowCoord ≠ remainingCoord
  horizontal_ne_remaining : horizontalCoord ≠ remainingCoord

/-- The point with framed coordinates `(t,y,z)`. -/
def rowPoint (F : RowFrame) (t y z : ℕ) : Fin 3 → ℕ :=
  Pi.single F.rowCoord t + Pi.single F.horizontalCoord y +
    Pi.single F.remainingCoord z

/-- The lower endpoint `ℓ_t = max(0,s-t-a_k)`, written with truncated
natural subtraction. -/
def rowLower (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) : ℕ :=
  s - t - a F.remainingCoord

/-- The upper endpoint `u_t = min(a_j,s-t)`. -/
def rowUpper (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) : ℕ :=
  min (a F.horizontalCoord) (s - t)

/-- First possible value of the row coordinate. -/
def rowFirst (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) : ℕ :=
  s - (a F.horizontalCoord + a F.remainingCoord)

/-- Last possible value of the row coordinate. -/
def rowLast (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) : ℕ :=
  min (a F.rowCoord) s

/-- Membership in the integer interval `[ℓ_t,u_t]`. -/
def InRowInterval (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame)
    (t y : ℕ) : Prop :=
  rowLower a s F t ≤ y ∧ y ≤ rowUpper a s F t

/-- The explicitly listed `y`-coordinates in row `t`. -/
def rowValues (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) : List ℕ :=
  if t ≤ a F.rowCoord ∧ t ≤ s then
    List.range' (rowLower a s F t)
      (rowUpper a s F t + 1 - rowLower a s F t)
  else []

/-- The explicit vertex list of row `t`, in increasing `y` order. -/
def rowVertices (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  (rowValues a s F t).map fun y => rowPoint F t y (s - t - y)

/-- A row is nonempty exactly when its explicit interval is nonempty and
its fixed coordinate respects its capacity. -/
def NonemptyRow (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) : Prop :=
  t ≤ a F.rowCoord ∧ t ≤ s ∧ rowLower a s F t ≤ rowUpper a s F t

/-- The listed graph induced by a supplied finite vertex set. -/
def inducedListedGraph {V : Type*} [DecidableEq V] (G : ListedGraph V)
    (S : Finset V) : ListedGraph V where
  vertices := S
  Adj := G.Adj
  adj_symm := G.adj_symm
  loopless := G.loopless

#print axioms mem_boundedVectors_iff
#print axioms mem_layerVertices_iff
#print axioms directedUnitTransfer_symm
#print axioms directedUnitTransfer_irrefl
#print axioms Gamma
#print axioms LessDot
#print axioms EdgeCompatible
#print axioms PerimeterEdge
#print axioms BothCoverZero
#print axioms BothCoveredByCapacity
#print axioms cyclePairs
#print axioms EdgeOnCycle
#print axioms IsHamiltonCycle
#print axioms CycleTower
#print axioms BufferedCycleTower
#print axioms NonPathPopulation
#print axioms HasHamiltonCycle
#print axioms RowFrame
#print axioms rowPoint
#print axioms rowLower
#print axioms rowUpper
#print axioms rowFirst
#print axioms rowLast
#print axioms InRowInterval
#print axioms rowValues
#print axioms rowVertices
#print axioms NonemptyRow
#print axioms inducedListedGraph

end Brualdi.RealizationGraph.CycleTheorem
