/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import Mathlib.Tactic

/-! # Traversal T2: a three-coordinate arithmetic chart

This file is proof-side infrastructure.  It opens a positive three-dimensional
layer and two of its vertices into named natural-number coordinates once, and
provides simp normal forms for the planar geometry in all six views.

It also reflects `SmallFactorStar` into a finite Boolean search.  The search is
over the six displayed views and the frozen eighteen-row literal table, so its
closed instances can be discharged by kernel `decide`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The arithmetic data obtained by opening a positive three-dimensional
layer and two vertices.  This is deliberately a proof-side existential bundle:
it does not change any public traversal statement. -/
def PlanarChart (layer : BoundedCompositionLayer)
    (source target : Vertex) : Prop :=
  ∃ a b c x y z u v w : Nat,
    layer.capacities = [a, b, c] ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧
    source = [x, y, z] ∧ x ≤ a ∧ y ≤ b ∧ z ≤ c ∧
    x + y + z = layer.rank ∧
    target = [u, v, w] ∧ u ≤ a ∧ v ≤ b ∧ w ≤ c ∧
    u + v + w = layer.rank

/-- Open a layer and two vertices into one reusable arithmetic chart. -/
theorem planarChart (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    PlanarChart layer source target := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer source a b c
      hcapacities).1 hsource with
    ⟨x, hx, y, hy, z, hz, hsourceEq, hsourceSum⟩
  rcases (isVertex_iff_of_three_capacities layer target a b c
      hcapacities).1 htarget with
    ⟨u, hu, v, hv, w, hw, htargetEq, htargetSum⟩
  have ha : 0 < a := by
    have := hpositive ⟨0, by simp [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  have hb : 0 < b := by
    have := hpositive ⟨1, by simp [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  have hc : 0 < c := by
    have := hpositive ⟨2, by simp [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  exact ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
    hsourceEq, hx, hy, hz, hsourceSum, htargetEq, hu, hv, hw, htargetSum⟩

/-! ## Coordinate normal forms -/

@[simp] theorem coordinate_three_zero (layer : BoundedCompositionLayer)
    (x y z : Nat) : layer.coordinate [x, y, z] 0 = x := rfl

@[simp] theorem coordinate_three_one (layer : BoundedCompositionLayer)
    (x y z : Nat) : layer.coordinate [x, y, z] 1 = y := rfl

@[simp] theorem coordinate_three_two (layer : BoundedCompositionLayer)
    (x y z : Nat) : layer.coordinate [x, y, z] 2 = z := rfl

@[simp] theorem coordinate_three_row (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (x y z : Nat) :
    layer.coordinate [x, y, z] view.rowCoordinate =
      match view with
      | .view012 | .view021 => x
      | .view102 | .view120 => y
      | .view201 | .view210 => z := by
  cases view <;> rfl

@[simp] theorem coordinate_three_column (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (x y z : Nat) :
    layer.coordinate [x, y, z] view.columnCoordinate =
      match view with
      | .view012 => y
      | .view021 => z
      | .view102 => x
      | .view120 => z
      | .view201 => x
      | .view210 => y := by
  cases view <;> rfl

@[simp] theorem coordinate_three_residual (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (x y z : Nat) :
    layer.coordinate [x, y, z] view.residualCoordinate =
      match view with
      | .view012 => z
      | .view021 => y
      | .view102 => z
      | .view120 => x
      | .view201 => y
      | .view210 => x := by
  cases view <;> rfl

/-! ## Six-view row and column normal forms -/

@[simp] theorem rowLower_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.rowLower view =
      match view with
      | .view012 => layer.rank - (b + c)
      | .view021 => layer.rank - (c + b)
      | .view102 => layer.rank - (a + c)
      | .view120 => layer.rank - (c + a)
      | .view201 => layer.rank - (a + b)
      | .view210 => layer.rank - (b + a) := by
  cases view <;>
    simp [rowLower, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate]

@[simp] theorem rowUpper_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.rowUpper view =
      match view with
      | .view012 | .view021 => min a layer.rank
      | .view102 | .view120 => min b layer.rank
      | .view201 | .view210 => min c layer.rank := by
  cases view <;>
    simp [rowUpper, capacity, hcapacities, OrderedPlanarView.rowCoordinate]

@[simp] theorem columnLower_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.columnLower view row =
      match view with
      | .view012 => layer.rank - row - c
      | .view021 => layer.rank - row - b
      | .view102 => layer.rank - row - c
      | .view120 => layer.rank - row - a
      | .view201 => layer.rank - row - b
      | .view210 => layer.rank - row - a := by
  cases view <;>
    simp [columnLower, capacity, hcapacities,
      OrderedPlanarView.residualCoordinate]

@[simp] theorem columnUpper_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.columnUpper view row =
      match view with
      | .view012 => min b (layer.rank - row)
      | .view021 => min c (layer.rank - row)
      | .view102 => min a (layer.rank - row)
      | .view120 => min c (layer.rank - row)
      | .view201 => min a (layer.rank - row)
      | .view210 => min b (layer.rank - row) := by
  cases view <;>
    simp [columnUpper, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate]

@[simp] theorem rowLength_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.rowLength view row =
      match view with
      | .view012 =>
          if layer.rank - (b + c) ≤ row ∧ row ≤ min a layer.rank then
            min b (layer.rank - row) - (layer.rank - row - c) + 1 else 0
      | .view021 =>
          if layer.rank - (c + b) ≤ row ∧ row ≤ min a layer.rank then
            min c (layer.rank - row) - (layer.rank - row - b) + 1 else 0
      | .view102 =>
          if layer.rank - (a + c) ≤ row ∧ row ≤ min b layer.rank then
            min a (layer.rank - row) - (layer.rank - row - c) + 1 else 0
      | .view120 =>
          if layer.rank - (c + a) ≤ row ∧ row ≤ min b layer.rank then
            min c (layer.rank - row) - (layer.rank - row - a) + 1 else 0
      | .view201 =>
          if layer.rank - (a + b) ≤ row ∧ row ≤ min c layer.rank then
            min a (layer.rank - row) - (layer.rank - row - b) + 1 else 0
      | .view210 =>
          if layer.rank - (b + a) ≤ row ∧ row ≤ min c layer.rank then
            min b (layer.rank - row) - (layer.rank - row - a) + 1 else 0 := by
  cases view <;>
    simp [rowLength, rowLower, rowUpper, columnLower, columnUpper, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate]

/-! ## Attainable-coordinate normal forms -/

@[simp] theorem totalCapacity_three (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.totalCapacity = a + b + c := by
  simp [totalCapacity, hcapacities, add_assoc]

@[simp] theorem t0_three_zero (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 0 = layer.rank - (a + b + c - a) := by
  simp [t0, totalCapacity, capacity, hcapacities, add_assoc]

@[simp] theorem t0_three_one (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 1 = layer.rank - (a + b + c - b) := by
  simp [t0, totalCapacity, capacity, hcapacities, add_assoc]

@[simp] theorem t0_three_two (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 2 = layer.rank - (a + b + c - c) := by
  simp [t0, totalCapacity, capacity, hcapacities, add_assoc]

@[simp] theorem t1_three_zero (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 0 = min a layer.rank := by
  simp [t1, capacity, hcapacities]

@[simp] theorem t1_three_one (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 1 = min b layer.rank := by
  simp [t1, capacity, hcapacities]

@[simp] theorem t1_three_two (layer : BoundedCompositionLayer)
    (a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 2 = min c layer.rank := by
  simp [t1, capacity, hcapacities]

@[simp] theorem t0_three_row (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 view.rowCoordinate =
      match view with
      | .view012 | .view021 => layer.rank - (a + b + c - a)
      | .view102 | .view120 => layer.rank - (a + b + c - b)
      | .view201 | .view210 => layer.rank - (a + b + c - c) := by
  cases view <;>
    simp [t0, totalCapacity, capacity, hcapacities, add_assoc,
      OrderedPlanarView.rowCoordinate]

@[simp] theorem t0_three_column (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 view.columnCoordinate =
      match view with
      | .view012 => layer.rank - (a + b + c - b)
      | .view021 => layer.rank - (a + b + c - c)
      | .view102 => layer.rank - (a + b + c - a)
      | .view120 => layer.rank - (a + b + c - c)
      | .view201 => layer.rank - (a + b + c - a)
      | .view210 => layer.rank - (a + b + c - b) := by
  cases view <;>
    simp [t0, totalCapacity, capacity, hcapacities, add_assoc,
      OrderedPlanarView.columnCoordinate]

@[simp] theorem t0_three_residual (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t0 view.residualCoordinate =
      match view with
      | .view012 => layer.rank - (a + b + c - c)
      | .view021 => layer.rank - (a + b + c - b)
      | .view102 => layer.rank - (a + b + c - c)
      | .view120 => layer.rank - (a + b + c - a)
      | .view201 => layer.rank - (a + b + c - b)
      | .view210 => layer.rank - (a + b + c - a) := by
  cases view <;>
    simp [t0, totalCapacity, capacity, hcapacities, add_assoc,
      OrderedPlanarView.residualCoordinate]

@[simp] theorem t1_three_row (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 view.rowCoordinate =
      match view with
      | .view012 | .view021 => min a layer.rank
      | .view102 | .view120 => min b layer.rank
      | .view201 | .view210 => min c layer.rank := by
  cases view <;>
    simp [t1, capacity, hcapacities, OrderedPlanarView.rowCoordinate]

@[simp] theorem t1_three_column (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 view.columnCoordinate =
      match view with
      | .view012 => min b layer.rank
      | .view021 => min c layer.rank
      | .view102 => min a layer.rank
      | .view120 => min c layer.rank
      | .view201 => min a layer.rank
      | .view210 => min b layer.rank := by
  cases view <;>
    simp [t1, capacity, hcapacities, OrderedPlanarView.columnCoordinate]

@[simp] theorem t1_three_residual (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.t1 view.residualCoordinate =
      match view with
      | .view012 => min c layer.rank
      | .view021 => min b layer.rank
      | .view102 => min c layer.rank
      | .view120 => min a layer.rank
      | .view201 => min b layer.rank
      | .view210 => min a layer.rank := by
  cases view <;>
    simp [t1, capacity, hcapacities, OrderedPlanarView.residualCoordinate]

/-! ## Row-endpoint normal forms in all six displayed charts -/

@[simp] theorem rowLowerEndpoint_three (layer : BoundedCompositionLayer)
    (row a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.rowLowerEndpoint row =
      [row, layer.rank - row - c,
        layer.rank - row - (layer.rank - row - c)] := by
  simp [rowLowerEndpoint, columnLower, capacity, hcapacities,
    OrderedPlanarView.residualCoordinate]

@[simp] theorem rowUpperEndpoint_three (layer : BoundedCompositionLayer)
    (row a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    layer.rowUpperEndpoint row =
      [row, min b (layer.rank - row),
        layer.rank - row - min b (layer.rank - row)] := by
  simp [rowUpperEndpoint, columnUpper, capacity, hcapacities,
    OrderedPlanarView.columnCoordinate]

@[simp] theorem rowLowerEndpoint_permute_three
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    (layer.permute view).rowLowerEndpoint row =
      match view with
      | .view012 => [row, layer.rank - row - c,
          layer.rank - row - (layer.rank - row - c)]
      | .view021 => [row, layer.rank - row - b,
          layer.rank - row - (layer.rank - row - b)]
      | .view102 => [row, layer.rank - row - c,
          layer.rank - row - (layer.rank - row - c)]
      | .view120 => [row, layer.rank - row - a,
          layer.rank - row - (layer.rank - row - a)]
      | .view201 => [row, layer.rank - row - b,
          layer.rank - row - (layer.rank - row - b)]
      | .view210 => [row, layer.rank - row - a,
          layer.rank - row - (layer.rank - row - a)] := by
  cases view <;>
    simp [rowLowerEndpoint, columnLower, permute,
      OrderedPlanarView.permuteWord, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]

@[simp] theorem rowUpperEndpoint_permute_three
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row a b c : Nat) (hcapacities : layer.capacities = [a, b, c]) :
    (layer.permute view).rowUpperEndpoint row =
      match view with
      | .view012 => [row, min b (layer.rank - row),
          layer.rank - row - min b (layer.rank - row)]
      | .view021 => [row, min c (layer.rank - row),
          layer.rank - row - min c (layer.rank - row)]
      | .view102 => [row, min a (layer.rank - row),
          layer.rank - row - min a (layer.rank - row)]
      | .view120 => [row, min c (layer.rank - row),
          layer.rank - row - min c (layer.rank - row)]
      | .view201 => [row, min a (layer.rank - row),
          layer.rank - row - min a (layer.rank - row)]
      | .view210 => [row, min b (layer.rank - row),
          layer.rank - row - min b (layer.rank - row)] := by
  cases view <;>
    simp [rowUpperEndpoint, columnUpper, permute,
      OrderedPlanarView.permuteWord, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]

/-! ## Executable SmallFactorStar reflection -/

/-- Boolean equality test for one displayed literal row. -/
def matchesBadStarLiteralRowB (layer : BoundedCompositionLayer)
    (left right : Vertex) (view : OrderedPlanarView)
    (literal : BadStarLiteralRow) : Bool :=
  decide (layer.rowProfile view = literal.profile) &&
  ((decide (layer.rowPosition view left = literal.first) &&
      decide (layer.rowPosition view right = literal.second)) ||
    (decide (layer.rowPosition view left = literal.second) &&
      decide (layer.rowPosition view right = literal.first)))

/-- Finite Boolean reflection of `SmallFactorStar`. -/
def smallFactorStarB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  decide (layer.dimension = 3) &&
  decide (left ∈ layer.vertices) &&
  decide (right ∈ layer.vertices) &&
  decide (left ≠ right) &&
  !layer.adjacentB left right &&
  orderedPlanarViews.any fun view =>
    badStarLiteralRows.any fun literal =>
      layer.matchesBadStarLiteralRowB left right view literal

@[simp] theorem matchesBadStarLiteralRowB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (view : OrderedPlanarView) (literal : BadStarLiteralRow) :
    layer.matchesBadStarLiteralRowB left right view literal = true ↔
      layer.MatchesBadStarLiteralRow left right view literal := by
  simp [matchesBadStarLiteralRowB, MatchesBadStarLiteralRow]

/-- Correctness certificate for the finite Boolean search. -/
@[simp] theorem smallFactorStarB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    layer.smallFactorStarB left right = true ↔
      layer.SmallFactorStar left right := by
  have hadjacent : layer.adjacentB left right = false ↔
      ¬ layer.Adjacent left right := by
    constructor
    · intro hfalse hadjacent
      have htrue := (adjacentB_eq_true_iff layer left right).2 hadjacent
      rw [hfalse] at htrue
      contradiction
    · intro hnot
      exact Bool.eq_false_of_not_eq_true fun htrue =>
        hnot ((adjacentB_eq_true_iff layer left right).1 htrue)
  simp [smallFactorStarB, SmallFactorStar, MatchesBadStarLiteralRow,
    IsVertex, List.any_eq_true, hadjacent, and_assoc]

/-- False-result form used directly by exclusion proofs. -/
@[simp] theorem smallFactorStarB_eq_false_iff
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    layer.smallFactorStarB left right = false ↔
      ¬ layer.SmallFactorStar left right := by
  rw [← Bool.not_eq_true]
  simp

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
