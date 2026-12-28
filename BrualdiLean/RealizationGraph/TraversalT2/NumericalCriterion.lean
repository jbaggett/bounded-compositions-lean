/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.TwoVertexCut
import BrualdiLean.RealizationGraph.TraversalT2.ShortEndpointTheorem

/-! # Numerical and edge-cycle corollaries for bounded compositions

Corollary 7.2 uses the row criterion of Corollary 7.1. Corollary 7.7 uses
the description of Hamilton path endpoints in Theorems 1.2 and 1.3.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2
namespace BoundedCompositionLayer

/-- The numerical condition in paper equation (7.2) is exactly the absence
of an internal row of length two. -/
theorem noInternalTwoRow_iff_numerical
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.NoInternalTwoRow ↔
      let m := min layer.rank (layer.totalCapacity - layer.rank)
      m = 1 ∨
        (layer.capacity 0 < m ∧
          layer.capacity 1 < m ∧ layer.capacity 2 < m) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha : 0 < layer.capacity 0 := hpositive ⟨0, by omega⟩
  have hb : 0 < layer.capacity 1 := hpositive ⟨1, by omega⟩
  have hc : 0 < layer.capacity 2 := hpositive ⟨2, by omega⟩
  let m := min layer.rank (layer.totalCapacity - layer.rank)
  have hmpos : 0 < m := by
    simp [m, hproper.1, Nat.sub_pos_of_lt hproper.2]
  have htotal :
      layer.totalCapacity =
        layer.capacity 0 + layer.capacity 1 + layer.capacity 2 := by
    simp [totalCapacity, capacity, hcapacities, Nat.add_assoc]
  have obstruction :
      ∀ view : OrderedPlanarView,
        m ≠ 1 →
          m ≤ layer.capacity view.rowCoordinate →
          ¬ layer.NoInternalTwoRow := by
    intro view hmne hlarge
    have hrowPositive : 0 < layer.capacity view.rowCoordinate := by
      cases view <;>
        simp only [OrderedPlanarView.rowCoordinate] <;> assumption
    have hcolumnPositive : 0 < layer.capacity view.columnCoordinate := by
      cases view <;>
        simp only [OrderedPlanarView.columnCoordinate] <;> assumption
    have hresidualPositive : 0 < layer.capacity view.residualCoordinate := by
      cases view <;>
        simp only [OrderedPlanarView.residualCoordinate] <;> assumption
    have hviewTotal :
        layer.totalCapacity =
          layer.capacity view.rowCoordinate +
            layer.capacity view.columnCoordinate +
              layer.capacity view.residualCoordinate := by
      cases view <;>
        simp only [OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] <;> omega
    by_cases hside : layer.rank ≤ layer.totalCapacity - layer.rank
    · have hm : m = layer.rank := by
        simp [m, min_eq_left hside]
      have hrankTwo : 2 ≤ layer.rank := by
        omega
      apply not_noInternalTwoRow_of layer view (layer.rank - 1)
      · simp only [rowLower_eq']
        omega
      · simp only [rowUpper_eq']
        omega
      · rw [rowLength_eq' layer view (layer.rank - 1) (by
            simp only [rowLower_eq']
            omega) (by
            simp only [rowUpper_eq']
            omega)]
        have hrankSub : layer.rank - (layer.rank - 1) = 1 := by omega
        rw [hrankSub]
        have hresidualSub :
            1 - layer.capacity view.residualCoordinate = 0 := by omega
        simp [min_eq_right (by omega : 1 ≤
          layer.capacity view.columnCoordinate), hresidualSub]
    · have hm : m = layer.totalCapacity - layer.rank := by
        simp [m]
        omega
      have hsplit :
          layer.totalCapacity - layer.rank + layer.rank =
            layer.totalCapacity :=
        Nat.sub_add_cancel (Nat.le_of_lt hproper.2)
      have hgapTwo : 2 ≤ layer.totalCapacity - layer.rank := by
        omega
      let row := layer.rowLower view + 1
      have hlower : layer.rowLower view < row := by simp [row]
      have hcolumnResidualLe :
          layer.capacity view.columnCoordinate +
              layer.capacity view.residualCoordinate ≤ layer.rank := by
        omega
      have hupper : row < layer.rowUpper view := by
        simp only [row, rowLower_eq', rowUpper_eq']
        omega
      apply not_noInternalTwoRow_of layer view row hlower hupper
      rw [rowLength_eq' layer view row (by omega) (by omega)]
      have hrankSplit :
          layer.rank -
                (layer.capacity view.columnCoordinate +
                  layer.capacity view.residualCoordinate) +
              (layer.capacity view.columnCoordinate +
                layer.capacity view.residualCoordinate) =
            layer.rank :=
        Nat.sub_add_cancel hcolumnResidualLe
      have hw :
          layer.rank - row =
            layer.capacity view.columnCoordinate +
              layer.capacity view.residualCoordinate - 1 := by
        simp only [row, rowLower_eq']
        omega
      rw [hw]
      have hmin :
          min (layer.capacity view.columnCoordinate)
              (layer.capacity view.columnCoordinate +
                layer.capacity view.residualCoordinate - 1) =
            layer.capacity view.columnCoordinate := by
        apply min_eq_left
        omega
      rw [hmin]
      omega
  constructor
  · intro hrows
    dsimp
    by_cases hone : m = 1
    · exact Or.inl hone
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · by_contra hnot
        exact obstruction .view012 hone (by
          simpa only [OrderedPlanarView.rowCoordinate] using
            (show m ≤ layer.capacity 0 by omega)) hrows
      · by_contra hnot
        exact obstruction .view102 hone (by
          simpa only [OrderedPlanarView.rowCoordinate] using
            (show m ≤ layer.capacity 1 by omega)) hrows
      · by_contra hnot
        exact obstruction .view201 hone (by
          simpa only [OrderedPlanarView.rowCoordinate] using
            (show m ≤ layer.capacity 2 by omega)) hrows
  · dsimp
    rintro (hone | ⟨hcap0, hcap1, hcap2⟩)
    · intro view _ row hlower hupper
      have hviewTotal :
          layer.totalCapacity =
            layer.capacity view.rowCoordinate +
              layer.capacity view.columnCoordinate +
                layer.capacity view.residualCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] <;> omega
      have hrowPositive : 0 < layer.capacity view.rowCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.rowCoordinate] <;> assumption
      have hcolumnPositive : 0 < layer.capacity view.columnCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.columnCoordinate] <;> assumption
      have hresidualPositive : 0 < layer.capacity view.residualCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.residualCoordinate] <;> assumption
      have hm : m = 1 := by simpa [m] using hone
      have hsplit :
          layer.totalCapacity - layer.rank + layer.rank =
            layer.totalCapacity :=
        Nat.sub_add_cancel (Nat.le_of_lt hproper.2)
      change layer.rank -
          (layer.capacity view.columnCoordinate +
            layer.capacity view.residualCoordinate) < row at hlower
      change row < min (layer.capacity view.rowCoordinate) layer.rank at hupper
      omega
    · intro view _ row hlower hupper
      have hrowPositive : 0 < layer.capacity view.rowCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.rowCoordinate] <;> assumption
      have hcolumnPositive : 0 < layer.capacity view.columnCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.columnCoordinate] <;> assumption
      have hresidualPositive : 0 < layer.capacity view.residualCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.residualCoordinate] <;> assumption
      have hrowSmall : layer.capacity view.rowCoordinate < m := by
        cases view <;>
          simp only [OrderedPlanarView.rowCoordinate] <;> assumption
      have hcolumnSmall : layer.capacity view.columnCoordinate < m := by
        cases view <;>
          simp only [OrderedPlanarView.columnCoordinate] <;> assumption
      have hresidualSmall : layer.capacity view.residualCoordinate < m := by
        cases view <;>
          simp only [OrderedPlanarView.residualCoordinate] <;> assumption
      have hviewTotal :
          layer.totalCapacity =
            layer.capacity view.rowCoordinate +
              layer.capacity view.columnCoordinate +
                layer.capacity view.residualCoordinate := by
        cases view <;>
          simp only [OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] <;> omega
      rw [rowLength_eq' layer view row (Nat.le_of_lt hlower)
        (Nat.le_of_lt hupper)]
      change layer.rank -
          (layer.capacity view.columnCoordinate +
            layer.capacity view.residualCoordinate) < row at hlower
      change row < min (layer.capacity view.rowCoordinate) layer.rank at hupper
      have hsplit :
          layer.totalCapacity - layer.rank + layer.rank =
            layer.totalCapacity :=
        Nat.sub_add_cancel (Nat.le_of_lt hproper.2)
      dsimp [m] at hrowSmall hcolumnSmall hresidualSmall
      omega

/-- Corollary 7.2 follows by expressing the row criterion of Corollary 7.1 numerically. -/
theorem corollary_2_4_of (h : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔
      let m := min layer.rank (layer.totalCapacity - layer.rank)
      m = 1 ∨
        (layer.capacity 0 < m ∧
          layer.capacity 1 < m ∧ layer.capacity 2 < m) := by
  rw [corollary_2_3_sharp_of h layer hpositive hproper hdimension]
  exact noInternalTwoRow_iff_numerical layer hpositive hproper hdimension

/-- **Corollary 7.2 (numerical criterion).**  For a positive proper
three-bin layer, put `m = min s (A - s)`.  The layer is Hamilton-connected
exactly when `m = 1` or every capacity is smaller than `m`. -/
theorem corollary_2_4
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔
      let m := min layer.rank (layer.totalCapacity - layer.rank)
      m = 1 ∨
        (layer.capacity 0 < m ∧
          layer.capacity 1 < m ∧ layer.capacity 2 < m) :=
  corollary_2_4_of PeelRoute.theorem_6_8 layer hpositive hproper hdimension

/-- **Theorem 1.2.**  Every positive proper layer in dimension at least
four is Hamilton-connected.  This is `corollary_1_3_short`, the proof of Section 4 of the paper; it
uses no certificate.  (Until 2026-12-20 it was derived from the earlier formal proof of
Theorems 1.2 and 1.3 combined, in `MainTheorems.lean`.) -/
theorem corollary_1_3
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 4 ≤ layer.dimension) :
    layer.HamiltonConnected :=
  corollary_1_3_short layer hpositive hproper hdimension

/-- A Hamilton cycle through the specified edge, represented by opening that
edge into a spanning path.  The length guard excludes a doubled edge. -/
def HasHamiltonCycleThroughEdge (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ order : List Vertex,
    layer.Adjacent left right ∧
      layer.SpanningPathOrder left right order ∧ 3 ≤ order.length

/-- A cycle through a specified edge is a Hamilton cycle in the existing
global sense. -/
theorem HasHamiltonCycleThroughEdge.hasHamiltonCycle
    {layer : BoundedCompositionLayer} {left right : Vertex}
    (hcycle : layer.HasHamiltonCycleThroughEdge left right) :
    layer.HasHamiltonCycle := by
  rcases hcycle with ⟨order, hadjacent, horder, hlength⟩
  exact ⟨left, right, order, hadjacent, horder, hlength⟩

/-- Adjacent bounded-composition words are distinct. -/
theorem adjacent_ne
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hadjacent : layer.Adjacent left right) : left ≠ right := by
  intro hequal
  subst right
  rcases hadjacent.2.2 with htransfer | htransfer <;>
    simp only [UnitTransfer, unitTransferB, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htransfer <;>
    rcases htransfer with
      ⟨gain, _, loss, _, ⟨⟨_, hgain⟩, _⟩, _⟩ <;> omega

/-- Corollary 7.7 follows from Theorems 1.2 and 1.3 because the endpoints
of an edge cannot be an exceptional pair. -/
theorem corollary_4_5_of (h : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (left right : Vertex)
    (hadjacent : layer.Adjacent left right) :
    layer.HasHamiltonCycleThroughEdge left right ↔
      ¬ layer.Corridor left right := by
  have hne : left ≠ right := adjacent_ne layer left right hadjacent
  constructor
  · rintro ⟨order, _, horder, _⟩ hcorridor
    have hnotPath : ¬ layer.HasSpanningPath left right :=
      (theorem_1_2_short_of h layer left right hpositive hproper
        hdimension hadjacent.1 hadjacent.2.1 hne).2
        ⟨hcorridor.1, Or.inl hcorridor⟩
    exact hnotPath ⟨order, horder⟩
  · intro hnotCorridor
    have hpath : layer.HasSpanningPath left right := by
      by_contra hnotPath
      have hblocked :=
        (theorem_1_2_short_of h layer left right hpositive hproper
          hdimension hadjacent.1 hadjacent.2.1 hne).1 hnotPath
      rcases hblocked.2 with hcorridor | hsmall
      · exact hnotCorridor hcorridor
      · exact hsmall.2.2.2.2.1 hadjacent
    rcases hpath with ⟨order, horder⟩
    refine ⟨order, hadjacent, horder, ?_⟩
    have horderPerm : order.Perm layer.vertices :=
      (List.perm_ext_iff_of_nodup horder.2.2.2.2.1
        layer.vertices_nodup).2 horder.2.2.2.2.2.2
    rw [horderPerm.length_eq]
    exact vertices_length_at_least_three layer hpositive hproper hdimension

/-- **Corollary 7.7 (edges on Hamilton cycles).**  In a positive proper
layer of dimension at least three, an edge lies on a Hamilton cycle exactly
when its endpoints are not a corridor pair. -/
theorem corollary_4_5
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (left right : Vertex)
    (hadjacent : layer.Adjacent left right) :
    layer.HasHamiltonCycleThroughEdge left right ↔
      ¬ layer.Corridor left right :=
  corollary_4_5_of PeelRoute.theorem_6_8 layer hpositive hproper hdimension left right hadjacent

/-! The examples below are vacuity checks: all hypotheses are discharged by
small kernel evaluation, while the conclusions use the general corollaries. -/

example :
    let layer : BoundedCompositionLayer :=
      { capacities := [2, 2, 2], rank := 3 }
    layer.HamiltonConnected ↔
      let m := min layer.rank (layer.totalCapacity - layer.rank)
      m = 1 ∨
        (layer.capacity 0 < m ∧
          layer.capacity 1 < m ∧ layer.capacity 2 < m) := by
  dsimp
  apply corollary_2_4
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide

example :
    let layer : BoundedCompositionLayer :=
      { capacities := [1, 1, 1], rank := 1 }
    layer.HasHamiltonCycleThroughEdge [1, 0, 0] [0, 1, 0] ↔
      ¬ layer.Corridor [1, 0, 0] [0, 1, 0] := by
  dsimp
  apply corollary_4_5
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · decide
  · refine ⟨?_, ?_, Or.inl ?_⟩
    · norm_num [IsVertex, vertices, boundedWords]
    · norm_num [IsVertex, vertices, boundedWords]
    · simp only [UnitTransfer, unitTransferB, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨1, by simp [dimension], 0, by simp [dimension],
        ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · simp [coordinate]
      · simp [coordinate]
      · intro current hcurrent
        simp only [List.mem_range] at hcurrent
        change current < 3 at hcurrent
        interval_cases current <;> simp [coordinate]

end BoundedCompositionLayer
end BrualdiInterchange.TraversalT2
