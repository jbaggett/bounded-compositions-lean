/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinLocality

/-! # Section 6.1: the rail of a proper cut -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def cutView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem cutView_rowCoordinate (coordinate : Nat) (hcoordinate : coordinate < 3) :
    (cutView coordinate).rowCoordinate = coordinate := by
  interval_cases coordinate <;> rfl

private theorem cutView_rowLower (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    layer.rowLower (cutView coordinate) = layer.t0 coordinate := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  interval_cases coordinate <;>
    simp [cutView, rowLower, t0, totalCapacity, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate] <;>
    omega

private theorem cutView_rowUpper (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hcoordinate : coordinate < 3) :
    layer.rowUpper (cutView coordinate) = layer.t1 coordinate := by
  interval_cases coordinate <;>
    simp [cutView, rowUpper, t1, OrderedPlanarView.rowCoordinate]

private theorem internalRowLength_ge_two
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view < row) (hupper : row < layer.rowUpper view) :
    2 ≤ layer.rowLength view row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  simp [capacity, hcapacities] at ha hb hc
  cases view <;>
    simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
      capacity, hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hlower hupper ⊢ <;>
    split_ifs <;> omega

private def rowColumnVertex
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) : Vertex :=
  let residual := layer.rank - row - column
  match view with
  | .view012 => [row, column, residual]
  | .view021 => [row, residual, column]
  | .view102 => [column, row, residual]
  | .view120 => [residual, row, column]
  | .view201 => [column, residual, row]
  | .view210 => [residual, column, row]

@[simp] private theorem coordinate_rowColumnVertex_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (rowColumnVertex layer view row column) view.rowCoordinate = row := by
  cases view <;> rfl

@[simp] private theorem coordinate_rowColumnVertex_column
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (rowColumnVertex layer view row column) view.columnCoordinate = column := by
  cases view <;> rfl

private theorem rowColumnVertex_isVertex
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view)
    (hcolumnLower : layer.columnLower view row ≤ column)
    (hcolumnUpper : column ≤ layer.columnUpper view row) :
    layer.IsVertex (rowColumnVertex layer view row column) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [rowColumnVertex, IsVertex, vertices, boundedWords,
      rowLower, rowUpper, columnLower, columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
      at hrowLower hrowUpper hcolumnLower hcolumnUpper ⊢ <;>
    omega

private theorem unitTransferOfCoordinateData
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (gain loss : Nat) (hgain : gain < layer.dimension)
    (hloss : loss < layer.dimension) (hne : gain ≠ loss)
    (hgainCoordinate :
      layer.coordinate target gain = layer.coordinate source gain + 1)
    (hlossCoordinate :
      layer.coordinate source loss = layer.coordinate target loss + 1)
    (hother : ∀ current, current < layer.dimension →
      current = gain ∨ current = loss ∨
        layer.coordinate source current = layer.coordinate target current) :
    layer.UnitTransfer source target := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨gain, List.mem_range.mpr hgain, loss, List.mem_range.mpr hloss,
    ⟨⟨hne, hgainCoordinate⟩, hlossCoordinate⟩,
    fun current hcurrent => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      simpa only [or_assoc] using
        hother current (List.mem_range.mp hcurrent)⟩

private theorem adjacentOfNextRow
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hrow : layer.coordinate source view.rowCoordinate + 1 =
      layer.coordinate target view.rowCoordinate)
    (hcolumn :
      layer.coordinate target view.columnCoordinate =
          layer.coordinate source view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate) :
    layer.Adjacent source target := by
  refine ⟨hsource, htarget, Or.inl ?_⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer source a b c hcapacities).mp
      hsource with ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, rfl, hsum₁⟩
  rcases (isVertex_iff_of_three_capacities layer target a b c hcapacities).mp
      htarget with ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, rfl, hsum₂⟩
  rcases hcolumn with hcolumn | hcolumn
  · refine unitTransferOfCoordinateData layer [x₁, y₁, z₁]
      [x₂, y₂, z₂] view.rowCoordinate view.residualCoordinate
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdimension]
      cases view <;> decide
    · rw [hdimension]
      cases view <;> decide
    · cases view <;> decide
    · exact hrow.symm
    · cases view <;>
        simp [coordinate, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
        omega
    · intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> cases view <;>
        simp [coordinate, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] at hcolumn ⊢ <;>
        omega
  · refine unitTransferOfCoordinateData layer [x₁, y₁, z₁]
      [x₂, y₂, z₂] view.rowCoordinate view.columnCoordinate
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdimension]
      cases view <;> decide
    · rw [hdimension]
      cases view <;> decide
    · cases view <;> decide
    · exact hrow.symm
    · exact hcolumn.symm
    · intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> cases view <;>
        simp [coordinate, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
        omega

private theorem existsOtherVertexInInternalRow
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row : Nat) (forbidden : Vertex) (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3) (hlower : layer.rowLower view < row)
    (hupper : row < layer.rowUpper view) :
    ∃ other : Vertex,
      layer.IsVertex other ∧
      layer.coordinate other view.rowCoordinate = row ∧
      other ≠ forbidden := by
  let lower := layer.columnLower view row
  let upper := layer.columnUpper view row
  let lowerVertex := rowColumnVertex layer view row lower
  let upperVertex := rowColumnVertex layer view row upper
  have hlength := internalRowLength_ge_two layer view row hpositive
    hdimension hlower hupper
  have hcolumns : lower < upper := by
    simp [rowLength, show layer.rowLower view ≤ row by omega,
      show row ≤ layer.rowUpper view by omega] at hlength
    omega
  have hlowerVertex : layer.IsVertex lowerVertex := by
    apply rowColumnVertex_isVertex layer view row lower hdimension
      (by omega) (by omega) (by simp [lower])
    simpa [lower, upper] using Nat.le_of_lt hcolumns
  have hupperVertex : layer.IsVertex upperVertex := by
    apply rowColumnVertex_isVertex layer view row upper hdimension
      (by omega) (by omega)
    · simpa [lower, upper] using Nat.le_of_lt hcolumns
    · simp [upper]
  have hendpointsNe : lowerVertex ≠ upperVertex := by
    intro hequal
    have := congrArg (fun word => layer.coordinate word view.columnCoordinate) hequal
    simp [lowerVertex, upperVertex] at this
    omega
  by_cases hlowerForbidden : lowerVertex = forbidden
  · refine ⟨upperVertex, hupperVertex, by simp [upperVertex], ?_⟩
    intro hupperForbidden
    exact hendpointsNe (hlowerForbidden.trans hupperForbidden.symm)
  · exact ⟨lowerVertex, hlowerVertex, by simp [lowerVertex], hlowerForbidden⟩

private theorem existsNeighborNextRow
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hbelowTop : layer.coordinate word view.rowCoordinate < layer.rowUpper view) :
    ∃ next : Vertex,
      layer.IsVertex next ∧
      layer.coordinate next view.rowCoordinate =
        layer.coordinate word view.rowCoordinate + 1 ∧
      layer.Adjacent word next := by
  let row := layer.coordinate word view.rowCoordinate
  let column := layer.coordinate word view.columnCoordinate
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  have hcolumnLowerCurrent : layer.columnLower view row ≤ column := by
    simpa [row, column] using hbounds.2.2.1
  have hcolumnUpperCurrent : column ≤ layer.columnUpper view row := by
    simpa [row, column] using hbounds.2.2.2
  have hnextRowLower : layer.rowLower view ≤ row + 1 := by
    dsimp [row]
    omega
  have hnextRowUpper : row + 1 ≤ layer.rowUpper view := by
    dsimp [row]
    omega
  have hnextColumns := columnLower_le_columnUpper_of_row_bounds
    layer view (row + 1) hdimension hnextRowLower hnextRowUpper
  rcases columnLower_step layer view row with hlower | hlower <;>
    rcases columnUpper_step layer view row with hupper | hupper
  all_goals
    by_cases hcolumn : column ≤ layer.columnUpper view (row + 1)
    · let next := rowColumnVertex layer view (row + 1) column
      have hnextVertex : layer.IsVertex next := by
        apply rowColumnVertex_isVertex layer view (row + 1) column
          hdimension hnextRowLower hnextRowUpper
        · omega
        · exact hcolumn
      have hadjacent : layer.Adjacent word next := by
        apply adjacentOfNextRow layer view word next hdimension hword hnextVertex
        · simp [next, row]
        · exact Or.inl (by simp [next, column])
      exact ⟨next, hnextVertex, by simp [next, row], hadjacent⟩
    · let next := rowColumnVertex layer view (row + 1) (column - 1)
      have hcolumnEq : column = layer.columnUpper view (row + 1) + 1 := by omega
      have hnextVertex : layer.IsVertex next := by
        apply rowColumnVertex_isVertex layer view (row + 1) (column - 1)
          hdimension hnextRowLower hnextRowUpper
        · omega
        · omega
      have hadjacent : layer.Adjacent word next := by
        apply adjacentOfNextRow layer view word next hdimension hword hnextVertex
        · simp [next, row]
        · exact Or.inr (by simp [next, column]; omega)
      exact ⟨next, hnextVertex, by simp [next, row], hadjacent⟩

private theorem existsNeighborPreviousRow
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (haboveBottom : layer.rowLower view <
      layer.coordinate word view.rowCoordinate) :
    ∃ previous : Vertex,
      layer.IsVertex previous ∧
      layer.coordinate previous view.rowCoordinate + 1 =
        layer.coordinate word view.rowCoordinate ∧
      layer.Adjacent previous word := by
  let row := layer.coordinate word view.rowCoordinate - 1
  let column := layer.coordinate word view.columnCoordinate
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  have hrowSucc : row + 1 = layer.coordinate word view.rowCoordinate := by
    dsimp [row]
    omega
  have hcolumnLowerCurrent : layer.columnLower view (row + 1) ≤ column := by
    simpa [column, hrowSucc] using hbounds.2.2.1
  have hcolumnUpperCurrent : column ≤ layer.columnUpper view (row + 1) := by
    simpa [column, hrowSucc] using hbounds.2.2.2
  have hpreviousRowLower : layer.rowLower view ≤ row := by
    dsimp [row]
    omega
  have hpreviousRowUpper : row ≤ layer.rowUpper view := by
    dsimp [row]
    omega
  have hpreviousColumns := columnLower_le_columnUpper_of_row_bounds
    layer view row hdimension hpreviousRowLower hpreviousRowUpper
  rcases columnLower_step layer view row with hlower | hlower <;>
    rcases columnUpper_step layer view row with hupper | hupper
  all_goals
    by_cases hcolumn : layer.columnLower view row ≤ column
    · let previous := rowColumnVertex layer view row column
      have hpreviousVertex : layer.IsVertex previous := by
        apply rowColumnVertex_isVertex layer view row column hdimension
          hpreviousRowLower hpreviousRowUpper hcolumn
        omega
      have hadjacent : layer.Adjacent previous word := by
        apply adjacentOfNextRow layer view previous word hdimension
          hpreviousVertex hword
        · simp [previous, hrowSucc]
        · exact Or.inl (by simp [previous, column])
      exact ⟨previous, hpreviousVertex, by simp [previous, hrowSucc], hadjacent⟩
    · let previous := rowColumnVertex layer view row (column + 1)
      have hcolumnEq : layer.columnLower view row = column + 1 := by omega
      have hpreviousVertex : layer.IsVertex previous := by
        apply rowColumnVertex_isVertex layer view row (column + 1)
          hdimension hpreviousRowLower hpreviousRowUpper
        · omega
        · omega
      have hadjacent : layer.Adjacent previous word := by
        apply adjacentOfNextRow layer view previous word hdimension
          hpreviousVertex hword
        · simp [previous, hrowSucc]
        · exact Or.inr (by simp [previous, column])
      exact ⟨previous, hpreviousVertex, by simp [previous, hrowSucc], hadjacent⟩

/-- Every proper rail has an edge avoiding a prescribed lower endpoint and an edge avoiding a
prescribed upper endpoint. -/
theorem rail : RailStatement := by
  intro layer cut z hthree hproperCut
  rcases hthree with ⟨hpositive, _hproper, hdimension⟩
  rcases hproperCut with ⟨ht0, ht1⟩
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  let view := cutView cut.coordinate
  have hrowCoordinate : view.rowCoordinate = cut.coordinate :=
    cutView_rowCoordinate cut.coordinate hcoordinate
  have hrowLower : layer.rowLower view = layer.t0 cut.coordinate := by
    exact cutView_rowLower layer cut.coordinate hdimension hcoordinate
  have hrowUpper : layer.rowUpper view = layer.t1 cut.coordinate := by
    exact cutView_rowUpper layer cut.coordinate hcoordinate
  have hlowerInternal : layer.rowLower view < cut.cut ∧
      cut.cut < layer.rowUpper view := by
    rw [hrowLower, hrowUpper]
    omega
  have hupperInternal : layer.rowLower view < cut.cut + 1 ∧
      cut.cut + 1 < layer.rowUpper view := by
    rw [hrowLower, hrowUpper]
    omega
  constructor
  · obtain ⟨p, hp, hpRow, hpNe⟩ :=
      existsOtherVertexInInternalRow layer view cut.cut z hpositive hdimension
        hlowerInternal.1 hlowerInternal.2
    obtain ⟨q, hq, hqRow, hadjacent⟩ :=
      existsNeighborNextRow layer view p hdimension hp (by omega)
    refine ⟨p, q, ⟨hadjacent, ?_, ?_⟩, hpNe⟩
    · simpa [hrowCoordinate] using hpRow
    · rw [hrowCoordinate] at hpRow hqRow
      omega
  · obtain ⟨q, hq, hqRow, hqNe⟩ :=
      existsOtherVertexInInternalRow layer view (cut.cut + 1) z hpositive hdimension
        hupperInternal.1 hupperInternal.2
    obtain ⟨p, hp, hpRow, hadjacent⟩ :=
      existsNeighborPreviousRow layer view q hdimension hq (by omega)
    refine ⟨p, q, ⟨hadjacent, ?_, ?_⟩, hqNe⟩
    · rw [hrowCoordinate] at hpRow hqRow
      omega
    · simpa [hrowCoordinate] using hqRow

end PeelRoute

end BrualdiInterchange.TraversalT2
