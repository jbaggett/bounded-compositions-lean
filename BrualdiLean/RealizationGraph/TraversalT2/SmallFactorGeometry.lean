/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.CorridorNecessity
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic

/-! # Traversal T2: normalized geometry of the finite planar obstructions -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- Normalized row/column positions described by a row profile. -/
def profileVertices (profile : List Nat) : List RowPosition :=
  (List.range profile.length).flatMap fun row =>
    (List.range (profile.getD row 0)).map fun column => ⟨row, column⟩

theorem mem_profileVertices_iff (profile : List Nat) (position : RowPosition) :
    position ∈ profileVertices profile ↔
      position.row < profile.length ∧ position.column < profile.getD position.row 0 := by
  simp [profileVertices]
  constructor
  · rintro ⟨row, hrow, column, hcolumn, hposition⟩
    subst position
    exact ⟨hrow, hcolumn⟩
  · rintro ⟨hrow, hcolumn⟩
    exact ⟨position.row, hrow, position.column, hcolumn, by cases position; rfl⟩

theorem profileVertices_nodup (profile : List Nat) :
    (profileVertices profile).Nodup := by
  rw [profileVertices, List.nodup_flatMap]
  constructor
  · intro row hrow
    apply (List.nodup_range (n := profile.getD row 0)).map
    intro first second hequal
    exact RowPosition.mk.inj hequal |>.2
  · apply (List.nodup_range (n := profile.length)).imp_of_mem
    intro first second hfirst hsecond hne
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro position hpositionFirst hpositionSecond
    simp only [List.mem_map] at hpositionFirst hpositionSecond
    obtain ⟨firstColumn, _, rfl⟩ := hpositionFirst
    obtain ⟨secondColumn, _, hequal⟩ := hpositionSecond
    exact hne (RowPosition.mk.inj hequal.symm).1

inductive PositionShear where
  | stable
  | descending
deriving DecidableEq, Repr

/-- Unit-transfer adjacency in normalized row/column coordinates. -/
def PositionAdjacent (shear : PositionShear) (first second : RowPosition) : Prop :=
  (first.row = second.row ∧
      (first.column + 1 = second.column ∨ second.column + 1 = first.column)) ∨
  (first.row + 1 = second.row ∧
      match shear with
      | .stable => second.column = first.column ∨ second.column + 1 = first.column
      | .descending => second.column = first.column ∨ second.column = first.column + 1) ∨
  (second.row + 1 = first.row ∧
      match shear with
      | .stable => first.column = second.column ∨ first.column + 1 = second.column
      | .descending => first.column = second.column ∨ first.column = second.column + 1)

instance (shear : PositionShear) (first second : RowPosition) :
    Decidable (PositionAdjacent shear first second) := by
  cases shear <;> unfold PositionAdjacent <;> infer_instance

def positionAdjacentB (shear : PositionShear)
    (first second : RowPosition) : Bool :=
  decide (PositionAdjacent shear first second)

def HasPositionShear (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (shear : PositionShear) : Prop :=
  ∀ row,
    layer.rowLower view ≤ row → row < layer.rowUpper view →
      match shear with
      | .stable => layer.columnLower view (row + 1) = layer.columnLower view row
      | .descending =>
          layer.columnLower view (row + 1) + 1 = layer.columnLower view row

namespace BoundedCompositionLayer

private def planarWordAt (view : OrderedPlanarView)
    (row column residual : Nat) : Vertex :=
  match view with
  | .view012 => [row, column, residual]
  | .view021 => [row, residual, column]
  | .view102 => [column, row, residual]
  | .view120 => [residual, row, column]
  | .view201 => [column, residual, row]
  | .view210 => [residual, column, row]

theorem isVertex_iff_of_three_capacities
    (layer : BoundedCompositionLayer) (word : Vertex) (a b c : Nat)
    (hcapacities : layer.capacities = [a, b, c]) :
    layer.IsVertex word ↔
      ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ c,
        word = [x, y, z] ∧ x + y + z = layer.rank := by
  simp [IsVertex, vertices, boundedWords, hcapacities]
  constructor
  · rintro ⟨⟨x, hx, y, hy, z, hz, hword⟩, hsum⟩
    have hsum' := hsum
    rw [← hword] at hsum'
    exact ⟨x, hx, y, hy, z, hz, hword.symm, by simpa [add_assoc] using hsum'⟩
  · rintro ⟨x, hx, y, hy, z, hz, hword, hsum⟩
    exact ⟨⟨x, hx, y, hy, z, hz, hword.symm⟩,
      by simpa [hword, add_assoc] using hsum⟩

/-- A directed unit transfer has one of the three literal planar delta forms. -/
theorem unitTransfer_planar_delta
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (htransfer : layer.UnitTransfer source target) :
    (layer.coordinate source view.rowCoordinate =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate source view.rowCoordinate + 1 =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate target view.columnCoordinate =
          layer.coordinate source view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate target view.rowCoordinate + 1 =
        layer.coordinate source view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate)) := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htransfer
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  have h0 := hother 0 (by simpa [hdimension] using (show 0 < layer.dimension by omega))
  have h1 := hother 1 (by simpa [hdimension] using (show 1 < layer.dimension by omega))
  have h2 := hother 2 (by simpa [hdimension] using (show 2 < layer.dimension by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h0 h1 h2
  simp only [List.mem_range] at hgain hloss
  rw [hdimension] at hgain hloss
  interval_cases gain <;> interval_cases loss <;> cases view <;>
    simp [OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hne hgainEq hlossEq h0 h1 h2 ⊢ <;>
    omega

/-- Undirected adjacency has the same normalized planar delta alternatives. -/
theorem adjacent_planar_delta
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hadjacent : layer.Adjacent source target) :
    (layer.coordinate source view.rowCoordinate =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate source view.rowCoordinate + 1 =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate target view.columnCoordinate =
          layer.coordinate source view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate target view.rowCoordinate + 1 =
        layer.coordinate source view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate)) := by
  rcases hadjacent.2.2 with htransfer | htransfer
  · exact unitTransfer_planar_delta layer view source target hdimension htransfer
  · rcases unitTransfer_planar_delta layer view target source hdimension htransfer with
      hsame | hup | hdown
    · exact Or.inl ⟨hsame.1.symm, hsame.2.symm⟩
    · exact Or.inr (Or.inr ⟨hup.1, hup.2⟩)
    · exact Or.inr (Or.inl ⟨hdown.1, hdown.2⟩)

/-- A concrete three-coordinate vertex lies in the row and column intervals
used by the frozen planar-view formulas. -/
theorem isVertex_planar_bounds
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.rowLower view ≤ layer.coordinate word view.rowCoordinate ∧
      layer.coordinate word view.rowCoordinate ≤ layer.rowUpper view ∧
      layer.columnLower view (layer.coordinate word view.rowCoordinate) ≤
        layer.coordinate word view.columnCoordinate ∧
      layer.coordinate word view.columnCoordinate ≤
        layer.columnUpper view (layer.coordinate word view.rowCoordinate) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).mp hword with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view <;>
    simp [rowLower, rowUpper, columnLower, columnUpper, capacity, coordinate,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate] <;>
    omega

/-- The normalized row position of a concrete vertex is inside its computed row. -/
theorem rowPosition_column_lt_rowLength
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.rowPosition view word).column <
      layer.rowLength view (layer.coordinate word view.rowCoordinate) := by
  obtain ⟨hrowLower, hrowUpper, hcolumnLower, hcolumnUpper⟩ :=
    isVertex_planar_bounds layer view word hdimension hword
  simp only [rowPosition, rowLength]
  rw [if_pos ⟨hrowLower, hrowUpper⟩]
  omega

/-- Row position is an injective label on the concrete three-coordinate layer. -/
theorem rowPosition_injective_on_vertices
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (first second : Vertex) (hdimension : layer.dimension = 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hposition : layer.rowPosition view first = layer.rowPosition view second) :
    first = second := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer first a b c hcapacities).mp hfirst with
    ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, rfl, hsum₁⟩
  rcases (isVertex_iff_of_three_capacities layer second a b c hcapacities).mp hsecond with
    ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, rfl, hsum₂⟩
  have hbounds₁ := isVertex_planar_bounds layer view [x₁, y₁, z₁] hdimension hfirst
  have hbounds₂ := isVertex_planar_bounds layer view [x₂, y₂, z₂] hdimension hsecond
  cases view <;>
    simp [rowPosition, coordinate, columnLower, rowLower, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hposition hbounds₁ hbounds₂ <;>
    congr <;> omega

theorem rowProfile_getD_offset
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (offset : Nat)
    (hindex : offset < (layer.rowProfile view).length) :
    (layer.rowProfile view).getD offset 0 =
      layer.rowLength view (layer.rowLower view + offset) := by
  rw [List.getD_eq_getElem (l := layer.rowProfile view) (d := 0) hindex]
  simp [rowProfile, rowValues]

theorem rowProfile_getD_rowPosition
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.rowProfile view).getD (layer.rowPosition view word).row 0 =
      layer.rowLength view (layer.coordinate word view.rowCoordinate) := by
  obtain ⟨hrowLower, hrowUpper, _⟩ :=
    isVertex_planar_bounds layer view word hdimension hword
  have hindex : (layer.rowPosition view word).row < (layer.rowProfile view).length := by
    simp only [rowPosition, rowProfile, rowValues, List.length_map, List.length_range]
    omega
  rw [rowProfile_getD_offset layer view _ hindex]
  congr 2
  simp only [rowPosition]
  omega

/-- Every concrete vertex maps into the normalized list computed from its row profile. -/
theorem rowPosition_mem_profileVertices
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.rowPosition view word ∈ profileVertices (layer.rowProfile view) := by
  rw [mem_profileVertices_iff]
  constructor
  · obtain ⟨hrowLower, hrowUpper, _⟩ :=
      isVertex_planar_bounds layer view word hdimension hword
    simp only [rowPosition, rowProfile, rowValues, List.length_map, List.length_range]
    omega
  · rw [rowProfile_getD_rowPosition layer view word hdimension hword]
    exact rowPosition_column_lt_rowLength layer view word hdimension hword

theorem columnLower_le_columnUpper_of_row_bounds
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view) :
    layer.columnLower view row ≤ layer.columnUpper view row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [rowLower, rowUpper, columnLower, columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hrowLower hrowUpper ⊢ <;>
    omega

/-- Every normalized profile position is realized by an actual vertex, with
the frozen `rowPosition` map returning that position. -/
theorem exists_vertex_at_rowPosition
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (position : RowPosition) (hdimension : layer.dimension = 3)
    (hposition : position ∈ profileVertices (layer.rowProfile view)) :
    ∃ word : Vertex,
      layer.IsVertex word ∧ layer.rowPosition view word = position := by
  rw [mem_profileVertices_iff] at hposition
  let row := layer.rowLower view + position.row
  let column := layer.columnLower view row + position.column
  let residual := layer.rank - row - column
  have hrowUpper : row ≤ layer.rowUpper view := by
    have hlength := hposition.1
    simp only [rowProfile, rowValues, List.length_map, List.length_range] at hlength
    dsimp [row]
    omega
  have hrowLower : layer.rowLower view ≤ row := by simp [row]
  have hcolumnPosition : position.column < layer.rowLength view row := by
    rw [← rowProfile_getD_offset layer view position.row hposition.1]
    exact hposition.2
  have hcolumnUpper : column ≤ layer.columnUpper view row := by
    have hcolumnBounds := columnLower_le_columnUpper_of_row_bounds
      layer view row hdimension hrowLower hrowUpper
    simp only [rowLength] at hcolumnPosition
    rw [if_pos ⟨hrowLower, hrowUpper⟩] at hcolumnPosition
    dsimp [column]
    omega
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  let word := planarWordAt view row column residual
  have hword : layer.IsVertex word := by
    cases view <;>
      simp [word, planarWordAt, IsVertex, vertices, boundedWords, row, column,
        residual, rowLower, rowUpper, columnLower, columnUpper, capacity,
        hcapacities, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate]
        at hrowLower hrowUpper hcolumnUpper ⊢ <;>
      omega
  refine ⟨word, hword, ?_⟩
  cases position with
  | mk positionRow positionColumn =>
      cases view <;>
        simp [word, planarWordAt, rowPosition, row, column, coordinate,
          columnLower, rowLower, capacity, hcapacities,
          OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] <;>
        congr <;> omega

/-- Under either possible lower-bound shear, concrete adjacency maps to the
corresponding finite normalized position graph. -/
theorem adjacent_rowPosition
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hshear : HasPositionShear layer view shear)
    (hadjacent : layer.Adjacent source target) :
    PositionAdjacent shear (layer.rowPosition view source)
      (layer.rowPosition view target) := by
  obtain ⟨hsourceRowLower, hsourceRowUpper,
      hsourceColumnLower, hsourceColumnUpper⟩ :=
    isVertex_planar_bounds layer view source hdimension hadjacent.1
  obtain ⟨htargetRowLower, htargetRowUpper,
      htargetColumnLower, htargetColumnUpper⟩ :=
    isVertex_planar_bounds layer view target hdimension hadjacent.2.1
  have hsourceRowRestore :
      layer.rowLower view +
          (layer.coordinate source view.rowCoordinate - layer.rowLower view) =
        layer.coordinate source view.rowCoordinate :=
    Nat.add_sub_of_le hsourceRowLower
  have htargetRowRestore :
      layer.rowLower view +
          (layer.coordinate target view.rowCoordinate - layer.rowLower view) =
        layer.coordinate target view.rowCoordinate :=
    Nat.add_sub_of_le htargetRowLower
  have hsourceColumnRestore :
      layer.columnLower view (layer.coordinate source view.rowCoordinate) +
          (layer.coordinate source view.columnCoordinate -
            layer.columnLower view (layer.coordinate source view.rowCoordinate)) =
        layer.coordinate source view.columnCoordinate :=
    Nat.add_sub_of_le hsourceColumnLower
  have htargetColumnRestore :
      layer.columnLower view (layer.coordinate target view.rowCoordinate) +
          (layer.coordinate target view.columnCoordinate -
            layer.columnLower view (layer.coordinate target view.rowCoordinate)) =
        layer.coordinate target view.columnCoordinate :=
    Nat.add_sub_of_le htargetColumnLower
  have hdelta := adjacent_planar_delta layer view source target hdimension hadjacent
  cases shear with
  | stable =>
      simp only [HasPositionShear] at hshear
      rcases hdelta with hsame | hup | hdown
      · apply Or.inl
        rw [hsame.1] at hsourceColumnRestore
        simp only [rowPosition]
        rw [hsame.1]
        constructor
        · omega
        · rcases hsame.2 with hcolumn | hcolumn
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      · apply Or.inr; apply Or.inl
        have hstep := hshear (layer.coordinate source view.rowCoordinate)
          hsourceRowLower (by omega)
        rw [hup.1] at hstep
        simp only [rowPosition]
        constructor <;> omega
      · apply Or.inr; apply Or.inr
        have hstep := hshear (layer.coordinate target view.rowCoordinate)
          htargetRowLower (by omega)
        rw [hdown.1] at hstep
        simp only [rowPosition]
        constructor <;> omega
  | descending =>
      simp only [HasPositionShear] at hshear
      rcases hdelta with hsame | hup | hdown
      · apply Or.inl
        rw [hsame.1] at hsourceColumnRestore
        simp only [rowPosition]
        rw [hsame.1]
        constructor
        · omega
        · rcases hsame.2 with hcolumn | hcolumn
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      · apply Or.inr; apply Or.inl
        have hstep := hshear (layer.coordinate source view.rowCoordinate)
          hsourceRowLower (by omega)
        rw [hup.1] at hstep
        simp only [rowPosition]
        constructor <;> omega
      · apply Or.inr; apply Or.inr
        have hstep := hshear (layer.coordinate target view.rowCoordinate)
          htargetRowLower (by omega)
        rw [hdown.1] at hstep
        simp only [rowPosition]
        constructor <;> omega

/-- On each row step, the lower endpoint either stays fixed or drops by one. -/
theorem columnLower_step (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat) :
    layer.columnLower view (row + 1) = layer.columnLower view row ∨
      layer.columnLower view (row + 1) + 1 = layer.columnLower view row := by
  simp only [columnLower]
  omega

/-- On each row step, the upper endpoint either stays fixed or drops by one. -/
theorem columnUpper_step (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat) :
    layer.columnUpper view (row + 1) = layer.columnUpper view row ∨
      layer.columnUpper view (row + 1) + 1 = layer.columnUpper view row := by
  simp only [columnUpper]
  omega

/-- A one-unit drop in consecutive row lengths forces stable lower endpoints. -/
theorem columnLower_stable_of_rowLength_drop
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper view)
    (hdrop : layer.rowLength view (row + 1) + 1 =
      layer.rowLength view row) :
    layer.columnLower view (row + 1) = layer.columnLower view row := by
  have hlower := columnLower_step layer view row
  have hupper := columnUpper_step layer view row
  have hcurrentBounds : layer.rowLower view ≤ row ∧
      row ≤ layer.rowUpper view := ⟨hrowLower, by omega⟩
  have hnextBounds : layer.rowLower view ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper view := ⟨by omega, hrowUpper⟩
  simp [rowLength, hcurrentBounds, hnextBounds] at hdrop
  rcases hlower with hlower | hlower <;>
    rcases hupper with hupper | hupper <;> omega

/-- A one-unit rise in consecutive row lengths forces descending lower endpoints. -/
theorem columnLower_descending_of_rowLength_rise
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper view)
    (hrise : layer.rowLength view row + 1 =
      layer.rowLength view (row + 1)) :
    layer.columnLower view (row + 1) + 1 = layer.columnLower view row := by
  have hlower := columnLower_step layer view row
  have hupper := columnUpper_step layer view row
  have hcurrentBounds : layer.rowLower view ≤ row ∧
      row ≤ layer.rowUpper view := ⟨hrowLower, by omega⟩
  have hnextBounds : layer.rowLower view ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper view := ⟨by omega, hrowUpper⟩
  simp [rowLength, hcurrentBounds, hnextBounds] at hrise
  rcases hlower with hlower | hlower <;>
    rcases hupper with hupper | hupper <;> omega

theorem columnUpper_stable_of_equal_rowLength_and_lower_stable
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper view)
    (hcurrentColumns : layer.columnLower view row ≤ layer.columnUpper view row)
    (hnextColumns : layer.columnLower view (row + 1) ≤
      layer.columnUpper view (row + 1))
    (hlength : layer.rowLength view (row + 1) = layer.rowLength view row)
    (hlower : layer.columnLower view (row + 1) =
      layer.columnLower view row) :
    layer.columnUpper view (row + 1) = layer.columnUpper view row := by
  have hupper := columnUpper_step layer view row
  have hcurrentBounds : layer.rowLower view ≤ row ∧
      row ≤ layer.rowUpper view := ⟨hrowLower, by omega⟩
  have hnextBounds : layer.rowLower view ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper view := ⟨by omega, hrowUpper⟩
  simp [rowLength, hcurrentBounds, hnextBounds] at hlength
  rcases hupper with hupper | hupper <;> omega

theorem columnUpper_descending_of_equal_rowLength_and_lower_descending
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper view)
    (hcurrentColumns : layer.columnLower view row ≤ layer.columnUpper view row)
    (hnextColumns : layer.columnLower view (row + 1) ≤
      layer.columnUpper view (row + 1))
    (hlength : layer.rowLength view (row + 1) = layer.rowLength view row)
    (hlower : layer.columnLower view (row + 1) + 1 =
      layer.columnLower view row) :
    layer.columnUpper view (row + 1) + 1 = layer.columnUpper view row := by
  have hupper := columnUpper_step layer view row
  have hcurrentBounds : layer.rowLower view ≤ row ∧
      row ≤ layer.rowUpper view := ⟨hrowLower, by omega⟩
  have hnextBounds : layer.rowLower view ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper view := ⟨by omega, hrowUpper⟩
  simp [rowLength, hcurrentBounds, hnextBounds] at hlength
  rcases hupper with hupper | hupper <;> omega

theorem columnLower_not_stable_then_descending
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hstable : layer.columnLower view (row + 1) =
      layer.columnLower view row)
    (hdescending : layer.columnLower view (row + 2) + 1 =
      layer.columnLower view (row + 1)) : False := by
  simp only [columnLower] at hstable hdescending
  omega

theorem columnUpper_not_descending_then_stable
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hdescending : layer.columnUpper view (row + 1) + 1 =
      layer.columnUpper view row)
    (hstable : layer.columnUpper view (row + 2) =
      layer.columnUpper view (row + 1))
    (hpositive : 0 < layer.columnUpper view (row + 2)) : False := by
  simp only [columnUpper, Nat.min_def] at hdescending hstable hpositive
  split_ifs at hdescending hstable hpositive <;> omega

/-- A profile dropping by one in every step has the stable normalized shear. -/
theorem hasPositionShear_stable_of_profile_drop
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (profile : List Nat) (hprofile : layer.rowProfile view = profile)
    (hdrop : ∀ offset, offset + 1 < profile.length →
      profile.getD (offset + 1) 0 + 1 = profile.getD offset 0) :
    HasPositionShear layer view .stable := by
  intro row hrowLower hrowUpper
  let offset := row - layer.rowLower view
  have hrowRestore : layer.rowLower view + offset = row := by
    dsimp [offset]
    omega
  have hnextRestore : layer.rowLower view + (offset + 1) = row + 1 := by omega
  have hindex : offset < (layer.rowProfile view).length := by
    simp only [rowProfile, rowValues, List.length_map, List.length_range]
    omega
  have hnextIndex : offset + 1 < (layer.rowProfile view).length := by
    simp only [rowProfile, rowValues, List.length_map, List.length_range]
    omega
  have hcurrent := rowProfile_getD_offset layer view offset hindex
  have hnext := rowProfile_getD_offset layer view (offset + 1) hnextIndex
  rw [hprofile, hrowRestore] at hcurrent
  rw [hprofile, hnextRestore] at hnext
  have hprofileIndex : offset + 1 < profile.length := by simpa [hprofile] using hnextIndex
  exact columnLower_stable_of_rowLength_drop layer view row hrowLower
    (by omega) (by rw [← hcurrent, ← hnext]; exact hdrop offset hprofileIndex)

/-- A profile rising by one in every step has the descending normalized shear. -/
theorem hasPositionShear_descending_of_profile_rise
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (profile : List Nat) (hprofile : layer.rowProfile view = profile)
    (hrise : ∀ offset, offset + 1 < profile.length →
      profile.getD offset 0 + 1 = profile.getD (offset + 1) 0) :
    HasPositionShear layer view .descending := by
  intro row hrowLower hrowUpper
  let offset := row - layer.rowLower view
  have hrowRestore : layer.rowLower view + offset = row := by
    dsimp [offset]
    omega
  have hnextRestore : layer.rowLower view + (offset + 1) = row + 1 := by omega
  have hindex : offset < (layer.rowProfile view).length := by
    simp only [rowProfile, rowValues, List.length_map, List.length_range]
    omega
  have hnextIndex : offset + 1 < (layer.rowProfile view).length := by
    simp only [rowProfile, rowValues, List.length_map, List.length_range]
    omega
  have hcurrent := rowProfile_getD_offset layer view offset hindex
  have hnext := rowProfile_getD_offset layer view (offset + 1) hnextIndex
  rw [hprofile, hrowRestore] at hcurrent
  rw [hprofile, hnextRestore] at hnext
  have hprofileIndex : offset + 1 < profile.length := by simpa [hprofile] using hnextIndex
  exact columnLower_descending_of_rowLength_rise layer view row hrowLower
    (by omega) (by rw [← hcurrent, ← hnext]; exact hrise offset hprofileIndex)

/-- Three equal rows can occur in either mirror shear, but cannot switch
between the two shears inside the displayed profile. -/
theorem hasPositionShear_of_profile_three_equal
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (size : Nat)
    (hsize : 1 < size)
    (hprofile : layer.rowProfile view = [size, size, size]) :
    HasPositionShear layer view .stable ∨
      HasPositionShear layer view .descending := by
  have hlength := congrArg List.length hprofile
  simp only [rowProfile, rowValues, List.length_map, List.length_range,
    List.length_cons, List.length_nil] at hlength
  have hupper : layer.rowLower view + 2 = layer.rowUpper view := by omega
  have hindex0 : 0 < (layer.rowProfile view).length := by rw [hprofile]; norm_num
  have hindex1 : 1 < (layer.rowProfile view).length := by rw [hprofile]; norm_num
  have hindex2 : 2 < (layer.rowProfile view).length := by rw [hprofile]; norm_num
  have hrowLength0 := rowProfile_getD_offset layer view 0 hindex0
  have hrowLength1 := rowProfile_getD_offset layer view 1 hindex1
  have hrowLength2 := rowProfile_getD_offset layer view 2 hindex2
  rw [hprofile] at hrowLength0 hrowLength1 hrowLength2
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add,
    Nat.add_zero] at hrowLength0 hrowLength1 hrowLength2
  have hrowLength0' :
      layer.rowLength view (layer.rowLower view) = size := hrowLength0.symm
  have hrowLength1' :
      layer.rowLength view (layer.rowLower view + 1) = size := hrowLength1.symm
  have hrowLength2' :
      layer.rowLength view (layer.rowLower view + 2) = size := by
    simpa [Nat.add_assoc] using hrowLength2.symm
  have hcolumn0 : layer.columnLower view (layer.rowLower view) ≤
      layer.columnUpper view (layer.rowLower view) := by
    have hbounds : layer.rowLower view ≤ layer.rowLower view ∧
        layer.rowLower view ≤ layer.rowUpper view := ⟨le_rfl, by omega⟩
    simp [rowLength, hbounds] at hrowLength0'
    omega
  have hcolumn1 : layer.columnLower view (layer.rowLower view + 1) ≤
      layer.columnUpper view (layer.rowLower view + 1) := by
    have hbounds : layer.rowLower view ≤ layer.rowLower view + 1 ∧
        layer.rowLower view + 1 ≤ layer.rowUpper view := ⟨by omega, by omega⟩
    simp [rowLength, hbounds] at hrowLength1'
    omega
  have hcolumn2 : layer.columnLower view (layer.rowLower view + 2) ≤
      layer.columnUpper view (layer.rowLower view + 2) := by
    have hbounds : layer.rowLower view ≤ layer.rowLower view + 2 ∧
        layer.rowLower view + 2 ≤ layer.rowUpper view := ⟨by omega, by omega⟩
    simp [rowLength, hbounds] at hrowLength2'
    omega
  have hlower0 := columnLower_step layer view (layer.rowLower view)
  have hlower1 := columnLower_step layer view (layer.rowLower view + 1)
  rcases hlower0 with hlower0 | hlower0 <;>
    rcases hlower1 with hlower1 | hlower1
  · apply Or.inl
    intro row hrowLower hrowUpper
    have hrow : row = layer.rowLower view ∨
        row = layer.rowLower view + 1 := by omega
    rcases hrow with rfl | rfl
    · exact hlower0
    · simpa [Nat.add_assoc] using hlower1
  · exact False.elim
      (columnLower_not_stable_then_descending layer view
        (layer.rowLower view) hlower0 (by simpa [Nat.add_assoc] using hlower1))
  · have hupper0 :=
      columnUpper_descending_of_equal_rowLength_and_lower_descending
        layer view (layer.rowLower view) (by omega) (by omega)
        hcolumn0 hcolumn1 (hrowLength1'.trans hrowLength0'.symm) hlower0
    have hupper1 :=
      columnUpper_stable_of_equal_rowLength_and_lower_stable
        layer view (layer.rowLower view + 1) (by omega) (by omega)
        hcolumn1 (by simpa [Nat.add_assoc] using hcolumn2)
        (by simpa [Nat.add_assoc] using hrowLength2'.trans hrowLength1'.symm) hlower1
    exact False.elim
      (columnUpper_not_descending_then_stable layer view
        (layer.rowLower view) hupper0 (by simpa [Nat.add_assoc] using hupper1)
        (by
          have := hrowLength2'
          have hbounds : layer.rowLower view ≤ layer.rowLower view + 2 ∧
              layer.rowLower view + 2 ≤ layer.rowUpper view := ⟨by omega, by omega⟩
          simp [rowLength, hbounds] at this
          omega))
  · apply Or.inr
    intro row hrowLower hrowUpper
    have hrow : row = layer.rowLower view ∨
        row = layer.rowLower view + 1 := by omega
    rcases hrow with rfl | rfl
    · exact hlower0
    · simpa [Nat.add_assoc] using hlower1

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
