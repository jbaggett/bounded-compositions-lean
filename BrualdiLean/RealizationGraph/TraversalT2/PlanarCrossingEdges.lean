/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelectionCuts
import Mathlib.Tactic

/-! # Traversal T2: crossing edges at separating cuts -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

theorem unitTransfer_gain_zero_loss_one
    (layer : BoundedCompositionLayer) (split column residual : Nat)
    (hdimension : layer.dimension = 3) (hcolumn : 0 < column) :
    layer.UnitTransfer [split, column, residual]
      [split + 1, column - 1, residual] := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨0, by simp [hdimension], 1, by simp [hdimension],
    ⟨⟨by omega, by simp [coordinate]⟩, ?_⟩, ?_⟩
  · simp [coordinate]
    omega
  · intro current hcurrent
    simp only [List.mem_range] at hcurrent
    rw [hdimension] at hcurrent
    interval_cases current <;> simp [coordinate]

theorem unitTransfer_gain_zero_loss_two
    (layer : BoundedCompositionLayer) (split column residual : Nat)
    (hdimension : layer.dimension = 3) (hresidual : 0 < residual) :
    layer.UnitTransfer [split, column, residual]
      [split + 1, column, residual - 1] := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨0, by simp [hdimension], 2, by simp [hdimension],
    ⟨⟨by omega, by simp [coordinate]⟩, ?_⟩, ?_⟩
  · simp [coordinate]
    omega
  · intro current hcurrent
    simp only [List.mem_range] at hcurrent
    rw [hdimension] at hcurrent
    interval_cases current <;> simp [coordinate]

theorem exists_crossing_edge_at_coordinate_zero
    (layer : BoundedCompositionLayer) (lowerWitness : Vertex) (cut : Nat)
    (hdimension : layer.dimension = 3)
    (hlowerWitness : layer.IsVertex lowerWitness)
    (hlowerSide : layer.coordinate lowerWitness 0 ≤ cut)
    (hcutRank : cut < layer.rank)
    (hcutCapacity : cut < layer.capacity 0) :
    ∃ lowerInterface upperInterface : Vertex,
      layer.Adjacent lowerInterface upperInterface ∧
      layer.coordinate lowerInterface 0 = cut ∧
      layer.coordinate upperInterface 0 = cut + 1 := by
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  have hlowerCoordinates :=
    (isVertex_iff_of_three_capacities
      layer lowerWitness a b c hcapacities).1 hlowerWitness
  rcases hlowerCoordinates with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  have hxCut : x ≤ cut := by
    simpa [coordinate] using hlowerSide
  have hcutA : cut < a := by
    simpa [capacity, hcapacities] using hcutCapacity
  let remainder := layer.rank - cut
  let column := min b remainder
  let residual := remainder - column
  have hcutLeRank : cut ≤ layer.rank := by omega
  have hremainderPositive : 0 < remainder := by
    simp [remainder]
    omega
  have hremainderLe : remainder ≤ b + c := by
    simp [remainder]
    omega
  have hcolumnLeB : column ≤ b := by
    exact min_le_left _ _
  have hcolumnLeRemainder : column ≤ remainder := by
    exact min_le_right _ _
  have hresidualLeC : residual ≤ c := by
    by_cases hremainderB : remainder ≤ b
    · simp [column, residual, min_eq_right hremainderB]
    · have hbRemainder : b ≤ remainder := by omega
      simp [column, residual, min_eq_left hbRemainder]
      omega
  have hlowerVertex : layer.IsVertex [cut, column, residual] :=
    (isVertex_iff_of_three_capacities
      layer [cut, column, residual] a b c hcapacities).2
      ⟨cut, by omega, column, hcolumnLeB, residual, hresidualLeC,
        rfl, by simp [remainder, residual]; omega⟩
  by_cases hcolumnPositive : 0 < column
  · have hupperVertex :
        layer.IsVertex [cut + 1, column - 1, residual] :=
      (isVertex_iff_of_three_capacities
        layer [cut + 1, column - 1, residual] a b c hcapacities).2
        ⟨cut + 1, by omega, column - 1, by omega,
          residual, hresidualLeC, rfl,
          by simp [remainder, residual]; omega⟩
    refine ⟨[cut, column, residual], [cut + 1, column - 1, residual],
      ⟨hlowerVertex, hupperVertex, Or.inl ?_⟩, by simp [coordinate],
      by simp [coordinate]⟩
    exact unitTransfer_gain_zero_loss_one layer cut column residual
      hdimension hcolumnPositive
  · have hcolumnZero : column = 0 := by omega
    have hresidualPositive : 0 < residual := by
      simpa [residual, hcolumnZero] using hremainderPositive
    have hupperVertex :
        layer.IsVertex [cut + 1, column, residual - 1] :=
      (isVertex_iff_of_three_capacities
        layer [cut + 1, column, residual - 1] a b c hcapacities).2
        ⟨cut + 1, by omega, column, hcolumnLeB,
          residual - 1, by omega, rfl,
          by simp [remainder, residual]; omega⟩
    refine ⟨[cut, column, residual], [cut + 1, column, residual - 1],
      ⟨hlowerVertex, hupperVertex, Or.inl ?_⟩, by simp [coordinate],
      by simp [coordinate]⟩
    exact unitTransfer_gain_zero_loss_two layer cut column residual
      hdimension hresidualPositive

private def splittingView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem splittingView_rowCoordinate (coordinate : Nat)
    (hcoordinate : coordinate < 3) :
    (splittingView coordinate).rowCoordinate = coordinate := by
  interval_cases coordinate <;> rfl

theorem exists_crossing_edge_of_separates
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    ∃ lowerInterface upperInterface : Vertex,
      cut.CrossingEdge lowerInterface upperInterface := by
  have hcoordinate : cut.coordinate < 3 := by
    simpa [hdimension] using cut.coordinate_lt_dimension
  let view := splittingView cut.coordinate
  have hrowCoordinate : view.rowCoordinate = cut.coordinate :=
    splittingView_rowCoordinate cut.coordinate hcoordinate
  have hlowerPermuted :
      (layer.permute view).IsVertex (view.permuteWord lowerTerminal) :=
    isVertex_permuteWord layer view lowerTerminal hdimension hseparates.1.1
  have hlowerSidePermuted :
      (layer.permute view).coordinate (view.permuteWord lowerTerminal) 0 ≤ cut.cut := by
    rw [coordinate_permuteWord layer view lowerTerminal 0 (by omega),
      show view.toDisplayedIndex 0 = view.rowCoordinate by
        simp [OrderedPlanarView.toDisplayedIndex],
      hrowCoordinate]
    exact hseparates.1.2
  have hcutRank : cut.cut < (layer.permute view).rank := by
    simpa using cut.cut_lt_rank_of_separates lowerTerminal upperTerminal hseparates
  have hcutCapacity : cut.cut < (layer.permute view).capacity 0 := by
    simpa [hrowCoordinate] using cut.cut_lt_capacity
  rcases exists_crossing_edge_at_coordinate_zero
    (layer.permute view) (view.permuteWord lowerTerminal) cut.cut
    (by simp) hlowerPermuted hlowerSidePermuted hcutRank hcutCapacity with
    ⟨permutedLower, permutedUpper, hadjacent, hlowerCoordinate,
      hupperCoordinate⟩
  let lowerInterface := view.restoreWord permutedLower
  let upperInterface := view.restoreWord permutedUpper
  have hlowerLength : permutedLower.length = 3 := by
    simpa using (layer.permute view).isVertex_length permutedLower hadjacent.1
  have hupperLength : permutedUpper.length = 3 := by
    simpa using (layer.permute view).isVertex_length permutedUpper hadjacent.2.1
  have hlowerVertex : layer.IsVertex lowerInterface :=
    isVertex_restoreWord layer view permutedLower hdimension hadjacent.1
  have hupperVertex : layer.IsVertex upperInterface :=
    isVertex_restoreWord layer view permutedUpper hdimension hadjacent.2.1
  have hlowerPermute : view.permuteWord lowerInterface = permutedLower :=
    view.permuteWord_restoreWord permutedLower hlowerLength
  have hupperPermute : view.permuteWord upperInterface = permutedUpper :=
    view.permuteWord_restoreWord permutedUpper hupperLength
  have hlowerOriginalLength :=
    (layer.isVertex_length lowerInterface hlowerVertex).trans hdimension
  have hupperOriginalLength :=
    (layer.isVertex_length upperInterface hupperVertex).trans hdimension
  have horiginalAdjacent : layer.Adjacent lowerInterface upperInterface := by
    apply (adjacent_permuteWord_iff layer view lowerInterface upperInterface
      hdimension hlowerOriginalLength hupperOriginalLength).1
    simpa [hlowerPermute, hupperPermute] using hadjacent
  refine ⟨lowerInterface, upperInterface, horiginalAdjacent, ?_, ?_⟩
  · have htransport := coordinate_permuteWord
      layer view lowerInterface 0 (by omega)
    rw [hlowerPermute,
      show view.toDisplayedIndex 0 = view.rowCoordinate by
        simp [OrderedPlanarView.toDisplayedIndex],
      hrowCoordinate] at htransport
    exact htransport.symm.trans hlowerCoordinate
  · have htransport := coordinate_permuteWord
      layer view upperInterface 0 (by omega)
    rw [hupperPermute,
      show view.toDisplayedIndex 0 = view.rowCoordinate by
        simp [OrderedPlanarView.toDisplayedIndex],
      hrowCoordinate] at htransport
    exact htransport.symm.trans hupperCoordinate

theorem exists_oriented_first_cut_crossing_edge
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    ∃ lowerTerminal upperTerminal : Vertex,
      ∃ cut : LayerCut layer,
        ∃ lowerInterface upperInterface : Vertex,
          ((lowerTerminal = left ∧ upperTerminal = right) ∨
            (lowerTerminal = right ∧ upperTerminal = left)) ∧
          cut.Separates lowerTerminal upperTerminal ∧
          cut.CrossingEdge lowerInterface upperInterface := by
  rcases exists_oriented_first_terminal_cut
    layer left right hdimension hleft hright hne with
    ⟨lowerTerminal, upperTerminal, cut, horientation, _, hseparates⟩
  rcases exists_crossing_edge_of_separates
    layer cut lowerTerminal upperTerminal hdimension hseparates with
    ⟨lowerInterface, upperInterface, hcrossing⟩
  exact ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    horientation, hseparates, hcrossing⟩

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
