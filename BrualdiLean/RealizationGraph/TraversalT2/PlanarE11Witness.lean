/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCornerSelection
import BrualdiLean.RealizationGraph.TraversalT2.PlanarChart
import Mathlib.Tactic

/-! # Traversal T2: E11 witness arithmetic

This module isolates the endpoint and obstruction arithmetic used by the two
ordered E11 cut candidates.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- Bad* is insensitive to terminal order. -/
theorem e11_not_badStar_swap
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hbad : ¬ layer.BadStar source target) :
    ¬ layer.BadStar target source := by
  intro hswap
  apply hbad
  rcases hswap with hcorridor | hsmall
  · left
    rcases hcorridor with
      ⟨hd, ht, hs, hne, view, hview, hrow, hlower, hupper, hlength, hall⟩
    refine ⟨hd, hs, ht, hne.symm, view, hview, hrow.symm, ?_, ?_, ?_, ?_⟩
    · simpa [hrow] using hlower
    · simpa [hrow] using hupper
    · simpa [hrow] using hlength
    · intro vertex
      simpa [hrow, or_comm] using hall vertex
  · right
    rcases hsmall with
      ⟨hd, ht, hs, hne, hadj, view, hview, literal, hliteral, hmatch⟩
    refine ⟨hd, hs, ht, hne.symm, ?_, view, hview, literal, hliteral, ?_⟩
    · intro hsourceTarget
      exact hadj (adjacent_symm_t2 hsourceTarget)
    · rcases hmatch with ⟨hprofile, hpositions | hpositions⟩
      · exact ⟨hprofile, Or.inr ⟨hpositions.2, hpositions.1⟩⟩
      · exact ⟨hprofile, Or.inl ⟨hpositions.2, hpositions.1⟩⟩

/-- When both E11 moves point toward the same pair of coordinate extremes,
an internal common residual slice is the complete two-vertex corridor. -/
theorem e11_badStar_of_same_side_internal_residual
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hsameSide :
      (layer.coordinate source 0 = layer.t0 0 ∧
        layer.coordinate target 1 = layer.t0 1) ∨
      (layer.coordinate target 0 = layer.t1 0 ∧
        layer.coordinate source 1 = layer.t1 1))
    (hresidualPositive : 0 < layer.coordinate source 2)
    (hresidualBelow : layer.coordinate source 2 < layer.capacity 2) :
    layer.BadStar source target := by
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    coordinate] at htemplate
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hsameSide
  simp [coordinate, capacity, hcapacities] at hresidualPositive hresidualBelow
  have huEq : u = x + 1 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w := htemplate.1.2.2
  subst u
  subst y
  subst w
  left
  let displayed := layer.permute OrderedPlanarView.view201
  have hd : displayed.dimension = 3 := by simp [displayed]
  have hsd : displayed.IsVertex [z, x, v + 1] := by
    simpa [displayed] using
      (isVertex_permuteWord layer .view201 [x, v + 1, z]
        hdimension hsource)
  have htd : displayed.IsVertex [z, x + 1, v] := by
    simpa [displayed] using
      (isVertex_permuteWord layer .view201 [x + 1, v, z]
        hdimension htarget)
  have hrowBounds := isVertex_planar_bounds displayed .view012
    [z, x, v + 1] hd hsd
  have hlowerEq : displayed.rowLowerEndpoint z = [z, x, v + 1] := by
    symm
    apply eq_rowLowerEndpoint_of_coordinates displayed [z, x, v + 1] z
      hd hsd (by simp)
    simp [displayed, permute, OrderedPlanarView.permuteWord, coordinate,
      columnLower, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
    rcases hsameSide with hsameSide | hsameSide <;> omega
  have hupperEq : displayed.rowUpperEndpoint z = [z, x + 1, v] := by
    symm
    apply eq_rowUpperEndpoint_of_coordinates displayed [z, x + 1, v] z
      hd htd (by simp)
    simp [displayed, permute, OrderedPlanarView.permuteWord, coordinate,
      columnUpper, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate]
    rcases hsameSide with hsameSide | hsameSide <;> omega
  have hcorridor : displayed.Corridor
      [z, x, v + 1] [z, x + 1, v] := by
    rw [← hlowerEq, ← hupperEq]
    apply corridor_rowEndpoints_of_internal_length_two displayed z hd
    · simp [displayed, permute, OrderedPlanarView.permuteWord,
        rowLower, capacity, hcapacities,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
      rcases hsameSide with hsameSide | hsameSide <;> omega
    · simp [displayed, permute, OrderedPlanarView.permuteWord,
        rowUpper, capacity, hcapacities,
        OrderedPlanarView.rowCoordinate]
      rcases hsameSide with hsameSide | hsameSide <;> omega
    · simp [rowLength]
      change displayed.rowLower .view012 ≤ z ∧
        z ≤ displayed.rowUpper .view012 ∧ _ at hrowBounds
      rw [if_pos ⟨hrowBounds.1, hrowBounds.2.1⟩]
      simp [displayed, permute, OrderedPlanarView.permuteWord,
        columnLower, columnUpper, capacity, hcapacities,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
      rcases hsameSide with hsameSide | hsameSide <;> omega
  exact (corridor_permuteWord_iff layer .view201 [x, v + 1, z]
    [x + 1, v, z] hdimension hsource htarget).1
    (by simpa using hcorridor)

/-- Pure chart arithmetic for the crossed endpoint orientation between two
consecutive rows. -/
theorem e11_upper_to_next_lower_monotone
    (b c remaining v z : Nat)
    (hsource : v + 1 = remaining - c ∧
      z = remaining - (remaining - c))
    (htarget : v = min b (remaining - 1) ∧
      z = remaining - 1 - min b (remaining - 1)) :
    remaining - 1 - c ≤ min b remaining ∧
      remaining - 1 - (remaining - 1 - c) ≤
        remaining - min b remaining := by
  by_cases hcurrent : b ≤ remaining <;>
    by_cases hnext : b ≤ remaining - 1
  all_goals simp [min_def, hcurrent, hnext] at hsource htarget ⊢
  all_goals omega

theorem e11_rowUpper_step_monotone (b remaining : Nat) :
    min b (remaining - 1) ≤ min b remaining ∧
      remaining - 1 - min b (remaining - 1) ≤
        remaining - min b remaining := by
  by_cases hcurrent : b ≤ remaining <;>
    by_cases hnext : b ≤ remaining - 1
  all_goals simp [min_def, hcurrent, hnext]
  all_goals omega

theorem e11_rowLower_step_monotone (c remaining : Nat) :
    remaining - 1 - c ≤ remaining - c ∧
      remaining - 1 - (remaining - 1 - c) ≤
        remaining - (remaining - c) := by
  omega

theorem e11_next_upper_to_lower_monotone
    (b c remaining v z : Nat)
    (hsource : v + 1 = min b remaining ∧
      z = remaining - min b remaining)
    (htarget : v = remaining - 1 - c ∧
      z = remaining - 1 - (remaining - 1 - c))
    (hboundary : z = 0 ∨ z = c) :
    min b (remaining - 1) ≤ remaining - c ∧
      remaining - 1 - min b (remaining - 1) ≤
        remaining - (remaining - c) := by
  rcases hboundary with rfl | rfl
  all_goals
    by_cases hcurrent : b ≤ remaining <;>
      by_cases hnext : b ≤ remaining - 1
  all_goals simp [min_def, hcurrent, hnext] at hsource htarget ⊢
  all_goals omega

/-- Two componentwise-monotone points on consecutive constant-sum rows differ
by exactly one of the two forward rail moves. -/
theorem e11_consecutive_row_rail
    (x column residual desiredColumn desiredResidual rank : Nat)
    (hlowerSum : x + column + residual = rank)
    (hupperSum : x + 1 + desiredColumn + desiredResidual = rank)
    (hmono : desiredColumn ≤ column ∧ desiredResidual ≤ residual) :
    (0 < column ∧ desiredColumn = column - 1 ∧
      desiredResidual = residual) ∨
    (0 < residual ∧ desiredColumn = column ∧
      desiredResidual = residual - 1) := by
  omega

/-- At the double-upper E11 corner, the endpoint opposite an upper-row
terminal has a reverse rail neighbor distinct from the lower terminal. -/
theorem e11_reverse_rail_of_upper_target
    (a b c x v z rank : Nat)
    (_ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (_hx : x ≤ a) (_hv : v ≤ b) (hz : z ≤ c)
    (hsourceSum : x + (v + 1) + z = rank)
    (htargetSum : x + 1 + v + z = rank)
    (hfirstUpper : x + 1 = min a rank)
    (hnotFirstLower : x ≠ rank - (b + c))
    (hsecondUpper : v + 1 = min b rank)
    (hboundary : z = 0 ∨ z = c)
    (htargetUpper : v = min b (rank - (x + 1)) ∧
      z = rank - (x + 1) - min b (rank - (x + 1))) :
    let column := rank - (x + 1) - c
    let residual := rank - (x + 1) - column
    (column < b ∧
      ([x, column + 1, residual] : Vertex) ≠ [x, v + 1, z]) ∨
    (residual < c ∧
      ([x, column, residual + 1] : Vertex) ≠ [x, v + 1, z]) := by
  dsimp
  simp
  rcases hboundary with rfl | rfl
  all_goals
    by_cases hab : a ≤ rank <;>
      by_cases hbr : b ≤ rank <;>
        by_cases hrowb : b ≤ rank - (x + 1)
  all_goals simp [min_def, hab, hbr, hrowb] at hfirstUpper hsecondUpper htargetUpper ⊢
  all_goals omega

/-- The reverse-rail choice in the opposite endpoint orientation. -/
theorem e11_reverse_rail_of_lower_target
    (a b c x v z rank : Nat)
    (_ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (_hx : x ≤ a) (_hv : v ≤ b) (hz : z ≤ c)
    (hsourceSum : x + (v + 1) + z = rank)
    (htargetSum : x + 1 + v + z = rank)
    (hfirstUpper : x + 1 = min a rank)
    (hnotFirstLower : x ≠ rank - (b + c))
    (hsecondUpper : v + 1 = min b rank)
    (hboundary : z = 0 ∨ z = c)
    (htargetLower : v = rank - (x + 1) - c ∧
      z = rank - (x + 1) - (rank - (x + 1) - c)) :
    let column := min b (rank - (x + 1))
    let residual := rank - (x + 1) - column
    (column < b ∧
      ([x, column + 1, residual] : Vertex) ≠ [x, v + 1, z]) ∨
    (residual < c ∧
      ([x, column, residual + 1] : Vertex) ≠ [x, v + 1, z]) := by
  dsimp
  simp
  rcases hboundary with rfl | rfl
  all_goals
    by_cases hab : a ≤ rank <;>
      by_cases hbr : b ≤ rank <;>
        by_cases hrowb : b ≤ rank - (x + 1)
  all_goals simp [min_def, hab, hbr, hrowb] at hfirstUpper hsecondUpper htargetLower ⊢
  all_goals omega

/-- At the lower-extremal first E11 cut, Bad*-negativity forces the lower
terminal to be one of the two explicit endpoints of its collapsed row. -/
theorem e11_source_endpoint_of_first_lower
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hfirstLower : layer.coordinate source 0 = layer.t0 0) :
    source = layer.rowLowerEndpoint (layer.coordinate source 0) ∨
      source = layer.rowUpperEndpoint (layer.coordinate source 0) := by
  have htemplateFull := htemplate
  have hfirstLowerFull := hfirstLower
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    coordinate] at htemplate
  simp [coordinate, t0, totalCapacity, capacity, hcapacities] at hfirstLower
  have huEq : u = x + 1 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w := htemplate.1.2.2
  subst u
  subst y
  subst w
  have hsecond := htemplate.2.2
  simp [t0, t1, totalCapacity, capacity] at hsecond
  rcases hsecond with hsecondLower | hsecondUpper
  · by_cases hzTop : z = c
    · left
      apply eq_rowLowerEndpoint_of_coordinates layer [x, v + 1, z] x
        hdimension hsource (by simp [coordinate])
      simp [coordinate, columnLower, capacity, hcapacities,
        OrderedPlanarView.residualCoordinate]
      omega
    · by_cases hzZero : z = 0
      · right
        apply eq_rowUpperEndpoint_of_coordinates layer [x, v + 1, z] x
          hdimension hsource (by simp [coordinate])
        simp [coordinate, columnUpper, capacity, hcapacities,
          OrderedPlanarView.columnCoordinate]
        omega
      · exfalso
        apply hbad
        exact e11_badStar_of_same_side_internal_residual layer
          [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
          (by simpa using htemplateFull)
          (Or.inl ⟨by simpa using hfirstLowerFull, by
            simpa [coordinate, t0, totalCapacity, capacity, hcapacities] using
              hsecondLower⟩)
          (by simp [coordinate]; omega)
          (by simp [coordinate, capacity, hcapacities]; omega)
  · right
    apply eq_rowUpperEndpoint_of_coordinates layer [x, v + 1, z] x
      hdimension hsource (by simp [coordinate])
    simp [coordinate, columnUpper, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate]
    omega

/-- At the upper-extremal first E11 cut, Bad*-negativity forces the upper
terminal to be one of the two explicit endpoints of its collapsed row. -/
theorem e11_target_endpoint_of_first_upper
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hfirstUpper : layer.coordinate target 0 = layer.t1 0) :
    target = layer.rowLowerEndpoint (layer.coordinate target 0) ∨
      target = layer.rowUpperEndpoint (layer.coordinate target 0) := by
  have htemplateFull := htemplate
  have hfirstUpperFull := hfirstUpper
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    coordinate] at htemplate
  simp [coordinate, t1, capacity, hcapacities] at hfirstUpper
  have huEq : u = x + 1 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w := htemplate.1.2.2
  subst u
  subst y
  subst w
  rw [huEq] at htarget hbad htemplateFull hfirstUpperFull ⊢
  have hsecond := htemplate.2.2
  simp [t0, t1, totalCapacity, capacity] at hsecond
  rcases hsecond with hsecondLower | hsecondUpper
  · left
    apply eq_rowLowerEndpoint_of_coordinates layer [x + 1, v, z] (x + 1)
      hdimension htarget (by simp [coordinate])
    simp [coordinate, columnLower, capacity, hcapacities,
      OrderedPlanarView.residualCoordinate]
    omega
  · by_cases hzTop : z = c
    · left
      apply eq_rowLowerEndpoint_of_coordinates layer [x + 1, v, z] (x + 1)
        hdimension htarget (by simp [coordinate])
      simp [coordinate, columnLower, capacity, hcapacities,
        OrderedPlanarView.residualCoordinate]
      omega
    · by_cases hzZero : z = 0
      · right
        apply eq_rowUpperEndpoint_of_coordinates layer [x + 1, v, z] (x + 1)
          hdimension htarget (by simp [coordinate])
        simp [coordinate, columnUpper, capacity, hcapacities,
          OrderedPlanarView.columnCoordinate]
        omega
      · exfalso
        apply hbad
        exact e11_badStar_of_same_side_internal_residual layer
          [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
          (by simpa using htemplateFull)
          (Or.inr ⟨by simpa using hfirstUpperFull, by
            simpa [coordinate, t1, capacity, hcapacities] using
              hsecondUpper⟩)
          (by simp [coordinate]; omega)
          (by simp [coordinate, capacity, hcapacities]; omega)

/-- A complete witness using the first displayed coordinate and the fixed
E11 endpoint orientation. -/
def E11FirstCutWitness (layer : BoundedCompositionLayer)
    (source target : Vertex) : Prop :=
  ∃ cut : LayerCut layer,
    ∃ lowerInterface upperInterface : Vertex,
      cut.coordinate = 0 ∧
      cut.cut = layer.coordinate source 0 ∧
      cut.Separates source target ∧
      cut.CrossingEdge lowerInterface upperInterface ∧
      cut.lowerLayer.DegenerateAwarePair source lowerInterface ∧
      cut.upperLayer.DegenerateAwarePair
        (cut.translateUpper upperInterface) (cut.translateUpper target)

set_option maxHeartbeats 1000000 in
/-- The coordinate-zero candidate succeeds whenever its lower terminal is at
the lower attainable extreme.  The only apparent two-rail failure is the
same-side internal residual corridor, excluded by `hbad`. -/
theorem e11FirstCutWitness_of_first_lower
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hfirstLower : layer.coordinate source 0 = layer.t0 0) :
    E11FirstCutWitness layer source target := by
  have hsourceEndpoint := e11_source_endpoint_of_first_lower layer source target
    hpositive hdimension hsource htarget hbad htemplate hfirstLower
  have htemplateFull := htemplate
  have hfirstLowerFull := hfirstLower
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    coordinate] at htemplate
  have huEq : u = x + 1 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w := htemplate.1.2.2
  subst u
  subst y
  subst w
  have hcutCapacity : x < a := by omega
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by omega
      cut := x
      cut_lt_capacity := by
        simpa [capacity, hcapacities] using hcutCapacity }
  have hseparates : current.Separates [x, v + 1, z] [x + 1, v, z] := by
    exact ⟨⟨hsource, by simp [current, coordinate]⟩,
      ⟨htarget, by simp [current, coordinate]⟩⟩
  have hcutLower : current.cut = layer.t0 0 := by
    simpa [current, coordinate] using hfirstLowerFull
  have hfirstLowerNorm : x = layer.rank - (b + c) := by
    simpa [coordinate, t0, totalCapacity, capacity, hcapacities,
      Nat.add_assoc] using hfirstLowerFull
  have hrowBounds := isVertex_planar_bounds layer .view012 [x, v + 1, z]
    hdimension hsource
  have hrowLower : layer.rowLower .view012 ≤ x := by
    simpa using hrowBounds.1
  have hrowUpper : x ≤ layer.rowUpper .view012 := by
    simpa using hrowBounds.2.1
  have hlowerVertex := rowLowerEndpoint_isVertex layer x hdimension
    hrowLower hrowUpper
  have hupperVertex := rowUpperEndpoint_isVertex layer x hdimension
    hrowLower hrowUpper
  have hsecond := htemplate.2.2
  simp [t0, t1, totalCapacity, capacity] at hsecond
  have hzBoundaryOfSecondLower
      (hsecondLower : v = layer.rank - (a + (b + c) - b)) :
      z = 0 ∨ z = c := by
    by_contra hinterior
    apply hbad
    exact e11_badStar_of_same_side_internal_residual layer
      [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
      (by simpa using htemplateFull)
      (Or.inl ⟨by simpa using hfirstLowerFull, by
        simpa [coordinate, t0, totalCapacity, capacity, hcapacities] using
          hsecondLower⟩)
      (by simp [coordinate]; omega)
      (by simp [coordinate, capacity, hcapacities]; omega)
  rcases hsourceEndpoint with hsourceLower | hsourceUpper
  · let lowerInterface := layer.rowUpperEndpoint x
    have hsourceLowerNorm :
        v + 1 = layer.rank - x - c ∧
          z = layer.rank - x - (layer.rank - x - c) := by
      simpa [coordinate, rowLowerEndpoint, columnLower, capacity, hcapacities,
        OrderedPlanarView.residualCoordinate] using hsourceLower
    have hlowerDA : current.lowerLayer.DegenerateAwarePair
        [x, v + 1, z] lowerInterface := by
      have hDA :=
        lowerLayer_degenerateAwarePair_rowEndpoints_of_cut_eq_t0 layer current
          [x, v + 1, z] hdimension hpositive rfl hcutLower hsource (by simp [current])
      rw [hsourceLower]
      simpa [current, lowerInterface] using hDA
    let column := layer.coordinate lowerInterface 1
    let residual := layer.coordinate lowerInterface 2
    let upperOne : Vertex := [x + 1, column - 1, residual]
    let upperTwo : Vertex := [x + 1, column, residual - 1]
    have hlowerForm : lowerInterface = [x, column, residual] := by
      simp [lowerInterface, column, residual, rowUpperEndpoint]
    have hlowerKnown : layer.IsVertex [x, column, residual] := by
      rw [← hlowerForm]
      exact hupperVertex
    have hcolumnForm : column = min b (layer.rank - x) := by
      simp [column, lowerInterface, columnUpper, capacity,
        hcapacities, OrderedPlanarView.columnCoordinate]
    have hresidualForm : residual = layer.rank - x - min b (layer.rank - x) := by
      simp [residual, lowerInterface, rowUpperEndpoint, columnUpper, capacity,
        hcapacities, OrderedPlanarView.columnCoordinate]
    have hsumInterface : x + column + residual = layer.rank := by
      have hupperData := hupperVertex
      rw [isVertex_iff_forall₂] at hupperData
      simpa [lowerInterface, hlowerForm, Nat.add_assoc] using hupperData.2
    have hcolumnBound : column ≤ b := by
      have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
        lowerInterface 1 hdimension (by omega) hupperVertex
      simpa [column, capacity, hcapacities] using this
    have hresidualBound : residual ≤ c := by
      have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
        lowerInterface 2 hdimension (by omega) hupperVertex
      simpa [residual, capacity, hcapacities] using this
    by_cases hupperProper : x + 1 < layer.t1 0
    · have hchoice :
          (0 < column ∧ upperOne ≠ [x + 1, v, z]) ∨
          (0 < residual ∧ upperTwo ≠ [x + 1, v, z]) := by
        have hupperProperNorm : x + 1 < min a layer.rank := by
          simpa [t1, capacity, hcapacities] using hupperProper
        simp [upperOne, upperTwo]
        rcases hsecond with hsecondLower | hsecondUpper
        · rcases hzBoundaryOfSecondLower hsecondLower with rfl | rfl <;>
            omega
        · omega
      rcases hchoice with ⟨hcolumnPositive, hne⟩ |
          ⟨hresidualPositive, hne⟩
      · have hupperVertex' : layer.IsVertex upperOne := by
          apply (isVertex_iff_of_three_capacities layer upperOne a b c
            hcapacities).2
          simp [upperOne]
          omega
        have hedge : current.CrossingEdge lowerInterface upperOne := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_one layer x column residual current
            hdimension rfl rfl hlowerKnown
            hupperVertex' hcolumnPositive
        refine ⟨current, lowerInterface, upperOne, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        exact upperLayer_da_of_distinct_crossing_terminal_of_proper layer current
          lowerInterface upperOne [x + 1, v, z] hpositive hproper hdimension
          rfl (by simpa [current] using hupperProper) hedge htarget
          (by simp [current]) hne
      · have hupperVertex' : layer.IsVertex upperTwo := by
          apply (isVertex_iff_of_three_capacities layer upperTwo a b c
            hcapacities).2
          simp [upperTwo]
          omega
        have hedge : current.CrossingEdge lowerInterface upperTwo := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_two layer x column residual current
            hdimension rfl rfl hlowerKnown
            hupperVertex' hresidualPositive
        refine ⟨current, lowerInterface, upperTwo, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        exact upperLayer_da_of_distinct_crossing_terminal_of_proper layer current
          lowerInterface upperTwo [x + 1, v, z] hpositive hproper hdimension
          rfl (by simpa [current] using hupperProper) hedge htarget
          (by simp [current]) hne
    · have hfirstUpper : layer.coordinate [x + 1, v, z] 0 = layer.t1 0 := by
        simp [coordinate, t1, capacity, hcapacities] at hupperProper ⊢
        omega
      have hzBoundaryOfSecondUpper
          (hsecondUpper : v + 1 = min b layer.rank) : z = 0 ∨ z = c := by
        by_contra hinterior
        apply hbad
        exact e11_badStar_of_same_side_internal_residual layer
          [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
          (by simpa using htemplateFull)
          (Or.inr ⟨hfirstUpper, by
            simpa [coordinate, t1, capacity, hcapacities] using hsecondUpper⟩)
          (by simp [coordinate]; omega)
          (by simp [coordinate, capacity, hcapacities]; omega)
      have htargetEndpoint := e11_target_endpoint_of_first_upper layer
        [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget hbad
        (by simpa using htemplateFull) hfirstUpper
      have htargetBounds := isVertex_planar_bounds layer .view012
        [x + 1, v, z] hdimension htarget
      have hnextLowerVertex := rowLowerEndpoint_isVertex layer (x + 1)
        hdimension (by simpa using htargetBounds.1)
        (by simpa using htargetBounds.2.1)
      have hnextUpperVertex := rowUpperEndpoint_isVertex layer (x + 1)
        hdimension (by simpa using htargetBounds.1)
        (by simpa using htargetBounds.2.1)
      have hchoice :
          (0 < column ∧
            ((upperOne = layer.rowLowerEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowUpperEndpoint (x + 1)) ∨
              (upperOne = layer.rowUpperEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowLowerEndpoint (x + 1)))) ∨
          (0 < residual ∧
            ((upperTwo = layer.rowLowerEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowUpperEndpoint (x + 1)) ∨
              (upperTwo = layer.rowUpperEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowLowerEndpoint (x + 1)))) := by
        rcases htargetEndpoint with htargetLower | htargetUpper
        · have htargetLower' : [x + 1, v, z] =
              layer.rowLowerEndpoint (x + 1) := by simpa using htargetLower
          have htargetLowerNorm :
              v = layer.rank - (x + 1) - c ∧
                z = layer.rank - (x + 1) -
                  (layer.rank - (x + 1) - c) := by
            simpa [coordinate, rowLowerEndpoint, columnLower, capacity,
              hcapacities, OrderedPlanarView.residualCoordinate] using
                htargetLower
          let desired := layer.rowUpperEndpoint (x + 1)
          let desiredColumn := min b (layer.rank - (x + 1))
          let desiredResidual := layer.rank - (x + 1) - desiredColumn
          have hdesiredForm : desired =
              [x + 1, desiredColumn, desiredResidual] := by
            simp [desired, desiredColumn, desiredResidual, rowUpperEndpoint,
              columnUpper, capacity, hcapacities,
              OrderedPlanarView.columnCoordinate]
          have hdesiredSum : x + 1 + desiredColumn + desiredResidual =
              layer.rank := by
            have hdata := hnextUpperVertex
            rw [isVertex_iff_forall₂] at hdata
            simpa [desired, hdesiredForm, Nat.add_assoc] using hdata.2
          have hmono : desiredColumn ≤ column ∧ desiredResidual ≤ residual := by
            have hstep : layer.rank - (x + 1) = layer.rank - x - 1 := by
              omega
            rw [hcolumnForm, hresidualForm]
            dsimp [desiredColumn, desiredResidual]
            rw [hstep]
            exact e11_rowUpper_step_monotone b (layer.rank - x)
          have hrail :
              (0 < column ∧ desired = upperOne) ∨
                (0 < residual ∧ desired = upperTwo) := by
            simpa [upperOne, upperTwo, hdesiredForm] using
              (e11_consecutive_row_rail x column residual desiredColumn
                desiredResidual layer.rank hsumInterface hdesiredSum hmono)
          rcases hrail with ⟨hpositive, hdesired⟩ | ⟨hpositive, hdesired⟩
          · exact Or.inl ⟨hpositive, Or.inr
              ⟨hdesired.symm, htargetLower'⟩⟩
          · exact Or.inr ⟨hpositive, Or.inr
              ⟨hdesired.symm, htargetLower'⟩⟩
        · have htargetUpper' : [x + 1, v, z] =
              layer.rowUpperEndpoint (x + 1) := by simpa using htargetUpper
          have htargetUpperNorm :
              v = min b (layer.rank - (x + 1)) ∧
                z = layer.rank - (x + 1) -
                  min b (layer.rank - (x + 1)) := by
            simpa [coordinate, rowUpperEndpoint, columnUpper, capacity,
              hcapacities, OrderedPlanarView.columnCoordinate] using
                htargetUpper
          let desired := layer.rowLowerEndpoint (x + 1)
          let desiredColumn := layer.rank - (x + 1) - c
          let desiredResidual := layer.rank - (x + 1) - desiredColumn
          have hdesiredForm : desired =
              [x + 1, desiredColumn, desiredResidual] := by
            simp [desired, desiredColumn, desiredResidual, rowLowerEndpoint,
              columnLower, capacity, hcapacities,
              OrderedPlanarView.residualCoordinate]
          have hdesiredSum : x + 1 + desiredColumn + desiredResidual =
              layer.rank := by
            have hdata := hnextLowerVertex
            rw [isVertex_iff_forall₂] at hdata
            simpa [desired, hdesiredForm, Nat.add_assoc] using hdata.2
          have hmono : desiredColumn ≤ column ∧ desiredResidual ≤ residual := by
            have hstep : layer.rank - (x + 1) = layer.rank - x - 1 := by
              omega
            rw [hcolumnForm, hresidualForm]
            dsimp [desiredColumn, desiredResidual]
            rw [hstep] at htargetUpperNorm ⊢
            exact e11_upper_to_next_lower_monotone b c
              (layer.rank - x) v z hsourceLowerNorm htargetUpperNorm
          have hrail :
              (0 < column ∧ desired = upperOne) ∨
                (0 < residual ∧ desired = upperTwo) := by
            simpa [upperOne, upperTwo, hdesiredForm] using
              (e11_consecutive_row_rail x column residual desiredColumn
                desiredResidual layer.rank hsumInterface hdesiredSum hmono)
          rcases hrail with ⟨hpositive, hdesired⟩ | ⟨hpositive, hdesired⟩
          · exact Or.inl ⟨hpositive, Or.inl
              ⟨hdesired.symm, htargetUpper'⟩⟩
          · exact Or.inr ⟨hpositive, Or.inl
              ⟨hdesired.symm, htargetUpper'⟩⟩
      rcases hchoice with ⟨hcolumnPositive, hends⟩ |
          ⟨hresidualPositive, hends⟩
      · have hupperVertex' : layer.IsVertex upperOne := by
          apply (isVertex_iff_of_three_capacities layer upperOne a b c
            hcapacities).2
          simp [upperOne]
          omega
        have hedge : current.CrossingEdge lowerInterface upperOne := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_one layer x column residual current
            hdimension rfl rfl hlowerKnown
            hupperVertex' hcolumnPositive
        refine ⟨current, lowerInterface, upperOne, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        rcases hends with ⟨huLower, htUpper⟩ | ⟨huUpper, htLower⟩
        · simpa [huLower, htUpper] using
            upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
        · simpa [huUpper, htLower] using
            upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
      · have hupperVertex' : layer.IsVertex upperTwo := by
          apply (isVertex_iff_of_three_capacities layer upperTwo a b c
            hcapacities).2
          simp [upperTwo]
          omega
        have hedge : current.CrossingEdge lowerInterface upperTwo := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_two layer x column residual current
            hdimension rfl rfl hlowerKnown
            hupperVertex' hresidualPositive
        refine ⟨current, lowerInterface, upperTwo, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        rcases hends with ⟨huLower, htUpper⟩ | ⟨huUpper, htLower⟩
        · simpa [huLower, htUpper] using
            upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
        · simpa [huUpper, htLower] using
            upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
  · let lowerInterface := layer.rowLowerEndpoint x
    have hsourceUpperNorm :
        v + 1 = min b (layer.rank - x) ∧
          z = layer.rank - x - min b (layer.rank - x) := by
      simpa [coordinate, rowUpperEndpoint, columnUpper, capacity, hcapacities,
        OrderedPlanarView.columnCoordinate] using hsourceUpper
    have hlowerDA : current.lowerLayer.DegenerateAwarePair
        [x, v + 1, z] lowerInterface := by
      have hDA :=
        lowerLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_eq_t0
          layer current [x, v + 1, z] hdimension hpositive rfl hcutLower
          hsource (by simp [current])
      rw [hsourceUpper]
      simpa [current, lowerInterface] using hDA
    let column := layer.coordinate lowerInterface 1
    let residual := layer.coordinate lowerInterface 2
    let upperOne : Vertex := [x + 1, column - 1, residual]
    let upperTwo : Vertex := [x + 1, column, residual - 1]
    have hlowerForm : lowerInterface = [x, column, residual] := by
      simp [lowerInterface, column, residual, rowLowerEndpoint]
    have hlowerKnown : layer.IsVertex [x, column, residual] := by
      rw [← hlowerForm]
      exact hlowerVertex
    have hcolumnForm : column = layer.rank - x - c := by
      simp [column, lowerInterface, columnLower, capacity,
        hcapacities, OrderedPlanarView.residualCoordinate]
    have hresidualForm : residual =
        layer.rank - x - (layer.rank - x - c) := by
      rw [← hcolumnForm]
      simp [residual, column, lowerInterface, rowLowerEndpoint]
    have hsumInterface : x + column + residual = layer.rank := by
      have hlowerData := hlowerVertex
      rw [isVertex_iff_forall₂] at hlowerData
      simpa [lowerInterface, hlowerForm, Nat.add_assoc] using hlowerData.2
    have hcolumnBound : column ≤ b := by
      have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
        lowerInterface 1 hdimension (by omega) hlowerVertex
      simpa [column, capacity, hcapacities] using this
    have hresidualBound : residual ≤ c := by
      have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
        lowerInterface 2 hdimension (by omega) hlowerVertex
      simpa [residual, capacity, hcapacities] using this
    have hresidualPositive : 0 < residual := by
      omega
    have hupperVertex' : layer.IsVertex upperTwo := by
      apply (isVertex_iff_of_three_capacities layer upperTwo a b c
        hcapacities).2
      simp [upperTwo]
      omega
    have hedge : current.CrossingEdge lowerInterface upperTwo := by
      rw [hlowerForm]
      exact crossingEdge_zero_gain_loss_two layer x column residual current
        hdimension rfl rfl hlowerKnown
        hupperVertex' hresidualPositive
    by_cases hupperProper : x + 1 < layer.t1 0
    · have hchoice :
          (0 < residual ∧ upperTwo ≠ [x + 1, v, z]) ∨
            (0 < column ∧ upperOne ≠ [x + 1, v, z]) := by
        have hupperProperNorm : x + 1 < min a layer.rank := by
          simpa [t1, capacity, hcapacities] using hupperProper
        simp [upperOne, upperTwo]
        rcases hsecond with hsecondLower | hsecondUpper
        · rcases hzBoundaryOfSecondLower hsecondLower with rfl | rfl <;>
            omega
        · omega
      rcases hchoice with ⟨_, hne⟩ | ⟨hcolumnPositive, hne⟩
      · refine ⟨current, lowerInterface, upperTwo, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        exact upperLayer_da_of_distinct_crossing_terminal_of_proper layer current
          lowerInterface upperTwo [x + 1, v, z] hpositive hproper hdimension
          rfl (by simpa [current] using hupperProper) hedge htarget
          (by simp [current]) hne
      · have hupperOneVertex : layer.IsVertex upperOne := by
          apply (isVertex_iff_of_three_capacities layer upperOne a b c
            hcapacities).2
          simp [upperOne]
          omega
        have hedgeOne : current.CrossingEdge lowerInterface upperOne := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_one layer x column residual current
            hdimension rfl rfl hlowerKnown hupperOneVertex hcolumnPositive
        refine ⟨current, lowerInterface, upperOne, rfl, rfl, hseparates,
          hedgeOne, hlowerDA, ?_⟩
        exact upperLayer_da_of_distinct_crossing_terminal_of_proper layer current
          lowerInterface upperOne [x + 1, v, z] hpositive hproper hdimension
          rfl (by simpa [current] using hupperProper) hedgeOne htarget
          (by simp [current]) hne
    · have hfirstUpper : layer.coordinate [x + 1, v, z] 0 = layer.t1 0 := by
        simp [coordinate, t1, capacity, hcapacities] at hupperProper ⊢
        omega
      have hzBoundaryOfSecondUpper
          (hsecondUpper : v + 1 = min b layer.rank) : z = 0 ∨ z = c := by
        by_contra hinterior
        apply hbad
        exact e11_badStar_of_same_side_internal_residual layer
          [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
          (by simpa using htemplateFull)
          (Or.inr ⟨hfirstUpper, by
            simpa [coordinate, t1, capacity, hcapacities] using hsecondUpper⟩)
          (by simp [coordinate]; omega)
          (by simp [coordinate, capacity, hcapacities]; omega)
      have htargetEndpoint := e11_target_endpoint_of_first_upper layer
        [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget hbad
        (by simpa using htemplateFull) hfirstUpper
      have htargetBounds := isVertex_planar_bounds layer .view012
        [x + 1, v, z] hdimension htarget
      have hnextLowerVertex := rowLowerEndpoint_isVertex layer (x + 1)
        hdimension (by simpa using htargetBounds.1)
        (by simpa using htargetBounds.2.1)
      have hnextUpperVertex := rowUpperEndpoint_isVertex layer (x + 1)
        hdimension (by simpa using htargetBounds.1)
        (by simpa using htargetBounds.2.1)
      have hchoice :
          (0 < residual ∧
            ((upperTwo = layer.rowLowerEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowUpperEndpoint (x + 1)) ∨
              (upperTwo = layer.rowUpperEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowLowerEndpoint (x + 1)))) ∨
          (0 < column ∧
            ((upperOne = layer.rowLowerEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowUpperEndpoint (x + 1)) ∨
              (upperOne = layer.rowUpperEndpoint (x + 1) ∧
                [x + 1, v, z] = layer.rowLowerEndpoint (x + 1)))) := by
        rcases htargetEndpoint with htargetLower | htargetUpper
        · have htargetLower' : [x + 1, v, z] =
              layer.rowLowerEndpoint (x + 1) := by simpa using htargetLower
          have htargetLowerNorm :
              v = layer.rank - (x + 1) - c ∧
                z = layer.rank - (x + 1) -
                  (layer.rank - (x + 1) - c) := by
            simpa [coordinate, rowLowerEndpoint, columnLower, capacity,
              hcapacities, OrderedPlanarView.residualCoordinate] using
                htargetLower
          let desired := layer.rowUpperEndpoint (x + 1)
          let desiredColumn := min b (layer.rank - (x + 1))
          let desiredResidual := layer.rank - (x + 1) - desiredColumn
          have hdesiredForm : desired =
              [x + 1, desiredColumn, desiredResidual] := by
            simp [desired, desiredColumn, desiredResidual, rowUpperEndpoint,
              columnUpper, capacity, hcapacities,
              OrderedPlanarView.columnCoordinate]
          have hdesiredSum : x + 1 + desiredColumn + desiredResidual =
              layer.rank := by
            have hdata := hnextUpperVertex
            rw [isVertex_iff_forall₂] at hdata
            simpa [desired, hdesiredForm, Nat.add_assoc] using hdata.2
          have hmono : desiredColumn ≤ column ∧ desiredResidual ≤ residual := by
            have hboundary : z = 0 ∨ z = c := by
              rcases hsecond with hsecondLower | hsecondUpper
              · exact hzBoundaryOfSecondLower hsecondLower
              · exact hzBoundaryOfSecondUpper hsecondUpper
            have hstep : layer.rank - (x + 1) = layer.rank - x - 1 := by
              omega
            rw [hcolumnForm, hresidualForm]
            dsimp [desiredColumn, desiredResidual]
            rw [hstep] at htargetLowerNorm ⊢
            exact e11_next_upper_to_lower_monotone b c (layer.rank - x)
              v z hsourceUpperNorm htargetLowerNorm hboundary
          have hrail :
              (0 < residual ∧ desired = upperTwo) ∨
                (0 < column ∧ desired = upperOne) := by
            rw [or_comm]
            simpa [upperOne, upperTwo, hdesiredForm] using
              (e11_consecutive_row_rail x column residual desiredColumn
                desiredResidual layer.rank hsumInterface hdesiredSum hmono)
          rcases hrail with ⟨hp, hd⟩ | ⟨hp, hd⟩
          · exact Or.inl ⟨hp, Or.inr ⟨hd.symm, htargetLower'⟩⟩
          · exact Or.inr ⟨hp, Or.inr ⟨hd.symm, htargetLower'⟩⟩
        · have htargetUpper' : [x + 1, v, z] =
              layer.rowUpperEndpoint (x + 1) := by simpa using htargetUpper
          have htargetUpperNorm :
              v = min b (layer.rank - (x + 1)) ∧
                z = layer.rank - (x + 1) -
                  min b (layer.rank - (x + 1)) := by
            simpa [coordinate, rowUpperEndpoint, columnUpper, capacity,
              hcapacities, OrderedPlanarView.columnCoordinate] using
                htargetUpper
          let desired := layer.rowLowerEndpoint (x + 1)
          let desiredColumn := layer.rank - (x + 1) - c
          let desiredResidual := layer.rank - (x + 1) - desiredColumn
          have hdesiredForm : desired =
              [x + 1, desiredColumn, desiredResidual] := by
            simp [desired, desiredColumn, desiredResidual, rowLowerEndpoint,
              columnLower, capacity, hcapacities,
              OrderedPlanarView.residualCoordinate]
          have hdesiredSum : x + 1 + desiredColumn + desiredResidual =
              layer.rank := by
            have hdata := hnextLowerVertex
            rw [isVertex_iff_forall₂] at hdata
            simpa [desired, hdesiredForm, Nat.add_assoc] using hdata.2
          have hmono : desiredColumn ≤ column ∧ desiredResidual ≤ residual := by
            have hstep : layer.rank - (x + 1) = layer.rank - x - 1 := by
              omega
            rw [hcolumnForm, hresidualForm]
            dsimp [desiredColumn, desiredResidual]
            rw [hstep]
            exact e11_rowLower_step_monotone c (layer.rank - x)
          have hrail :
              (0 < residual ∧ desired = upperTwo) ∨
                (0 < column ∧ desired = upperOne) := by
            rw [or_comm]
            simpa [upperOne, upperTwo, hdesiredForm] using
              (e11_consecutive_row_rail x column residual desiredColumn
                desiredResidual layer.rank hsumInterface hdesiredSum hmono)
          rcases hrail with ⟨hp, hd⟩ | ⟨hp, hd⟩
          · exact Or.inl ⟨hp, Or.inl ⟨hd.symm, htargetUpper'⟩⟩
          · exact Or.inr ⟨hp, Or.inl ⟨hd.symm, htargetUpper'⟩⟩
      rcases hchoice with ⟨_, hends⟩ | ⟨hcolumnPositive, hends⟩
      · refine ⟨current, lowerInterface, upperTwo, rfl, rfl, hseparates,
          hedge, hlowerDA, ?_⟩
        rcases hends with ⟨huLower, htUpper⟩ | ⟨huUpper, htLower⟩
        · simpa [huLower, htUpper] using
            upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
        · simpa [huUpper, htLower] using
            upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
      · have hupperOneVertex : layer.IsVertex upperOne := by
          apply (isVertex_iff_of_three_capacities layer upperOne a b c
            hcapacities).2
          simp [upperOne]
          omega
        have hedgeOne : current.CrossingEdge lowerInterface upperOne := by
          rw [hlowerForm]
          exact crossingEdge_zero_gain_loss_one layer x column residual current
            hdimension rfl rfl hlowerKnown hupperOneVertex hcolumnPositive
        refine ⟨current, lowerInterface, upperOne, rfl, rfl, hseparates,
          hedgeOne, hlowerDA, ?_⟩
        rcases hends with ⟨huLower, htUpper⟩ | ⟨huUpper, htLower⟩
        · simpa [huLower, htUpper] using
            upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])
        · simpa [huUpper, htLower] using
            upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
              layer current [x + 1, v, z] hdimension hpositive rfl
              (by simpa [current] using hfirstUpper) htarget (by simp [current])

set_option maxHeartbeats 1000000 in
-- The double-upper endpoint split generates four large Presburger branches.
/-- If both displayed E11 changes end at upper attainable extremes, the
coordinate-zero cut succeeds by taking the endpoint opposite the upper
terminal and a distinct reverse rail neighbor on the proper lower side. -/
theorem e11FirstCutWitness_of_both_upper_of_not_first_lower
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hfirstUpper : layer.coordinate target 0 = layer.t1 0)
    (hsecondUpper : layer.coordinate source 1 = layer.t1 1)
    (hnotFirstLower : layer.coordinate source 0 ≠ layer.t0 0) :
    E11FirstCutWitness layer source target := by
  have htargetEndpoint := e11_target_endpoint_of_first_upper layer source target
    hpositive hdimension hsource htarget hbad htemplate hfirstUpper
  have htemplateFull := htemplate
  have hfirstUpperFull := hfirstUpper
  have hsecondUpperFull := hsecondUpper
  have hnotFirstLowerFull := hnotFirstLower
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    coordinate] at htemplate
  have huEq : u = x + 1 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w := htemplate.1.2.2
  subst u
  subst y
  subst w
  have hcutCapacity : x < a := by omega
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by omega
      cut := x
      cut_lt_capacity := by
        simpa [capacity, hcapacities] using hcutCapacity }
  have hseparates : current.Separates [x, v + 1, z] [x + 1, v, z] := by
    exact ⟨⟨hsource, by simp [current, coordinate]⟩,
      ⟨htarget, by simp [current, coordinate]⟩⟩
  have hfirstUpperNorm : x + 1 = min a layer.rank := by
    simpa [coordinate, t1, capacity, hcapacities] using hfirstUpperFull
  have hsecondUpperNorm : v + 1 = min b layer.rank := by
    simpa [coordinate, t1, capacity, hcapacities] using hsecondUpperFull
  have hnotFirstLowerNorm : x ≠ layer.rank - (b + c) := by
    simpa [coordinate, t0, totalCapacity, capacity, hcapacities,
      Nat.add_assoc] using hnotFirstLowerFull
  have hcutUpper : current.cut + 1 = layer.t1 0 := by
    simpa [current, coordinate] using hfirstUpperFull
  have hcutLowerProper : layer.t0 current.coordinate < current.cut := by
    simp [current, t0, totalCapacity, capacity, hcapacities]
    omega
  have hboundary : z = 0 ∨ z = c := by
    by_contra hinterior
    apply hbad
    exact e11_badStar_of_same_side_internal_residual layer
      [x, v + 1, z] [x + 1, v, z] hpositive hdimension hsource htarget
      (by simpa using htemplateFull)
      (Or.inr ⟨by simpa using hfirstUpperFull,
        by simpa using hsecondUpperFull⟩)
      (by simp [coordinate]; omega)
      (by simp [coordinate, capacity, hcapacities]; omega)
  have htargetBounds := isVertex_planar_bounds layer .view012
    [x + 1, v, z] hdimension htarget
  have hnextLowerVertex := rowLowerEndpoint_isVertex layer (x + 1)
    hdimension (by simpa using htargetBounds.1)
    (by simpa using htargetBounds.2.1)
  have hnextUpperVertex := rowUpperEndpoint_isVertex layer (x + 1)
    hdimension (by simpa using htargetBounds.1)
    (by simpa using htargetBounds.2.1)
  rcases htargetEndpoint with htargetLower | htargetUpper
  · have htargetLower' : [x + 1, v, z] =
        layer.rowLowerEndpoint (x + 1) := by simpa using htargetLower
    have htargetLowerNorm :
        v = layer.rank - (x + 1) - c ∧
          z = layer.rank - (x + 1) -
            (layer.rank - (x + 1) - c) := by
      simpa [coordinate, rowLowerEndpoint, columnLower, capacity,
        hcapacities, OrderedPlanarView.residualCoordinate] using htargetLower
    let upperInterface := layer.rowUpperEndpoint (x + 1)
    let column := layer.coordinate upperInterface 1
    let residual := layer.coordinate upperInterface 2
    let lowerOne : Vertex := [x, column + 1, residual]
    let lowerTwo : Vertex := [x, column, residual + 1]
    have hupperForm : upperInterface = [x + 1, column, residual] := by
      simp [upperInterface, column, residual, rowUpperEndpoint]
    have hupperKnown : layer.IsVertex [x + 1, column, residual] := by
      rw [← hupperForm]
      exact hnextUpperVertex
    have hcolumnForm : column = min b (layer.rank - (x + 1)) := by
      simp [column, upperInterface, columnUpper, capacity, hcapacities,
        OrderedPlanarView.columnCoordinate]
    have hresidualForm : residual =
        layer.rank - (x + 1) - min b (layer.rank - (x + 1)) := by
      simp [residual, upperInterface, rowUpperEndpoint, columnUpper, capacity,
        hcapacities, OrderedPlanarView.columnCoordinate]
    have hchoice :
        (column < b ∧ lowerOne ≠ [x, v + 1, z]) ∨
          (residual < c ∧ lowerTwo ≠ [x, v + 1, z]) := by
      simpa [lowerOne, lowerTwo, hcolumnForm, hresidualForm] using
        (e11_reverse_rail_of_lower_target a b c x v z layer.rank
          ha hb hc hx hv hz hsourceSum htargetSum hfirstUpperNorm
          hnotFirstLowerNorm hsecondUpperNorm hboundary htargetLowerNorm)
    rcases hchoice with ⟨hcolumnSpare, hne⟩ | ⟨hresidualSpare, hne⟩
    · have hlowerVertex : layer.IsVertex lowerOne := by
        apply (isVertex_iff_of_three_capacities layer lowerOne a b c
          hcapacities).2
        simp [lowerOne]
        have hdata := hnextUpperVertex
        rw [isVertex_iff_forall₂] at hdata
        simp [upperInterface, hupperForm, Nat.add_assoc] at hdata
        omega
      have hedge : current.CrossingEdge lowerOne upperInterface := by
        rw [hupperForm]
        exact crossingEdge_zero_reverse_loss_one layer x column residual current
          hdimension rfl rfl hlowerVertex hupperKnown
      refine ⟨current, lowerOne, upperInterface, rfl, rfl, hseparates,
        hedge, ?_, ?_⟩
      · exact lowerLayer_da_of_distinct_terminal_crossing_of_proper layer current
          [x, v + 1, z] lowerOne upperInterface hpositive hproper hdimension
          rfl hcutLowerProper hedge hsource (by simp [current]) hne.symm
      · simpa [current, upperInterface, htargetLower'] using
          upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
            layer current [x + 1, v, z] hdimension hpositive rfl hcutUpper
            htarget (by simp [current])
    · have hlowerVertex : layer.IsVertex lowerTwo := by
        apply (isVertex_iff_of_three_capacities layer lowerTwo a b c
          hcapacities).2
        simp [lowerTwo]
        have hdata := hnextUpperVertex
        rw [isVertex_iff_forall₂] at hdata
        simp [upperInterface, hupperForm, Nat.add_assoc] at hdata
        omega
      have hedge : current.CrossingEdge lowerTwo upperInterface := by
        rw [hupperForm]
        exact crossingEdge_zero_reverse_loss_two layer x column residual current
          hdimension rfl rfl hlowerVertex hupperKnown
      refine ⟨current, lowerTwo, upperInterface, rfl, rfl, hseparates,
        hedge, ?_, ?_⟩
      · exact lowerLayer_da_of_distinct_terminal_crossing_of_proper layer current
          [x, v + 1, z] lowerTwo upperInterface hpositive hproper hdimension
          rfl hcutLowerProper hedge hsource (by simp [current]) hne.symm
      · simpa [current, upperInterface, htargetLower'] using
          upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
            layer current [x + 1, v, z] hdimension hpositive rfl hcutUpper
            htarget (by simp [current])
  · have htargetUpper' : [x + 1, v, z] =
        layer.rowUpperEndpoint (x + 1) := by simpa using htargetUpper
    have htargetUpperNorm :
        v = min b (layer.rank - (x + 1)) ∧
          z = layer.rank - (x + 1) - min b (layer.rank - (x + 1)) := by
      simpa [coordinate, rowUpperEndpoint, columnUpper, capacity,
        hcapacities, OrderedPlanarView.columnCoordinate] using htargetUpper
    let upperInterface := layer.rowLowerEndpoint (x + 1)
    let column := layer.coordinate upperInterface 1
    let residual := layer.coordinate upperInterface 2
    let lowerOne : Vertex := [x, column + 1, residual]
    let lowerTwo : Vertex := [x, column, residual + 1]
    have hupperForm : upperInterface = [x + 1, column, residual] := by
      simp [upperInterface, column, residual, rowLowerEndpoint]
    have hupperKnown : layer.IsVertex [x + 1, column, residual] := by
      rw [← hupperForm]
      exact hnextLowerVertex
    have hcolumnForm : column = layer.rank - (x + 1) - c := by
      simp [column, upperInterface, columnLower, capacity, hcapacities,
        OrderedPlanarView.residualCoordinate]
    have hresidualForm : residual = layer.rank - (x + 1) -
        (layer.rank - (x + 1) - c) := by
      rw [← hcolumnForm]
      simp [residual, column, upperInterface, rowLowerEndpoint]
    have hchoice :
        (column < b ∧ lowerOne ≠ [x, v + 1, z]) ∨
          (residual < c ∧ lowerTwo ≠ [x, v + 1, z]) := by
      simpa [lowerOne, lowerTwo, hcolumnForm, hresidualForm] using
        (e11_reverse_rail_of_upper_target a b c x v z layer.rank
          ha hb hc hx hv hz hsourceSum htargetSum hfirstUpperNorm
          hnotFirstLowerNorm hsecondUpperNorm hboundary htargetUpperNorm)
    rcases hchoice with ⟨hcolumnSpare, hne⟩ | ⟨hresidualSpare, hne⟩
    · have hlowerVertex : layer.IsVertex lowerOne := by
        apply (isVertex_iff_of_three_capacities layer lowerOne a b c
          hcapacities).2
        simp [lowerOne]
        have hdata := hnextLowerVertex
        rw [isVertex_iff_forall₂] at hdata
        simp [upperInterface, hupperForm, Nat.add_assoc] at hdata
        omega
      have hedge : current.CrossingEdge lowerOne upperInterface := by
        rw [hupperForm]
        exact crossingEdge_zero_reverse_loss_one layer x column residual current
          hdimension rfl rfl hlowerVertex hupperKnown
      refine ⟨current, lowerOne, upperInterface, rfl, rfl, hseparates,
        hedge, ?_, ?_⟩
      · exact lowerLayer_da_of_distinct_terminal_crossing_of_proper layer current
          [x, v + 1, z] lowerOne upperInterface hpositive hproper hdimension
          rfl hcutLowerProper hedge hsource (by simp [current]) hne.symm
      · simpa [current, upperInterface, htargetUpper'] using
          upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
            layer current [x + 1, v, z] hdimension hpositive rfl hcutUpper
            htarget (by simp [current])
    · have hlowerVertex : layer.IsVertex lowerTwo := by
        apply (isVertex_iff_of_three_capacities layer lowerTwo a b c
          hcapacities).2
        simp [lowerTwo]
        have hdata := hnextLowerVertex
        rw [isVertex_iff_forall₂] at hdata
        simp [upperInterface, hupperForm, Nat.add_assoc] at hdata
        omega
      have hedge : current.CrossingEdge lowerTwo upperInterface := by
        rw [hupperForm]
        exact crossingEdge_zero_reverse_loss_two layer x column residual current
          hdimension rfl rfl hlowerVertex hupperKnown
      refine ⟨current, lowerTwo, upperInterface, rfl, rfl, hseparates,
        hedge, ?_, ?_⟩
      · exact lowerLayer_da_of_distinct_terminal_crossing_of_proper layer current
          [x, v + 1, z] lowerTwo upperInterface hpositive hproper hdimension
          rfl hcutLowerProper hedge hsource (by simp [current]) hne.symm
      · simpa [current, upperInterface, htargetUpper'] using
          upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
            layer current [x + 1, v, z] hdimension hpositive rfl hcutUpper
            htarget (by simp [current])

/-- The precise missing two-candidate rail lemma.  Its right disjunct is the
second ordered cut, displayed by swapping coordinates zero and one and
reversing the terminal orientation. -/
def E11TwoCandidateRailSelectionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ source target : Vertex,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      layer.IsVertex source →
      layer.IsVertex target →
      source ≠ target →
      ¬ layer.BadStar source target →
      IsE11CornerTemplate layer .view012 source target →
      (E11FirstCutWitness layer source target ∨
        E11FirstCutWitness (layer.permute .view102)
          (OrderedPlanarView.view102.permuteWord target)
          (OrderedPlanarView.view102.permuteWord source))

/-- A fixed-first-cut package is already the exact selected-cut conclusion. -/
theorem selectedCutWitness_of_e11FirstCutWitness
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hwitness : E11FirstCutWitness layer source target) :
    layer.SelectedCutWitness source target := by
  rcases hwitness with
    ⟨cut, lowerInterface, upperInterface, _, _, hseparates, hedge,
      hlower, hupper⟩
  exact ⟨source, target, cut, lowerInterface, upperInterface,
    Or.inl ⟨rfl, rfl⟩, hseparates, hedge, hlower, hupper⟩

/-- Endpoint order is immaterial in `SelectedCutWitness`; the concrete lower
and upper orientation is stored inside the existential package. -/
theorem selectedCutWitness_swap
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hwitness : layer.SelectedCutWitness source target) :
    layer.SelectedCutWitness target source := by
  rcases hwitness with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, hedge, hlower, hupper⟩
  refine ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    ?_, hseparates, hedge, hlower, hupper⟩
  exact horientation.symm

/-- The precise remaining canonical rail-selection statement.  Keeping this
as a proposition gives the corner assembler an exact hypothesis boundary
without weakening or postulating `witness_E11`. -/
def E11CanonicalRailSelectionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ source target : Vertex,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      layer.IsVertex source →
      layer.IsVertex target →
      source ≠ target →
      ¬ layer.BadStar source target →
      IsE11CornerTemplate layer .view012 source target →
      layer.SelectedCutWitness source target

/-- Exact noncanonical statement of the named E11 witness, suitable as a
hypothesis of a conditional `selection_corner` assembler. -/
def E11WitnessStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ view : OrderedPlanarView,
      ∀ source target : Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        layer.IsVertex source →
        layer.IsVertex target →
        source ≠ target →
        ¬ layer.BadStar source target →
        IsE11CornerTemplate layer view source target →
        layer.SelectedCutWitness source target

/-- The two ordered rail candidates imply the canonical selected-cut
statement; all remaining work is confined to proving the candidate
disjunction. -/
theorem e11CanonicalRailSelection_of_twoCandidates
    (hcandidates : E11TwoCandidateRailSelectionStatement) :
    E11CanonicalRailSelectionStatement := by
  intro layer source target hpositive hproper hdimension hsource htarget hne
    hbad htemplate
  rcases hcandidates layer source target hpositive hproper hdimension hsource
      htarget hne hbad htemplate with hfirst | hsecond
  · exact selectedCutWitness_of_e11FirstCutWitness layer source target hfirst
  · have hdisplayed := selectedCutWitness_of_e11FirstCutWitness
      (layer.permute .view102) (OrderedPlanarView.view102.permuteWord target)
      (OrderedPlanarView.view102.permuteWord source) hsecond
    have hback := selectedCutWitness_of_permute layer .view102 target source
      hdimension htarget hsource hdisplayed
    exact selectedCutWitness_swap layer target source hback

/-- An E11 corner template becomes the canonical `view012` template after
displaying the layer in its selected coordinate order. -/
theorem isE11CornerTemplate_permute_to_view012
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    IsE11CornerTemplate layer view source target ↔
      IsE11CornerTemplate (layer.permute view) .view012
        (view.permuteWord source) (view.permuteWord target) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  cases view <;>
    simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
      OrderedPlanarView.permuteWord, coordinate, t0, t1, totalCapacity,
      capacity, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]

/-- Swapping the two active coordinates and terminal order turns the second
lower-extremal E11 cut into the canonical first-lower display. -/
theorem e11CornerTemplate_view102_swap_of_first_upper_second_lower
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (htemplate : IsE11CornerTemplate layer .view012 source target)
    (hfirstUpper : layer.coordinate target 0 = layer.t1 0)
    (hsecondLower : layer.coordinate target 1 = layer.t0 1) :
    IsE11CornerTemplate layer .view102 target source ∧
      (layer.permute .view102).coordinate
          (OrderedPlanarView.view102.permuteWord target) 0 =
        (layer.permute .view102).t0 0 := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  simp [IsE11CornerTemplate, IsE11Difference, permute, hcapacities,
    OrderedPlanarView.permuteWord, coordinate, t0, t1, totalCapacity,
    capacity, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at htemplate hfirstUpper hsecondLower ⊢
  omega

/-- The two ordered E11 rail candidates are exhaustive. -/
theorem e11TwoCandidateRailSelection :
    E11TwoCandidateRailSelectionStatement := by
  intro layer source target hpositive hproper hdimension hsource htarget hne
    hbad htemplate
  have hlayerView012 : layer.permute .view012 = layer := by
    rcases layer with ⟨capacities, rank⟩
    change capacities.length = 3 at hdimension
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
    rfl
  have hsourceView012 : OrderedPlanarView.view012.permuteWord source = source := by
    have hlength := (layer.isVertex_length source hsource).trans hdimension
    rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
    rfl
  have htargetView012 : OrderedPlanarView.view012.permuteWord target = target := by
    have hlength := (layer.isVertex_length target htarget).trans hdimension
    rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
    rfl
  have hfirstExtremes :
      layer.coordinate source 0 = layer.t0 0 ∨
        layer.coordinate target 0 = layer.t1 0 := by
    simpa [hlayerView012, hsourceView012, htargetView012] using htemplate.2.1
  have hsecondExtremes :
      layer.coordinate target 1 = layer.t0 1 ∨
        layer.coordinate source 1 = layer.t1 1 := by
    simpa [hlayerView012, hsourceView012, htargetView012] using htemplate.2.2
  rcases hfirstExtremes with hfirstLower | hfirstUpper
  · exact Or.inl (e11FirstCutWitness_of_first_lower layer source target
      hpositive hproper hdimension hsource htarget hbad htemplate hfirstLower)
  · by_cases hfirstLower : layer.coordinate source 0 = layer.t0 0
    · exact Or.inl (e11FirstCutWitness_of_first_lower layer source target
        hpositive hproper hdimension hsource htarget hbad htemplate hfirstLower)
    · rcases hsecondExtremes with hsecondLower | hsecondUpper
      · right
        have hsecondData :=
          e11CornerTemplate_view102_swap_of_first_upper_second_lower layer
            source target hdimension hsource htarget htemplate hfirstUpper
            hsecondLower
        have hsourceDisplayed : (layer.permute .view102).IsVertex
            (OrderedPlanarView.view102.permuteWord target) :=
          isVertex_permuteWord layer .view102 target hdimension htarget
        have htargetDisplayed : (layer.permute .view102).IsVertex
            (OrderedPlanarView.view102.permuteWord source) :=
          isVertex_permuteWord layer .view102 source hdimension hsource
        have hbadDisplayed : ¬ (layer.permute .view102).BadStar
            (OrderedPlanarView.view102.permuteWord target)
            (OrderedPlanarView.view102.permuteWord source) := by
          intro hdisplayed
          exact (e11_not_badStar_swap layer source target hbad)
            ((badStar_permuteWord_iff layer .view102 target source hdimension
              htarget hsource).1 hdisplayed)
        have htemplateDisplayed : IsE11CornerTemplate
            (layer.permute .view102) .view012
            (OrderedPlanarView.view102.permuteWord target)
            (OrderedPlanarView.view102.permuteWord source) :=
          (isE11CornerTemplate_permute_to_view012 layer .view102 target source
            hdimension htarget hsource).1 hsecondData.1
        exact e11FirstCutWitness_of_first_lower (layer.permute .view102)
          (OrderedPlanarView.view102.permuteWord target)
          (OrderedPlanarView.view102.permuteWord source)
          (permute_positiveCapacities layer .view102 hdimension hpositive)
          (permute_properRank layer .view102 hdimension hproper) (by simp)
          hsourceDisplayed htargetDisplayed hbadDisplayed htemplateDisplayed
          hsecondData.2
      · exact Or.inl
          (e11FirstCutWitness_of_both_upper_of_not_first_lower layer source
            target hpositive hproper hdimension hsource htarget hbad htemplate
            hfirstUpper hsecondUpper hfirstLower)

/-- Once the canonical two-rail statement is available, permutation transport
gives the exact named E11 witness in every displayed view.  This theorem is
only plumbing: it does not assume a weaker form of the desired witness. -/
theorem witness_E11_of_canonicalRailSelection
    (hrail : E11CanonicalRailSelectionStatement)
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer view source target) :
    layer.SelectedCutWitness source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hneDisplayed : displayedSource ≠ displayedTarget := by
    intro hequal
    apply hne
    have := congrArg view.restoreWord hequal
    simpa [displayedSource, displayedTarget,
      view.restoreWord_permuteWord source
        ((layer.isVertex_length source hsource).trans hdimension),
      view.restoreWord_permuteWord target
        ((layer.isVertex_length target htarget).trans hdimension)] using this
  have hbadDisplayed : ¬ displayed.BadStar displayedSource displayedTarget := by
    intro hstar
    apply hbad
    exact (badStar_permuteWord_iff layer view source target hdimension
      hsource htarget).1 hstar
  have htemplateDisplayed : IsE11CornerTemplate displayed .view012
      displayedSource displayedTarget :=
    (isE11CornerTemplate_permute_to_view012 layer view source target
      hdimension hsource htarget).1 htemplate
  have hwitness := hrail displayed displayedSource displayedTarget
    (permute_positiveCapacities layer view hdimension hpositive)
    (permute_properRank layer view hdimension hproper) (by simp [displayed])
    hsourceDisplayed htargetDisplayed hneDisplayed hbadDisplayed
    htemplateDisplayed
  exact selectedCutWitness_of_permute layer view source target hdimension
    hsource htarget hwitness

/-- Exact conditional E11 interface for the corner assembler. -/
theorem witness_E11_of_twoCandidateRailSelection
    (hcandidates : E11TwoCandidateRailSelectionStatement)
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer view source target) :
    layer.SelectedCutWitness source target := by
  exact witness_E11_of_canonicalRailSelection
    (e11CanonicalRailSelection_of_twoCandidates hcandidates) layer view source
    target hpositive hproper hdimension hsource htarget hne hbad htemplate

/-- The unconditional named E11 corner witness. -/
theorem witness_E11
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE11CornerTemplate layer view source target) :
    layer.SelectedCutWitness source target := by
  exact witness_E11_of_twoCandidateRailSelection e11TwoCandidateRailSelection
    layer view source target hpositive hproper hdimension hsource htarget hne
    hbad htemplate

/-- The exact conditional handoff: discharging the rail-candidate
disjunction supplies the full named E11 witness hypothesis. -/
theorem e11WitnessStatement_of_twoCandidateRailSelection
    (hcandidates : E11TwoCandidateRailSelectionStatement) :
    E11WitnessStatement := by
  intro layer view source target hpositive hproper hdimension hsource htarget
    hne hbad htemplate
  exact witness_E11_of_twoCandidateRailSelection hcandidates layer view source
    target hpositive hproper hdimension hsource htarget hne hbad htemplate

/-- The unconditional E11 witness statement used by the corner assembler. -/
theorem e11Witness : E11WitnessStatement := by
  exact e11WitnessStatement_of_twoCandidateRailSelection
    e11TwoCandidateRailSelection

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
