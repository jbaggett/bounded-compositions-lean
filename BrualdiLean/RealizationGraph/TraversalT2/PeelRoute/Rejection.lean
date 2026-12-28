/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinLocality
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorExclusion
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorCrossWitness
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorNecessity

/-! # Lemma 6.2: rejection and row distance -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def coordinateView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem coordinateView_rowCoordinate (coordinate : Nat)
    (hcoordinate : coordinate < 3) :
    (coordinateView coordinate).rowCoordinate = coordinate := by
  interval_cases coordinate <;> rfl

private theorem notBadStarOfZeroCoordinate
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hcoordinate : coordinate < 3) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftZero : layer.coordinate left coordinate = 0)
    (hrightZero : layer.coordinate right coordinate = 0)
    (hne : left ≠ right) :
    ¬ layer.BadStar left right := by
  let view := coordinateView coordinate
  have hrow : view.rowCoordinate = coordinate :=
    coordinateView_rowCoordinate coordinate hcoordinate
  have hleftPermuted := isVertex_permuteWord layer view left hdimension hleft
  have hrightPermuted := isVertex_permuteWord layer view right hdimension hright
  have hleftPermutedZero :
      (layer.permute view).coordinate (view.permuteWord left) 0 = 0 := by
    rw [coordinate_permuteWord layer view left 0 (by omega)]
    simpa [OrderedPlanarView.toDisplayedIndex, hrow] using hleftZero
  have hrightPermutedZero :
      (layer.permute view).coordinate (view.permuteWord right) 0 = 0 := by
    rw [coordinate_permuteWord layer view right 0 (by omega)]
    simpa [OrderedPlanarView.toDisplayedIndex, hrow] using hrightZero
  have hnePermuted : view.permuteWord left ≠ view.permuteWord right := by
    intro hequal
    apply hne
    have := congrArg view.restoreWord hequal
    simpa only [view.restoreWord_permuteWord left
      ((layer.isVertex_length left hleft).trans hdimension),
      view.restoreWord_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] using this
  intro hbad
  have hbadPermuted :=
    (badStar_permuteWord_iff layer view left right hdimension hleft hright).2 hbad
  exact not_badStar_of_distinct_zero_coordinate (layer.permute view)
    (view.permuteWord left) (view.permuteWord right) (by simp)
    hleftPermuted hrightPermuted hleftPermutedZero hrightPermutedZero
    hnePermuted hbadPermuted

private theorem notBadStarOfMaxCoordinate
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hcoordinate : coordinate < 3) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftMax : layer.coordinate left coordinate = layer.capacity coordinate)
    (hrightMax : layer.coordinate right coordinate = layer.capacity coordinate)
    (hne : left ≠ right) :
    ¬ layer.BadStar left right := by
  let view := coordinateView coordinate
  have hrow : view.rowCoordinate = coordinate :=
    coordinateView_rowCoordinate coordinate hcoordinate
  have hleftPermuted := isVertex_permuteWord layer view left hdimension hleft
  have hrightPermuted := isVertex_permuteWord layer view right hdimension hright
  have hleftPermutedMax :
      (layer.permute view).coordinate (view.permuteWord left) 0 =
        (layer.permute view).capacity 0 := by
    rw [coordinate_permuteWord layer view left 0 (by omega),
      capacity_permute_index layer view 0 (by omega)]
    simpa [OrderedPlanarView.toDisplayedIndex, hrow] using hleftMax
  have hrightPermutedMax :
      (layer.permute view).coordinate (view.permuteWord right) 0 =
        (layer.permute view).capacity 0 := by
    rw [coordinate_permuteWord layer view right 0 (by omega),
      capacity_permute_index layer view 0 (by omega)]
    simpa [OrderedPlanarView.toDisplayedIndex, hrow] using hrightMax
  have hnePermuted : view.permuteWord left ≠ view.permuteWord right := by
    intro hequal
    apply hne
    have := congrArg view.restoreWord hequal
    simpa only [view.restoreWord_permuteWord left
      ((layer.isVertex_length left hleft).trans hdimension),
      view.restoreWord_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] using this
  intro hbad
  have hbadPermuted :=
    (badStar_permuteWord_iff layer view left right hdimension hleft hright).2 hbad
  exact not_badStar_of_distinct_max_coordinate (layer.permute view)
    (view.permuteWord left) (view.permuteWord right) (by simp)
    hleftPermuted hrightPermuted hleftPermutedMax hrightPermutedMax
    hnePermuted hbadPermuted

private def PositionClose (shear : PositionShear)
    (first second : RowPosition) : Prop :=
  first.row ≤ second.row + 2 ∧ second.row ≤ first.row + 2 ∧
  match shear with
  | .stable =>
      first.column ≤ second.column + 2 ∧
      second.column ≤ first.column + 2 ∧
      first.row + first.column ≤ second.row + second.column + 2 ∧
      second.row + second.column ≤ first.row + first.column + 2
  | .descending =>
      first.column + second.row ≤ second.column + first.row + 2 ∧
      second.column + first.row ≤ first.column + second.row + 2 ∧
      first.column ≤ second.column + 2 ∧
      second.column ≤ first.column + 2

private def LiteralPositionClose (literal : BadStarLiteralRow) : Prop :=
  match literal.orientation with
  | .original => PositionClose .stable literal.first literal.second
  | .reversed => PositionClose .descending literal.first literal.second
  | .palindromic =>
      PositionClose .stable literal.first literal.second ∧
        PositionClose .descending literal.first literal.second

private instance (shear : PositionShear) (first second : RowPosition) :
    Decidable (PositionClose shear first second) := by
  cases shear <;> unfold PositionClose <;> infer_instance

private theorem literalPositionClose_of_mem
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows) :
    LiteralPositionClose literal := by
  simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil, or_false] at hliteral
  rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals simp [LiteralPositionClose, PositionClose]

private theorem positionClose_symm
    (shear : PositionShear) (first second : RowPosition)
    (hclose : PositionClose shear first second) :
    PositionClose shear second first := by
  cases shear <;> simp only [PositionClose] at hclose ⊢ <;> omega

private theorem columnLower_stable_offset
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (offset : Nat)
    (hshear : HasPositionShear layer view .stable)
    (hupper : layer.rowLower view + offset ≤ layer.rowUpper view) :
    layer.columnLower view (layer.rowLower view + offset) =
      layer.columnLower view (layer.rowLower view) := by
  simp only [HasPositionShear] at hshear
  induction offset with
  | zero => simp
  | succ previous ih =>
      have hpreviousUpper :
          layer.rowLower view + previous ≤ layer.rowUpper view := by omega
      have hstep := hshear (layer.rowLower view + previous) (by omega) (by omega)
      calc
        layer.columnLower view (layer.rowLower view + (previous + 1)) =
            layer.columnLower view (layer.rowLower view + previous) := by
              simpa [Nat.add_assoc] using hstep
        _ = layer.columnLower view (layer.rowLower view) := ih hpreviousUpper

private theorem columnLower_descending_offset
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (offset : Nat)
    (hshear : HasPositionShear layer view .descending)
    (hupper : layer.rowLower view + offset ≤ layer.rowUpper view) :
    layer.columnLower view (layer.rowLower view + offset) + offset =
      layer.columnLower view (layer.rowLower view) := by
  simp only [HasPositionShear] at hshear
  induction offset with
  | zero => simp
  | succ previous ih =>
      have hpreviousUpper :
          layer.rowLower view + previous ≤ layer.rowUpper view := by omega
      have hstep := hshear (layer.rowLower view + previous) (by omega) (by omega)
      have hstep' :
          layer.columnLower view (layer.rowLower view + (previous + 1)) + 1 =
            layer.columnLower view (layer.rowLower view + previous) := by
        simpa [Nat.add_assoc] using hstep
      calc
        layer.columnLower view (layer.rowLower view + (previous + 1)) +
              (previous + 1) =
            (layer.columnLower view (layer.rowLower view + (previous + 1)) + 1) +
              previous := by omega
        _ = layer.columnLower view (layer.rowLower view + previous) + previous := by
          rw [hstep']
        _ = layer.columnLower view (layer.rowLower view) := ih hpreviousUpper

private theorem positionCoordinateData
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (word : Vertex)
    (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) (hshear : HasPositionShear layer view shear) :
    layer.coordinate word view.rowCoordinate =
        layer.rowLower view + (layer.rowPosition view word).row ∧
      (match shear with
      | .stable =>
          layer.coordinate word view.columnCoordinate =
            layer.columnLower view (layer.rowLower view) +
              (layer.rowPosition view word).column
      | .descending =>
          layer.coordinate word view.columnCoordinate +
              (layer.rowPosition view word).row =
            layer.columnLower view (layer.rowLower view) +
              (layer.rowPosition view word).column) ∧
      layer.coordinate word view.rowCoordinate +
          layer.coordinate word view.columnCoordinate +
          layer.coordinate word view.residualCoordinate = layer.rank := by
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  have hrowRestore :
      layer.rowLower view +
          (layer.coordinate word view.rowCoordinate - layer.rowLower view) =
        layer.coordinate word view.rowCoordinate :=
    Nat.add_sub_of_le hbounds.1
  have hcolumnRestore :
      layer.columnLower view (layer.coordinate word view.rowCoordinate) +
          (layer.coordinate word view.columnCoordinate -
            layer.columnLower view (layer.coordinate word view.rowCoordinate)) =
        layer.coordinate word view.columnCoordinate :=
    Nat.add_sub_of_le hbounds.2.2.1
  have hrow :
      layer.coordinate word view.rowCoordinate =
        layer.rowLower view + (layer.rowPosition view word).row := by
    simpa [rowPosition] using hrowRestore.symm
  have hcolumn :
      match shear with
      | .stable =>
          layer.coordinate word view.columnCoordinate =
            layer.columnLower view (layer.rowLower view) +
              (layer.rowPosition view word).column
      | .descending =>
          layer.coordinate word view.columnCoordinate +
              (layer.rowPosition view word).row =
            layer.columnLower view (layer.rowLower view) +
              (layer.rowPosition view word).column := by
    cases shear with
    | stable =>
        have hlower := columnLower_stable_offset layer view
          (layer.rowPosition view word).row hshear (by rw [← hrow]; exact hbounds.2.1)
        rw [← hrow] at hlower
        simp only
        simp only [rowPosition]
        omega
    | descending =>
        have hlower := columnLower_descending_offset layer view
          (layer.rowPosition view word).row hshear (by rw [← hrow]; exact hbounds.2.1)
        rw [← hrow] at hlower
        simp only
        simp only [rowPosition]
        omega
  have hsum :
      layer.coordinate word view.rowCoordinate +
          layer.coordinate word view.columnCoordinate +
          layer.coordinate word view.residualCoordinate = layer.rank := by
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
    rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).mp
        hword with ⟨x, hx, y, hy, z, hz, rfl, hwordSum⟩
    cases view <;>
      simpa [coordinate, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hwordSum
  exact ⟨hrow, hcolumn, hsum⟩

private theorem coordinateClose_of_positionClose
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (left right : Vertex) (coordinate : Nat)
    (hcoordinate : coordinate < 3)
    (hclose : PositionClose shear (layer.rowPosition view left)
      (layer.rowPosition view right))
    (hleftData :
      layer.coordinate left view.rowCoordinate =
          layer.rowLower view + (layer.rowPosition view left).row ∧
        (match shear with
        | .stable =>
            layer.coordinate left view.columnCoordinate =
              layer.columnLower view (layer.rowLower view) +
                (layer.rowPosition view left).column
        | .descending =>
            layer.coordinate left view.columnCoordinate +
                (layer.rowPosition view left).row =
              layer.columnLower view (layer.rowLower view) +
                (layer.rowPosition view left).column) ∧
        layer.coordinate left view.rowCoordinate +
            layer.coordinate left view.columnCoordinate +
            layer.coordinate left view.residualCoordinate = layer.rank)
    (hrightData :
      layer.coordinate right view.rowCoordinate =
          layer.rowLower view + (layer.rowPosition view right).row ∧
        (match shear with
        | .stable =>
            layer.coordinate right view.columnCoordinate =
              layer.columnLower view (layer.rowLower view) +
                (layer.rowPosition view right).column
        | .descending =>
            layer.coordinate right view.columnCoordinate +
                (layer.rowPosition view right).row =
              layer.columnLower view (layer.rowLower view) +
                (layer.rowPosition view right).column) ∧
        layer.coordinate right view.rowCoordinate +
            layer.coordinate right view.columnCoordinate +
            layer.coordinate right view.residualCoordinate = layer.rank) :
    layer.coordinate left coordinate ≤ layer.coordinate right coordinate + 2 ∧
      layer.coordinate right coordinate ≤ layer.coordinate left coordinate + 2 := by
  have hcases : coordinate = view.rowCoordinate ∨
      coordinate = view.columnCoordinate ∨ coordinate = view.residualCoordinate := by
    cases view <;>
      simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] <;>
      omega
  rcases hcases with rfl | rfl | rfl <;>
    cases shear <;> simp only [PositionClose] at hclose <;>
    simp only at hleftData hrightData <;> omega

private theorem smallFactorStar_coordinateClose
    (layer : BoundedCompositionLayer) (left right : Vertex) (coordinate : Nat)
    (hcoordinate : coordinate < 3) (hsmall : layer.SmallFactorStar left right) :
    layer.coordinate left coordinate ≤ layer.coordinate right coordinate + 2 ∧
      layer.coordinate right coordinate ≤ layer.coordinate left coordinate + 2 := by
  rcases hsmall with ⟨hdimension, hleft, hright, hne, hnotAdjacent,
    view, hview, literal, hliteral, hprofile, hpositions⟩
  have hsupport := literalShearSupport_of_mem layer view literal hliteral hprofile
  have hclose := literalPositionClose_of_mem literal hliteral
  cases horientation : literal.orientation with
  | original =>
      simp only [LiteralShearSupport, horientation] at hsupport
      simp only [LiteralPositionClose, horientation] at hclose
      have hleftData := positionCoordinateData layer view .stable left
        hdimension hleft hsupport
      have hrightData := positionCoordinateData layer view .stable right
        hdimension hright hsupport
      rcases hpositions with hpositions | hpositions
      · have hcloseLR : PositionClose .stable (layer.rowPosition view left)
            (layer.rowPosition view right) := by
          simpa only [hpositions.1, hpositions.2] using hclose
        exact coordinateClose_of_positionClose layer view .stable left right
          coordinate hcoordinate hcloseLR hleftData hrightData
      · have hcloseLR : PositionClose .stable (layer.rowPosition view left)
            (layer.rowPosition view right) := by
          simpa only [hpositions.1, hpositions.2] using
            positionClose_symm .stable literal.first literal.second hclose
        exact coordinateClose_of_positionClose layer view .stable left right
          coordinate hcoordinate hcloseLR hleftData hrightData
  | reversed =>
      simp only [LiteralShearSupport, horientation] at hsupport
      simp only [LiteralPositionClose, horientation] at hclose
      have hleftData := positionCoordinateData layer view .descending left
        hdimension hleft hsupport
      have hrightData := positionCoordinateData layer view .descending right
        hdimension hright hsupport
      rcases hpositions with hpositions | hpositions
      · have hcloseLR : PositionClose .descending (layer.rowPosition view left)
            (layer.rowPosition view right) := by
          simpa only [hpositions.1, hpositions.2] using hclose
        exact coordinateClose_of_positionClose layer view .descending left right
          coordinate hcoordinate hcloseLR hleftData hrightData
      · have hcloseLR : PositionClose .descending (layer.rowPosition view left)
            (layer.rowPosition view right) := by
          simpa only [hpositions.1, hpositions.2] using
            positionClose_symm .descending literal.first literal.second hclose
        exact coordinateClose_of_positionClose layer view .descending left right
          coordinate hcoordinate hcloseLR hleftData hrightData
  | palindromic =>
      simp only [LiteralShearSupport, horientation] at hsupport
      simp only [LiteralPositionClose, horientation] at hclose
      rcases hsupport with hsupport | hsupport
      · have hleftData := positionCoordinateData layer view .stable left
          hdimension hleft hsupport
        have hrightData := positionCoordinateData layer view .stable right
          hdimension hright hsupport
        rcases hpositions with hpositions | hpositions
        · have hcloseLR : PositionClose .stable (layer.rowPosition view left)
              (layer.rowPosition view right) := by
            simpa only [hpositions.1, hpositions.2] using hclose.1
          exact coordinateClose_of_positionClose layer view .stable left right
            coordinate hcoordinate hcloseLR hleftData hrightData
        · have hcloseLR : PositionClose .stable (layer.rowPosition view left)
              (layer.rowPosition view right) := by
            simpa only [hpositions.1, hpositions.2] using
              positionClose_symm .stable literal.first literal.second hclose.1
          exact coordinateClose_of_positionClose layer view .stable left right
            coordinate hcoordinate hcloseLR hleftData hrightData
      · have hleftData := positionCoordinateData layer view .descending left
          hdimension hleft hsupport
        have hrightData := positionCoordinateData layer view .descending right
          hdimension hright hsupport
        rcases hpositions with hpositions | hpositions
        · have hcloseLR : PositionClose .descending (layer.rowPosition view left)
              (layer.rowPosition view right) := by
            simpa only [hpositions.1, hpositions.2] using hclose.2
          exact coordinateClose_of_positionClose layer view .descending left right
            coordinate hcoordinate hcloseLR hleftData hrightData
        · have hcloseLR : PositionClose .descending (layer.rowPosition view left)
              (layer.rowPosition view right) := by
            simpa only [hpositions.1, hpositions.2] using
              positionClose_symm .descending literal.first literal.second hclose.2
          exact coordinateClose_of_positionClose layer view .descending left right
            coordinate hcoordinate hcloseLR hleftData hrightData

private theorem lowerInterfaceExtreme
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (p : Vertex)
    (hdimension : layer.dimension = 3) (hp : layer.IsVertex p)
    (hpRow : layer.coordinate p cut.coordinate = cut.cut) :
    cut.lowerLayer.coordinate p cut.coordinate =
      cut.lowerLayer.coordinateMaximum cut.coordinate := by
  have hpLower : cut.lowerLayer.IsVertex p :=
    cut.lowerLayer_isVertex_of_onLowerSide p ⟨hp, by omega⟩
  have hle := coordinate_le_coordinateMaximum_of_isVertex cut.lowerLayer
    cut.coordinate p (cut.lowerLayer_dimension.trans hdimension)
    (by simpa [cut.lowerLayer_dimension, hdimension] using
      cut.coordinate_lt_dimension) hpLower
  have hmaximumLe :
      cut.lowerLayer.coordinateMaximum cut.coordinate ≤ cut.cut := by
    rw [coordinateMaximum, cut.lowerLayer_capacity_self]
    exact min_le_left _ _
  change cut.lowerLayer.coordinate p cut.coordinate = cut.cut at hpRow
  omega

private theorem upperInterfaceMinimum
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (q : Vertex)
    (hdimension : layer.dimension = 3) (hq : layer.IsVertex q)
    (hqRow : layer.coordinate q cut.coordinate = cut.cut + 1) :
    cut.upperLayer.coordinate (cut.translateUpper q) cut.coordinate =
      cut.upperLayer.coordinateMinimum cut.coordinate := by
  have hqUpper : cut.upperLayer.IsVertex (cut.translateUpper q) :=
    cut.upperLayer_isVertex_translateUpper q ⟨hq, by omega⟩
  have hle := coordinateMinimum_le_coordinate_of_isVertex cut.upperLayer
    cut.coordinate (cut.translateUpper q)
    (cut.upperLayer_dimension.trans hdimension)
    (by simpa [cut.upperLayer_dimension, hdimension] using
      cut.coordinate_lt_dimension) hqUpper
  have hzero :
      cut.upperLayer.coordinate (cut.translateUpper q) cut.coordinate = 0 := by
    change layer.coordinate (cut.translateUpper q) cut.coordinate = 0
    rw [cut.translateUpper_coordinate_self q (layer.isVertex_length q hq)]
    omega
  omega

/-- Lemma 6.2 for the lower half of a proper cut. -/
theorem rejectionLower : RejectionLowerStatement := by
  intro layer cut u p hthree hproperCut hu hp hpRow
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  rcases hproperCut with ⟨ht0, ht1⟩
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have hlowerPositive := lowerLayer_positiveCapacities layer cut hpositive ht0
  have hlowerProper := lowerLayer_properRank layer cut hproper ht0
  have huLower := cut.lowerLayer_isVertex_of_onLowerSide u hu
  have hpLower := cut.lowerLayer_isVertex_of_onLowerSide p ⟨hp, by omega⟩
  have hpMaximum := lowerInterfaceExtreme layer cut p hdimension hp hpRow
  constructor
  · intro huRow hpNe
    apply notBadStarOfMaxCoordinate cut.lowerLayer cut.coordinate
      (by simpa [cut.lowerLayer_dimension] using hcoordinate) u p
      (cut.lowerLayer_dimension.trans hdimension) huLower hpLower
    · rw [cut.lowerLayer_capacity_self]
      exact huRow
    · rw [cut.lowerLayer_capacity_self]
      exact hpRow
    · exact hpNe.symm
  · intro hdistance
    by_cases hbad : cut.lowerLayer.BadStar u p
    · right
      rcases hbad with hcorridor | hsmall
      · have hlocal := proper_half_reject_locality cut.lowerLayer u p
          cut.coordinate hlowerPositive hlowerProper
          (cut.lowerLayer_dimension.trans hdimension)
          (by simpa [cut.lowerLayer_dimension] using hcoordinate)
          (Or.inr hpMaximum) hcorridor
        change layer.coordinate u cut.coordinate + 2 ≤ cut.cut at hdistance
        change layer.coordinate p cut.coordinate = cut.cut at hpRow
        change layer.coordinate u cut.coordinate -
            layer.coordinate p cut.coordinate +
            (layer.coordinate p cut.coordinate -
              layer.coordinate u cut.coordinate) = 1 at hlocal
        omega
      · have hclose := smallFactorStar_coordinateClose cut.lowerLayer u p
          cut.coordinate (by simpa [cut.lowerLayer_dimension] using hcoordinate) hsmall
        change layer.coordinate u cut.coordinate + 2 ≤ cut.cut at hdistance
        change layer.coordinate p cut.coordinate = cut.cut at hpRow
        change layer.coordinate u cut.coordinate ≤
          layer.coordinate p cut.coordinate + 2 ∧
          layer.coordinate p cut.coordinate ≤
            layer.coordinate u cut.coordinate + 2 at hclose
        exact ⟨by omega, ⟨u, p, hsmall⟩⟩
    · exact Or.inl hbad

/-- Lemma 6.2 for the upper half of a proper cut. -/
theorem rejectionUpper : RejectionUpperStatement := by
  intro layer cut v q hthree hproperCut hv hq hqRow
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  rcases hproperCut with ⟨ht0, ht1⟩
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have hupperPositive := upperLayer_positiveCapacities layer cut hpositive ht1
  have hupperProper := upperLayer_properRank layer cut hproper ht1
  have hvUpper := cut.upperLayer_isVertex_translateUpper v hv
  have hqUpper := cut.upperLayer_isVertex_translateUpper q ⟨hq, by omega⟩
  have hqMinimum := upperInterfaceMinimum layer cut q hdimension hq hqRow
  have hqZero :
      cut.upperLayer.coordinate (cut.translateUpper q) cut.coordinate = 0 := by
    change layer.coordinate (cut.translateUpper q) cut.coordinate = 0
    rw [cut.translateUpper_coordinate_self q (layer.isVertex_length q hq)]
    omega
  constructor
  · intro hvRow hqNe
    apply notBadStarOfZeroCoordinate cut.upperLayer cut.coordinate
      (by simpa [cut.upperLayer_dimension] using hcoordinate)
      (cut.translateUpper q) (cut.translateUpper v)
      (cut.upperLayer_dimension.trans hdimension) hqUpper hvUpper hqZero
    · change layer.coordinate (cut.translateUpper v) cut.coordinate = 0
      rw [cut.translateUpper_coordinate_self v (layer.isVertex_length v hv.1)]
      omega
    · intro hequal
      apply hqNe
      have hlifted := congrArg cut.liftUpper hequal
      rw [cut.liftUpper_translateUpper q (layer.isVertex_length q hq) (by omega),
        cut.liftUpper_translateUpper v (layer.isVertex_length v hv.1) hv.2] at hlifted
      exact hlifted
  · intro hdistance
    by_cases hbad :
        cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v)
    · right
      rcases hbad with hcorridor | hsmall
      · have hlocal := proper_half_reject_locality cut.upperLayer
          (cut.translateUpper v) (cut.translateUpper q) cut.coordinate
          hupperPositive hupperProper (cut.upperLayer_dimension.trans hdimension)
          (by simpa [cut.upperLayer_dimension] using hcoordinate)
          (Or.inl hqMinimum) (corridor_symm cut.upperLayer
            (cut.translateUpper q) (cut.translateUpper v) hcorridor)
        change layer.coordinate (cut.translateUpper v) cut.coordinate -
            layer.coordinate (cut.translateUpper q) cut.coordinate +
            (layer.coordinate (cut.translateUpper q) cut.coordinate -
              layer.coordinate (cut.translateUpper v) cut.coordinate) = 1 at hlocal
        rw [cut.translateUpper_coordinate_self q (layer.isVertex_length q hq),
          cut.translateUpper_coordinate_self v
            (layer.isVertex_length v hv.1)] at hlocal
        omega
      · have hclose := smallFactorStar_coordinateClose cut.upperLayer
          (cut.translateUpper q) (cut.translateUpper v) cut.coordinate
          (by simpa [cut.upperLayer_dimension] using hcoordinate) hsmall
        change layer.coordinate (cut.translateUpper q) cut.coordinate ≤
            layer.coordinate (cut.translateUpper v) cut.coordinate + 2 ∧
            layer.coordinate (cut.translateUpper v) cut.coordinate ≤
              layer.coordinate (cut.translateUpper q) cut.coordinate + 2 at hclose
        rw [cut.translateUpper_coordinate_self q (layer.isVertex_length q hq),
          cut.translateUpper_coordinate_self v
            (layer.isVertex_length v hv.1)] at hclose
        exact ⟨by omega, ⟨cut.translateUpper q, cut.translateUpper v, hsmall⟩⟩
    · exact Or.inl hbad

end PeelRoute

end BrualdiInterchange.TraversalT2
