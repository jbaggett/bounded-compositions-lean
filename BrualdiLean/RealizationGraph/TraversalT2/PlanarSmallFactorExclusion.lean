/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport
import Mathlib.Tactic

/-! # Traversal T2: exclusion of Bad* on an extreme interface row

This module performs the bounded eighteen-row check needed by the proper side
of the E11 corner witness.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- The necessary normalized position of a word whose coordinate zero is
zero.  Depending on the obstruction view, it is in the first row, at the
first column, or at the last column recorded by the row profile. -/
def ZeroCoordinatePosition (view : OrderedPlanarView) (profile : List Nat)
    (position : RowPosition) : Prop :=
  match view with
  | .view012 | .view021 => position.row = 0
  | .view102 | .view201 => position.column = 0
  | .view120 | .view210 =>
      position.column + 1 = profile.getD position.row 0

instance (view : OrderedPlanarView) (profile : List Nat)
    (position : RowPosition) :
    Decidable (ZeroCoordinatePosition view profile position) := by
  cases view <;> simp only [ZeroCoordinatePosition] <;> infer_instance

namespace BoundedCompositionLayer

/-- A concrete zero in coordinate zero forces the corresponding normalized
position to the appropriate extreme of every displayed obstruction view. -/
theorem zeroCoordinatePosition_of_coordinate_zero
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word)
    (hzero : layer.coordinate word 0 = 0) :
    ZeroCoordinatePosition view (layer.rowProfile view)
      (layer.rowPosition view word) := by
  have hlength := rowProfile_getD_rowPosition layer view word hdimension hword
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view with
  | view012 | view021 | view102 | view201 =>
      simp [ZeroCoordinatePosition, rowPosition, coordinate,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hzero ⊢
      omega
  | view120 =>
      simp only [ZeroCoordinatePosition]
      rw [hlength]
      simp only [rowLength]
      rw [if_pos ⟨hbounds.1, hbounds.2.1⟩]
      simp [rowPosition, coordinate, columnLower, columnUpper, capacity,
        hcapacities, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hzero ⊢
      omega
  | view210 =>
      simp only [ZeroCoordinatePosition]
      rw [hlength]
      simp only [rowLength]
      rw [if_pos ⟨hbounds.1, hbounds.2.1⟩]
      simp [rowPosition, coordinate, columnLower, columnUpper, capacity,
        hcapacities, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hzero ⊢
      omega

/-- No row in the frozen eighteen-row SmallFactor* table can place both
marked vertices in coordinate zero's zero row. -/
theorem not_smallFactorStar_of_zero_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftZero : layer.coordinate left 0 = 0)
    (hrightZero : layer.coordinate right 0 = 0) :
    ¬ layer.SmallFactorStar left right := by
  rintro ⟨_, _, _, _, _, view, _, literal, hliteral, hprofile, hpositions⟩
  have hleftPosition := zeroCoordinatePosition_of_coordinate_zero layer view
    left hdimension hleft hleftZero
  have hrightPosition := zeroCoordinatePosition_of_coordinate_zero layer view
    right hdimension hright hrightZero
  rw [hprofile] at hleftPosition hrightPosition
  simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil,
    or_false] at hliteral
  rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals cases view
  all_goals rcases hpositions with hpositions | hpositions
  all_goals simp_all [ZeroCoordinatePosition]

/-- Distinct vertices in coordinate zero's zero row are Bad*-negative. -/
theorem not_badStar_of_distinct_zero_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftZero : layer.coordinate left 0 = 0)
    (hrightZero : layer.coordinate right 0 = 0)
    (hne : left ≠ right) :
    ¬ layer.BadStar left right := by
  rintro (hcorridor | hsmall)
  · exact not_corridor_of_distinct_zero_coordinate layer left right hdimension
      hleft hright hleftZero hrightZero hne hcorridor
  · exact not_smallFactorStar_of_zero_coordinate layer left right hdimension
      hleft hright hleftZero hrightZero hsmall

/-- The proper-side E11 DA constructor.  Effective dimension three is
derived by `da_of_proper_half`; the large-dimension branch is never used. -/
theorem da_of_proper_zero_coordinate_pair
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleftZero : layer.coordinate left 0 = 0)
    (hrightZero : layer.coordinate right 0 = 0)
    (hne : left ≠ right) :
    layer.DegenerateAwarePair left right := by
  exact da_of_proper_half layer left right hleft hright hpositive hproper
    hdimension hne
    (not_badStar_of_distinct_zero_coordinate layer left right hdimension
      hleft hright hleftZero hrightZero hne)

/-- The reflected extreme-row form: two distinct vertices at the maximum of
coordinate zero are Bad*-negative.  Complementation reduces this to the
zero-coordinate table check above. -/
theorem not_badStar_of_distinct_max_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftMax : layer.coordinate left 0 = layer.capacity 0)
    (hrightMax : layer.coordinate right 0 = layer.capacity 0)
    (hne : left ≠ right) :
    ¬ layer.BadStar left right := by
  have hleftComplement := isVertex_complementWord layer left hdimension hleft
  have hrightComplement := isVertex_complementWord layer right hdimension hright
  have hleftZero : layer.globalComplement.coordinate
      (layer.complementWord left) 0 = 0 := by
    rw [coordinate_complementWord layer left 0 hdimension
      ((layer.isVertex_length left hleft).trans hdimension) (by omega),
      hleftMax]
    omega
  have hrightZero : layer.globalComplement.coordinate
      (layer.complementWord right) 0 = 0 := by
    rw [coordinate_complementWord layer right 0 hdimension
      ((layer.isVertex_length right hright).trans hdimension) (by omega),
      hrightMax]
    omega
  have hneComplement : layer.complementWord left ≠ layer.complementWord right := by
    intro hequal
    apply hne
    have := congrArg layer.globalComplement.complementWord hequal
    simpa [complementWord_complementWord layer left hdimension hleft,
      complementWord_complementWord layer right hdimension hright] using this
  intro hbad
  have hbadComplement :=
    (badStar_complementWord_iff layer left right hdimension hleft hright).2 hbad
  exact not_badStar_of_distinct_zero_coordinate layer.globalComplement
    (layer.complementWord left) (layer.complementWord right)
    (by simpa using hdimension) hleftComplement hrightComplement
    hleftZero hrightZero hneComplement hbadComplement

/-- The proper-side DA constructor at the reflected maximum interface row. -/
theorem da_of_proper_max_coordinate_pair
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleftMax : layer.coordinate left 0 = layer.capacity 0)
    (hrightMax : layer.coordinate right 0 = layer.capacity 0)
    (hne : left ≠ right) :
    layer.DegenerateAwarePair left right := by
  exact da_of_proper_half layer left right hleft hright hpositive hproper
    hdimension hne
    (not_badStar_of_distinct_max_coordinate layer left right hdimension
      hleft hright hleftMax hrightMax hne)

/-- Complete the proper upper side of a coordinate-zero crossing.  Translation
puts both selected vertices in the zero interface row. -/
theorem upperLayer_da_of_distinct_crossing_terminal_of_proper
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (lowerInterface upperInterface upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate)
    (hedge : current.CrossingEdge lowerInterface upperInterface)
    (hterminal : layer.IsVertex upperTerminal)
    (hterminalCoordinate :
      layer.coordinate upperTerminal current.coordinate = current.cut + 1)
    (hne : upperInterface ≠ upperTerminal) :
    current.upperLayer.DegenerateAwarePair
      (current.translateUpper upperInterface)
      (current.translateUpper upperTerminal) := by
  have hhalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer current hpositive hproper hdimension ht1
  have hinterfaceUpper : current.OnUpperSide upperInterface :=
    ⟨hedge.1.2.1, by rw [hedge.2.2]; omega⟩
  have hterminalUpper : current.OnUpperSide upperTerminal :=
    ⟨hterminal, by rw [hterminalCoordinate]; omega⟩
  have hinterfaceHalf :=
    current.upperLayer_isVertex_translateUpper upperInterface hinterfaceUpper
  have hterminalHalf :=
    current.upperLayer_isVertex_translateUpper upperTerminal hterminalUpper
  have hinterfaceZero : current.upperLayer.coordinate
      (current.translateUpper upperInterface) 0 = 0 := by
    have hlength := layer.isVertex_length upperInterface hedge.1.2.1
    have hself := current.translateUpper_coordinate_self upperInterface hlength
    rw [hedge.2.2] at hself
    rw [hcoordinate] at hself
    change (current.translateUpper upperInterface).getD 0 0 = 0
    change (current.translateUpper upperInterface).getD 0 0 =
      current.cut + 1 - current.cut - 1 at hself
    omega
  have hterminalZero : current.upperLayer.coordinate
      (current.translateUpper upperTerminal) 0 = 0 := by
    have hlength := layer.isVertex_length upperTerminal hterminal
    have hself := current.translateUpper_coordinate_self upperTerminal hlength
    rw [hterminalCoordinate] at hself
    rw [hcoordinate] at hself
    change (current.translateUpper upperTerminal).getD 0 0 = 0
    change (current.translateUpper upperTerminal).getD 0 0 =
      current.cut + 1 - current.cut - 1 at hself
    omega
  have htranslatedNe : current.translateUpper upperInterface ≠
      current.translateUpper upperTerminal := by
    intro hequal
    apply hne
    rw [← current.liftUpper_translateUpper upperInterface
        (layer.isVertex_length upperInterface hedge.1.2.1)
        hinterfaceUpper.2,
      ← current.liftUpper_translateUpper upperTerminal
        (layer.isVertex_length upperTerminal hterminal) hterminalUpper.2,
      hequal]
  exact da_of_proper_zero_coordinate_pair current.upperLayer
    (current.translateUpper upperInterface)
    (current.translateUpper upperTerminal) hinterfaceHalf hterminalHalf
    hhalf.1 hhalf.2.1 (current.upperLayer_dimension.trans hdimension)
    hinterfaceZero hterminalZero htranslatedNe

/-- Complete the proper lower side of a coordinate-zero crossing.  Both
selected vertices lie at the maximum of the lower half's split coordinate. -/
theorem lowerLayer_da_of_distinct_terminal_crossing_of_proper
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (lowerTerminal lowerInterface upperInterface : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0)
    (ht0 : layer.t0 current.coordinate < current.cut)
    (hedge : current.CrossingEdge lowerInterface upperInterface)
    (hterminal : layer.IsVertex lowerTerminal)
    (hterminalCoordinate :
      layer.coordinate lowerTerminal current.coordinate = current.cut)
    (hne : lowerTerminal ≠ lowerInterface) :
    current.lowerLayer.DegenerateAwarePair lowerTerminal lowerInterface := by
  have hhalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer current hpositive hproper hdimension ht0
  have hterminalHalf : current.lowerLayer.IsVertex lowerTerminal :=
    current.lowerLayer_isVertex_of_onLowerSide lowerTerminal
      ⟨hterminal, by rw [hterminalCoordinate]⟩
  have hinterfaceHalf : current.lowerLayer.IsVertex lowerInterface :=
    current.lowerLayer_isVertex_of_onLowerSide lowerInterface
      ⟨hedge.1.1, by rw [hedge.2.1]⟩
  have hterminalMax : current.lowerLayer.coordinate lowerTerminal 0 =
      current.lowerLayer.capacity 0 := by
    rw [← hcoordinate]
    rw [current.lowerLayer_capacity_self]
    simpa only [BoundedCompositionLayer.coordinate] using hterminalCoordinate
  have hinterfaceMax : current.lowerLayer.coordinate lowerInterface 0 =
      current.lowerLayer.capacity 0 := by
    rw [← hcoordinate]
    rw [current.lowerLayer_capacity_self]
    simpa only [BoundedCompositionLayer.coordinate] using hedge.2.1
  exact da_of_proper_max_coordinate_pair current.lowerLayer lowerTerminal
    lowerInterface hterminalHalf hinterfaceHalf hhalf.1 hhalf.2.1
    (current.lowerLayer_dimension.trans hdimension) hterminalMax hinterfaceMax hne

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
