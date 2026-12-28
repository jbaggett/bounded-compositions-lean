/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.ExceptionalShape
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Infrastructure
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints

/-!
# Lemma 6.5(ii): a blocked pair after peeling

The new ingredient is corridor inheritance. If the peeled pair is a corridor pair, its complete
internal row is unchanged in the parent: the two terminals lie one row farther inside the retained
half than the peeling boundary. Thus a pair unblocked in the parent can only become an exceptional
pair in the peeled graph. `exceptionalShape` then bounds the retained coordinate interval by four;
restoring the two peeled rows gives the required bound six.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private theorem corridor_of_internal_length_two
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (u v : Vertex) (hthree : layer.dimension = 3)
    (hu : layer.IsVertex u) (hv : layer.IsVertex v) (hne : u ≠ v)
    (hrow : layer.coordinate u view.rowCoordinate =
      layer.coordinate v view.rowCoordinate)
    (hlower : layer.rowLower view < layer.coordinate u view.rowCoordinate)
    (hupper : layer.coordinate u view.rowCoordinate < layer.rowUpper view)
    (hlength : layer.rowLength view (layer.coordinate u view.rowCoordinate) = 2) :
    layer.Corridor u v := by
  let displayed := layer.permute view
  let displayedU := view.permuteWord u
  let displayedV := view.permuteWord v
  have hdisplayedDimension : displayed.dimension = 3 := by
    simp [displayed]
  have hdisplayedU : displayed.IsVertex displayedU :=
    isVertex_permuteWord layer view u hthree hu
  have hdisplayedV : displayed.IsVertex displayedV :=
    isVertex_permuteWord layer view v hthree hv
  have hdisplayedRowU : displayed.coordinate displayedU 0 =
      layer.coordinate u view.rowCoordinate := by
    simpa [displayed, displayedU, OrderedPlanarView.toDisplayedIndex] using
      coordinate_permuteWord layer view u 0 (by omega)
  have hdisplayedRowV : displayed.coordinate displayedV 0 =
      layer.coordinate v view.rowCoordinate := by
    simpa [displayed, displayedV, OrderedPlanarView.toDisplayedIndex] using
      coordinate_permuteWord layer view v 0 (by omega)
  have hcanonical := corridor_rowEndpoints_of_internal_length_two displayed
    (layer.coordinate u view.rowCoordinate) hdisplayedDimension
    (by simpa [displayed] using hlower) (by simpa [displayed] using hupper)
    (by simpa [displayed] using hlength)
  have hboundsU := isVertex_planar_bounds displayed .view012 displayedU
    hdisplayedDimension hdisplayedU
  have hboundsV := isVertex_planar_bounds displayed .view012 displayedV
    hdisplayedDimension hdisplayedV
  have hcolumnWidth :
      displayed.columnUpper .view012 (layer.coordinate u view.rowCoordinate) =
        displayed.columnLower .view012 (layer.coordinate u view.rowCoordinate) + 1 := by
    simp only [rowLength] at hlength
    rw [if_pos ⟨le_of_lt hlower, le_of_lt hupper⟩] at hlength
    simpa [displayed] using (show
      displayed.columnUpper .view012 (layer.coordinate u view.rowCoordinate) =
        displayed.columnLower .view012 (layer.coordinate u view.rowCoordinate) + 1 by
          simp [displayed]
          omega)
  have hcolumnsNe : displayed.coordinate displayedU 1 ≠
      displayed.coordinate displayedV 1 := by
    intro hequal
    have hdisplayedNe : displayedU ≠ displayedV := by
      intro hequalWords
      apply hne
      have hrestored := congrArg view.restoreWord hequalWords
      rw [view.restoreWord_permuteWord u
          ((layer.isVertex_length u hu).trans hthree),
        view.restoreWord_permuteWord v
          ((layer.isVertex_length v hv).trans hthree)] at hrestored
      exact hrestored
    apply hdisplayedNe
    apply rowPosition_injective_on_vertices displayed .view012 displayedU displayedV
      hdisplayedDimension hdisplayedU hdisplayedV
    simp only [rowPosition, RowPosition.mk.injEq,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate]
    rw [hdisplayedRowU, hdisplayedRowV, hrow, hequal]
    simp
  have hcolumnCases :
      (displayed.coordinate displayedU 1 =
          displayed.columnLower .view012 (layer.coordinate u view.rowCoordinate) ∧
        displayed.coordinate displayedV 1 =
          displayed.columnUpper .view012 (layer.coordinate u view.rowCoordinate)) ∨
      (displayed.coordinate displayedV 1 =
          displayed.columnLower .view012 (layer.coordinate u view.rowCoordinate) ∧
        displayed.coordinate displayedU 1 =
          displayed.columnUpper .view012 (layer.coordinate u view.rowCoordinate)) := by
    have huColumn := hboundsU.2.2
    have hvColumn := hboundsV.2.2
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at huColumn hvColumn
    rw [hdisplayedRowU] at huColumn
    rw [hdisplayedRowV, ← hrow] at hvColumn
    omega
  have htarget : displayed.Corridor displayedU displayedV := by
    rcases hcolumnCases with hforward | hbackward
    · have huEndpoint := eq_rowLowerEndpoint_of_coordinates displayed displayedU
        (layer.coordinate u view.rowCoordinate) hdisplayedDimension hdisplayedU
        hdisplayedRowU hforward.1
      have hvEndpoint := eq_rowUpperEndpoint_of_coordinates displayed displayedV
        (layer.coordinate u view.rowCoordinate) hdisplayedDimension hdisplayedV
        (hdisplayedRowV.trans hrow.symm) hforward.2
      simpa [huEndpoint, hvEndpoint] using hcanonical
    · have hvEndpoint := eq_rowLowerEndpoint_of_coordinates displayed displayedV
        (layer.coordinate u view.rowCoordinate) hdisplayedDimension hdisplayedV
        (hdisplayedRowV.trans hrow.symm) hbackward.1
      have huEndpoint := eq_rowUpperEndpoint_of_coordinates displayed displayedU
        (layer.coordinate u view.rowCoordinate) hdisplayedDimension hdisplayedU
        hdisplayedRowU hbackward.2
      simpa [huEndpoint, hvEndpoint] using
        corridor_symm displayed (displayed.rowLowerEndpoint
          (layer.coordinate u view.rowCoordinate))
          (displayed.rowUpperEndpoint (layer.coordinate u view.rowCoordinate)) hcanonical
  exact (corridor_permuteWord_iff layer view u v hthree hu hv).1 htarget

set_option maxHeartbeats 1000000 in
-- The coordinate split normalizes six displayed views and their cut replacements.
private theorem topCorridorRowInherits
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hdimension : layer.dimension = 3) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (htop : TopPeel cut u v) (hcorridor : cut.lowerLayer.Corridor u v) :
    ∃ view : OrderedPlanarView,
      layer.coordinate u view.rowCoordinate = layer.coordinate v view.rowCoordinate ∧
      layer.rowLower view < layer.coordinate u view.rowCoordinate ∧
      layer.coordinate u view.rowCoordinate < layer.rowUpper view ∧
      layer.rowLength view (layer.coordinate u view.rowCoordinate) = 2 := by
  have huInside : layer.coordinate u cut.coordinate + 1 ≤ cut.cut := by
    rcases htop with ⟨hcut, huTop, _⟩
    omega
  have hvInside : layer.coordinate v cut.coordinate + 1 ≤ cut.cut := by
    rcases htop with ⟨hcut, _, hvTop⟩
    omega
  rcases hcorridor with
    ⟨_, _, _, hneHalf, view, _, hrow, hlower, hupper, hlength, _⟩
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      u a b c rfl).1 hu with ⟨ux, hux, uy, huy, uz, huz, rfl, husum⟩
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      v a b c rfl).1 hv with ⟨vx, hvx, vy, hvy, vz, hvz, rfl, hvsum⟩
  have husum' : ux + uy + uz = rank := by simpa using husum
  have hvsum' : vx + vy + vz = rank := by simpa using hvsum
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcutValue⟩
  have hcoordinateThree : coordinate < 3 := by
    simpa [BoundedCompositionLayer.dimension] using hcoordinate
  have hcutBasic : ([a, b, c].getD coordinate 0 : Nat) > cutValue := by
    simpa [BoundedCompositionLayer.capacity] using hcutValue
  have huInsideBasic : [ux, uy, uz].getD coordinate 0 + 1 ≤ cutValue := by
    simpa [BoundedCompositionLayer.coordinate] using huInside
  have hvInsideBasic : [vx, vy, vz].getD coordinate 0 + 1 ≤ cutValue := by
    simpa [BoundedCompositionLayer.coordinate] using hvInside
  refine ⟨view, ?_⟩
  by_cases hrowSplit : view.rowCoordinate = coordinate
  · interval_cases coordinate <;> cases view <;>
      simp [LayerCut.lowerLayer, replaceAt, rowLower, rowUpper, rowLength,
        columnLower, columnUpper, BoundedCompositionLayer.coordinate,
        BoundedCompositionLayer.capacity, min_def,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
        at hrowSplit hcutBasic hrow hlower hupper hlength ⊢ <;>
      split_ifs at hupper hlength ⊢ <;> omega
  · have hsplitNe : [ux, uy, uz].getD coordinate 0 ≠
        [vx, vy, vz].getD coordinate 0 := by
      intro hequal
      apply hneHalf
      interval_cases coordinate <;> cases view <;>
        simp [BoundedCompositionLayer.coordinate,
          OrderedPlanarView.rowCoordinate] at hrowSplit hrow hequal ⊢ <;> omega
    interval_cases coordinate <;> cases view
    all_goals simp only [OrderedPlanarView.rowCoordinate] at hrowSplit
    all_goals
      simp [LayerCut.lowerLayer, replaceAt, rowLower, rowUpper, rowLength,
        columnLower, columnUpper, BoundedCompositionLayer.coordinate,
        BoundedCompositionLayer.capacity, min_def,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
        at hrowSplit hsplitNe hcutBasic huInsideBasic hvInsideBasic hrow hlower
          hupper hlength ⊢
    all_goals split_ifs at hupper hlength ⊢ <;> omega

set_option maxHeartbeats 2000000 in
-- Upper translation adds a second coordinate split to the six displayed views.
private theorem bottomCorridorRowInherits
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hdimension : layer.dimension = 3) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hbottom : BottomPeel cut u v)
    (hcorridor : cut.upperLayer.Corridor
      (cut.translateUpper u) (cut.translateUpper v)) :
    ∃ view : OrderedPlanarView,
      layer.coordinate u view.rowCoordinate = layer.coordinate v view.rowCoordinate ∧
      layer.rowLower view < layer.coordinate u view.rowCoordinate ∧
      layer.coordinate u view.rowCoordinate < layer.rowUpper view ∧
      layer.rowLength view (layer.coordinate u view.rowCoordinate) = 2 := by
  have huInside : cut.cut + 2 ≤ layer.coordinate u cut.coordinate := by
    rcases hbottom with ⟨hcut, huBottom, _⟩
    omega
  have hvInside : cut.cut + 2 ≤ layer.coordinate v cut.coordinate := by
    rcases hbottom with ⟨hcut, _, hvBottom⟩
    omega
  rcases hcorridor with
    ⟨_, _, _, hneHalf, view, _, hrow, hlower, hupper, hlength, _⟩
  have hhalfBounds : cut.upperLayer.rowLower view ≤
        cut.upperLayer.coordinate (cut.translateUpper u) view.rowCoordinate ∧
      cut.upperLayer.coordinate (cut.translateUpper u) view.rowCoordinate ≤
        cut.upperLayer.rowUpper view :=
    ⟨le_of_lt hlower, le_of_lt hupper⟩
  rw [rowLength, if_pos hhalfBounds] at hlength
  have hrowParent : layer.coordinate u view.rowCoordinate =
      layer.coordinate v view.rowCoordinate := by
    change layer.coordinate (cut.translateUpper u) view.rowCoordinate =
      layer.coordinate (cut.translateUpper v) view.rowCoordinate at hrow
    by_cases hrowSplit : view.rowCoordinate = cut.coordinate
    · rw [hrowSplit,
        cut.translateUpper_coordinate_self u (layer.isVertex_length u hu),
        cut.translateUpper_coordinate_self v (layer.isVertex_length v hv)] at hrow
      rw [hrowSplit]
      omega
    · rw [cut.translateUpper_coordinate_of_ne u view.rowCoordinate hrowSplit,
        cut.translateUpper_coordinate_of_ne v view.rowCoordinate hrowSplit] at hrow
      exact hrow
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      u a b c rfl).1 hu with ⟨ux, hux, uy, huy, uz, huz, rfl, husum⟩
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      v a b c rfl).1 hv with ⟨vx, hvx, vy, hvy, vz, hvz, rfl, hvsum⟩
  have hneParent : [ux, uy, uz] ≠ [vx, vy, vz] := by
    intro hequal
    apply hneHalf
    rw [hequal]
  have husum' : ux + uy + uz = rank := by simpa using husum
  have hvsum' : vx + vy + vz = rank := by simpa using hvsum
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcutValue⟩
  have hcoordinateThree : coordinate < 3 := by
    simpa [BoundedCompositionLayer.dimension] using hcoordinate
  have hcutBasic : ([a, b, c].getD coordinate 0 : Nat) > cutValue := by
    simpa [BoundedCompositionLayer.capacity] using hcutValue
  have huInsideBasic : cutValue + 2 ≤ [ux, uy, uz].getD coordinate 0 := by
    simpa [BoundedCompositionLayer.coordinate] using huInside
  have hvInsideBasic : cutValue + 2 ≤ [vx, vy, vz].getD coordinate 0 := by
    simpa [BoundedCompositionLayer.coordinate] using hvInside
  refine ⟨view, ?_⟩
  by_cases hrowSplit : view.rowCoordinate = coordinate
  · have hbasic :
        ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).coordinate
            [ux, uy, uz] view.rowCoordinate =
          ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).coordinate
            [vx, vy, vz] view.rowCoordinate ∧
        ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).rowLower
            view < [ux, uy, uz].getD view.rowCoordinate 0 ∧
        [ux, uy, uz].getD view.rowCoordinate 0 <
          ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).rowUpper
            view := by
      interval_cases coordinate <;> cases view
      all_goals simp only [OrderedPlanarView.rowCoordinate] at hrowSplit
      all_goals
        simp [LayerCut.upperLayer, LayerCut.translateUpper, replaceAt, rowLower,
          rowUpper, BoundedCompositionLayer.coordinate,
          BoundedCompositionLayer.capacity, min_def,
          OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
          at hcutBasic huInsideBasic hvInsideBasic hrowParent hlower hupper ⊢
      all_goals split_ifs at hupper ⊢ <;> omega
    rcases hbasic with ⟨hrowParent, hlowerParent, hupperParent⟩
    refine ⟨hrowParent, hlowerParent, hupperParent, ?_⟩
    rw [rowLength, if_pos ⟨le_of_lt hlowerParent, le_of_lt hupperParent⟩]
    interval_cases coordinate <;> cases view
    all_goals simp only [OrderedPlanarView.rowCoordinate] at hrowSplit
    all_goals
      simp [LayerCut.upperLayer, LayerCut.translateUpper, replaceAt, columnLower,
        columnUpper, BoundedCompositionLayer.coordinate,
        BoundedCompositionLayer.capacity, min_def,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
        at hcutBasic huInsideBasic hvInsideBasic hlength ⊢
    all_goals split_ifs at hlength ⊢ <;> omega
  · have hsplitNe :
        ([ux, uy, uz].getD coordinate 0 - cutValue - 1) ≠
          ([vx, vy, vz].getD coordinate 0 - cutValue - 1) := by
      intro hequal
      apply hneParent
      interval_cases coordinate <;> cases view <;>
        simp [BoundedCompositionLayer.coordinate,
          OrderedPlanarView.rowCoordinate]
          at hrowSplit hrowParent hequal huInsideBasic hvInsideBasic ⊢ <;> omega
    have hbasic :
        ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).coordinate
            [ux, uy, uz] view.rowCoordinate =
          ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).coordinate
            [vx, vy, vz] view.rowCoordinate ∧
        ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).rowLower
            view < [ux, uy, uz].getD view.rowCoordinate 0 ∧
        [ux, uy, uz].getD view.rowCoordinate 0 <
          ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).rowUpper
            view := by
      interval_cases coordinate <;> cases view
      all_goals simp only [OrderedPlanarView.rowCoordinate] at hrowSplit
      all_goals
        simp [LayerCut.upperLayer, LayerCut.translateUpper, replaceAt, rowLower,
          rowUpper, BoundedCompositionLayer.coordinate,
          BoundedCompositionLayer.capacity, min_def,
          OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
          at hsplitNe hcutBasic huInsideBasic hvInsideBasic hrowParent hlower hupper ⊢
      all_goals split_ifs at hupper ⊢ <;> omega
    rcases hbasic with ⟨hrowParent, hlowerParent, hupperParent⟩
    refine ⟨hrowParent, hlowerParent, hupperParent, ?_⟩
    rw [rowLength, if_pos ⟨le_of_lt hlowerParent, le_of_lt hupperParent⟩]
    interval_cases coordinate <;> cases view
    all_goals simp only [OrderedPlanarView.rowCoordinate] at hrowSplit
    all_goals
      simp [LayerCut.upperLayer, LayerCut.translateUpper, replaceAt, columnLower,
        columnUpper, BoundedCompositionLayer.coordinate,
        BoundedCompositionLayer.capacity, min_def,
        OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
        at hsplitNe hcutBasic huInsideBasic hvInsideBasic hrowParent husum'
          hvsum' hlength ⊢
    all_goals split_ifs at hlength ⊢ <;> omega

private theorem topRangeBound
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hdimension : layer.dimension = 3) (hu : layer.IsVertex u)
    (htop : TopPeel cut u v)
    (hhalf : cut.lowerLayer.t1 cut.coordinate ≤
      cut.lowerLayer.t0 cut.coordinate + 4) :
    layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6 := by
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have ht0le : layer.t0 cut.coordinate ≤ layer.coordinate u cut.coordinate :=
    coordinateMinimum_le_coordinate_of_isVertex layer cut.coordinate u hdimension
      hcoordinate hu
  rcases htop with ⟨htop, huTop, _⟩
  have hspan : layer.t0 cut.coordinate + 3 ≤ layer.t1 cut.coordinate := by
    omega
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcutValue⟩
  have hcoordinateThree : coordinate < 3 := by
    simpa [BoundedCompositionLayer.dimension] using hcoordinate
  change cutValue + 2 =
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).t1
      coordinate at htop
  change
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).t0
        coordinate + 3 ≤
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).t1
        coordinate at hspan
  interval_cases coordinate <;>
    simp [LayerCut.lowerLayer, replaceAt, BoundedCompositionLayer.t0,
      BoundedCompositionLayer.t1, BoundedCompositionLayer.totalCapacity,
      BoundedCompositionLayer.capacity, BoundedCompositionLayer.coordinate,
      min_def] at * <;>
    split_ifs at * <;> omega

private theorem bottomRangeBound
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hdimension : layer.dimension = 3) (hbottom : BottomPeel cut u v)
    (hhalf : cut.upperLayer.t1 cut.coordinate ≤
      cut.upperLayer.t0 cut.coordinate + 4) :
    layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6 := by
  rcases hbottom with ⟨hbottom, _, _⟩
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcutValue⟩
  have hcoordinateThree : coordinate < 3 := by
    simpa [BoundedCompositionLayer.dimension] using hcoordinate
  interval_cases coordinate <;>
    simp [LayerCut.upperLayer, replaceAt, BoundedCompositionLayer.t0,
      BoundedCompositionLayer.t1, BoundedCompositionLayer.totalCapacity,
      BoundedCompositionLayer.capacity, min_def] at hbottom hhalf ⊢ <;>
    split_ifs at hhalf ⊢ <;> omega

/-- Lemma 6.5(ii): a pair blocked only after peeling forces an exceptional short half. -/
theorem peelBlocked : PeelBlockedStatement := by
  intro layer cut u v hthree hu hv hne hnotBad
  have hdimension : layer.dimension = 3 := hthree.2.2
  have hsetup := peelSetup layer cut u v hthree hu hv hne
  constructor
  · intro htop hbadHalf
    rcases hbadHalf with hcorridor | hsmall
    · exfalso
      apply hnotBad
      left
      rcases topCorridorRowInherits layer cut u v hdimension hu hv htop hcorridor with
        ⟨view, hrow, hlower, hupper, hlength⟩
      exact corridor_of_internal_length_two layer view u v hdimension hu hv hne
        hrow hlower hupper hlength
    · have hproperHalf : ProperThreeBin cut.lowerLayer := (hsetup.1 htop).1
      have hhas : HasExceptionalPair cut.lowerLayer := ⟨u, v, hsmall⟩
      have hcoordinate : cut.coordinate < 3 := by
        rw [← hdimension]
        exact cut.coordinate_lt_dimension
      have hshape := exceptionalShape cut.lowerLayer hproperHalf hhas cut.coordinate
        hcoordinate
      exact ⟨hhas, topRangeBound layer cut u v hdimension hu htop hshape.1⟩
  · intro hbottom hbadHalf
    rcases hbadHalf with hcorridor | hsmall
    · exfalso
      apply hnotBad
      left
      rcases bottomCorridorRowInherits layer cut u v hdimension hu hv hbottom hcorridor with
        ⟨view, hrow, hlower, hupper, hlength⟩
      exact corridor_of_internal_length_two layer view u v hdimension hu hv hne
        hrow hlower hupper hlength
    · have hproperHalf : ProperThreeBin cut.upperLayer := (hsetup.2 hbottom).1
      have hhas : HasExceptionalPair cut.upperLayer :=
        ⟨cut.translateUpper u, cut.translateUpper v, hsmall⟩
      have hcoordinate : cut.coordinate < 3 := by
        rw [← hdimension]
        exact cut.coordinate_lt_dimension
      have hshape := exceptionalShape cut.upperLayer hproperHalf hhas cut.coordinate
        hcoordinate
      exact ⟨hhas, bottomRangeBound layer cut u v hdimension hbottom hshape.1⟩

end PeelRoute

end BrualdiInterchange.TraversalT2
