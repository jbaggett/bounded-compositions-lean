/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorCrossWitness

/-!
# The thirteen exceptional presentations

An exceptional pair puts the active normalization in the existing finite carrier of small active
presentations. Filtering that carrier by the reflected `SmallFactorStar` predicate leaves exactly
the thirteen presentations of Lemma 2.8 (i). A kernel computation on those thirteen presentations
checks the two shape facts used later: every capacity is at most four, and a coordinate of capacity
four has singleton extreme rows.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def SmallActivePresentation.hasExceptionalPairB
    (presentation : SmallActivePresentation) : Bool :=
  presentation.layer.vertices.any fun left =>
    presentation.layer.vertices.any fun right =>
      presentation.layer.smallFactorStarB left right

private def exceptionalActivePresentations : List SmallActivePresentation :=
  eligibleSmallActivePresentations.filter SmallActivePresentation.hasExceptionalPairB

private def SmallActivePresentation.hasExceptionalShapeB
    (presentation : SmallActivePresentation) : Bool :=
  (List.range 3).all fun i =>
    decide (presentation.layer.capacity i ≤ 4) &&
      if decide (presentation.layer.capacity i = 4) then
        presentation.layer.vertices.all fun x =>
          presentation.layer.vertices.all fun y =>
            decide (((presentation.layer.coordinate x i = 0 ∧
                presentation.layer.coordinate y i = 0) ∨
              (presentation.layer.coordinate x i = presentation.layer.capacity i ∧
                presentation.layer.coordinate y i = presentation.layer.capacity i)) → x = y)
      else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- The kernel evaluates the finite exceptional-presentation filter.
private theorem exceptionalActivePresentations_length :
    exceptionalActivePresentations.length = 13 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- The kernel checks the endpoint property on the thirteen retained presentations.
private theorem exceptionalShapeReflectionB_eq_true :
    exceptionalActivePresentations.all
      SmallActivePresentation.hasExceptionalShapeB = true := by
  decide

private theorem normalizePlanarWord_injective
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3) :
    ∀ first, layer.IsVertex first →
      ∀ second, layer.IsVertex second →
        layer.normalizePlanarWord first = layer.normalizePlanarWord second → first = second := by
  intro first hfirst second hsecond hequal
  have hfirstLength := layer.isVertex_length first hfirst
  have hsecondLength := layer.isVertex_length second hsecond
  apply List.ext_get
  · exact hfirstLength.trans hsecondLength.symm
  · intro index hindexFirst hindexSecond
    have hindex : index < 3 := by omega
    have hcoordinate := congrArg
      (fun word => layer.normalizePlanar.coordinate word index) hequal
    rw [coordinate_normalizePlanarWord layer first index hdimension hindex hfirst,
      coordinate_normalizePlanarWord layer second index hdimension hindex hsecond]
      at hcoordinate
    have hminimumFirst := coordinateMinimum_le_coordinate_of_isVertex
      layer index first hdimension hindex hfirst
    have hminimumSecond := coordinateMinimum_le_coordinate_of_isVertex
      layer index second hdimension hindex hsecond
    have hequalCoordinate :
        layer.coordinate first index = layer.coordinate second index := by
      omega
    rw [List.get_eq_getElem, List.get_eq_getElem]
    calc
      first[index] = first.getD index 0 :=
        (List.getD_eq_getElem first 0 hindexFirst).symm
      _ = second.getD index 0 := by
        simpa [BoundedCompositionLayer.coordinate] using hequalCoordinate
      _ = second[index] := List.getD_eq_getElem second 0 hindexSecond

private theorem exceptionalPresentation
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) (hsmall : layer.SmallFactorStar left right) :
    ∃ presentation ∈ exceptionalActivePresentations,
      layer.normalizePlanar = presentation.layer := by
  obtain ⟨presentation, hpresentation, _⟩ :=
    exists_unique_smallActivePresentation_of_smallFactorStar layer left right
      hpositive hproper hdimension hleft hright hsmall
  have hsmallNormalized : layer.normalizePlanar.SmallFactorStar
      (layer.normalizePlanarWord left) (layer.normalizePlanarWord right) :=
    (smallFactorStar_normalizePlanarWord_iff layer left right hpositive hproper
      hdimension hleft hright).2 hsmall
  have hleftNormalized := isVertex_normalizePlanarWord layer left hdimension hleft
  have hrightNormalized := isVertex_normalizePlanarWord layer right hdimension hright
  have horder : layer.normalizePlanar.vertices.length ≤ 10 :=
    vertices_length_le_ten_of_smallFactorStar layer.normalizePlanar _ _ hsmallNormalized
  have hnormalizedPositive :=
    normalizePlanar_positiveCapacities layer hpositive hproper hdimension
  have hnormalizedProper :=
    normalizePlanar_properRank layer hpositive hproper hdimension
  have hnormalizedActive :=
    normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension
  have heligible : presentation ∈ eligibleSmallActivePresentations := by
    apply presentation.mem_eligibleSmallActivePresentations
    · simpa [← hpresentation] using hnormalizedPositive
    · simpa [← hpresentation] using hnormalizedProper
    · simpa [← hpresentation] using hnormalizedActive
    · simpa [← hpresentation] using horder
  have hexceptional : presentation ∈ exceptionalActivePresentations := by
    rw [exceptionalActivePresentations, List.mem_filter]
    refine ⟨heligible, ?_⟩
    simp only [SmallActivePresentation.hasExceptionalPairB, List.any_eq_true]
    refine ⟨layer.normalizePlanarWord left, ?_, layer.normalizePlanarWord right, ?_, ?_⟩
    · change layer.normalizePlanarWord left ∈ layer.normalizePlanar.vertices at hleftNormalized
      simpa [← hpresentation] using hleftNormalized
    · change layer.normalizePlanarWord right ∈ layer.normalizePlanar.vertices at hrightNormalized
      simpa [← hpresentation] using hrightNormalized
    · simpa [← hpresentation] using
        (smallFactorStarB_eq_true_iff layer.normalizePlanar
          (layer.normalizePlanarWord left) (layer.normalizePlanarWord right)).2
          hsmallNormalized
  exact ⟨presentation, hexceptional, hpresentation⟩

private theorem exceptionalPresentationShape
    (presentation : SmallActivePresentation)
    (hpresentation : presentation ∈ exceptionalActivePresentations) (i : Nat) (hi : i < 3) :
      presentation.layer.capacity i ≤ 4 ∧
      (presentation.layer.capacity i = 4 →
        ∀ x y : Vertex, presentation.layer.IsVertex x → presentation.layer.IsVertex y →
          ((presentation.layer.coordinate x i = 0 ∧
              presentation.layer.coordinate y i = 0) ∨
            (presentation.layer.coordinate x i = presentation.layer.capacity i ∧
              presentation.layer.coordinate y i = presentation.layer.capacity i)) → x = y) := by
  have hall : ∀ current ∈ exceptionalActivePresentations,
      SmallActivePresentation.hasExceptionalShapeB current = true := by
    simpa only [List.all_eq_true] using
      exceptionalShapeReflectionB_eq_true
  have hshape := hall presentation hpresentation
  simp only [SmallActivePresentation.hasExceptionalShapeB, List.all_eq_true] at hshape
  have hcoordinate := hshape i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hcoordinate
  refine ⟨of_decide_eq_true hcoordinate.1, ?_⟩
  intro hfour x y hx hy hextreme
  have hfourDecide : decide (presentation.layer.capacity i = 4) = true := by
    simp [hfour]
  rw [if_pos hfourDecide] at hcoordinate
  simp only [List.all_eq_true] at hcoordinate
  exact of_decide_eq_true (hcoordinate.2 x hx y hy) hextreme

/-- Every exceptional presentation has width at most four in every coordinate; width four forces
singleton extreme rows. -/
theorem exceptionalShape : ExceptionalShapeStatement := by
  intro layer hthree hexceptional i hi
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  obtain ⟨left, right, hsmall⟩ := hexceptional
  have hleft := hsmall.2.1
  have hright := hsmall.2.2.1
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    exceptionalPresentation layer left right hpositive hproper hdimension
      hleft hright hsmall
  have hshape := exceptionalPresentationShape presentation hpresentationMem i hi
  have hcapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
      layer i hdimension hi hproper
  have hminimum := coordinateMinimum_le_coordinate_of_isVertex
    layer i left hdimension hi hleft
  have hmaximum := coordinate_le_coordinateMaximum_of_isVertex
    layer i left hdimension hi hleft
  constructor
  · rw [hpresentation] at hcapacity
    rw [t0_eq_coordinateMinimum, t1_eq_coordinateMaximum]
    omega
  · intro hwidth x y hx hy hextreme
    have hnormalizedCapacity : presentation.layer.capacity i = 4 := by
      rw [← hpresentation, hcapacity]
      rw [t0_eq_coordinateMinimum, t1_eq_coordinateMaximum] at hwidth
      omega
    have hxNormalized := isVertex_normalizePlanarWord layer x hdimension hx
    have hyNormalized := isVertex_normalizePlanarWord layer y hdimension hy
    have hxCoordinate := coordinate_normalizePlanarWord layer x i hdimension hi hx
    have hyCoordinate := coordinate_normalizePlanarWord layer y i hdimension hi hy
    have hnormalizedExtreme :
        (presentation.layer.coordinate (layer.normalizePlanarWord x) i = 0 ∧
            presentation.layer.coordinate (layer.normalizePlanarWord y) i = 0) ∨
          (presentation.layer.coordinate (layer.normalizePlanarWord x) i =
              presentation.layer.capacity i ∧
            presentation.layer.coordinate (layer.normalizePlanarWord y) i =
              presentation.layer.capacity i) := by
      rw [← hpresentation]
      rcases hextreme with hlower | hupper
      · left
        rw [t0_eq_coordinateMinimum] at hlower
        constructor <;> omega
      · right
        rw [t1_eq_coordinateMaximum] at hupper
        constructor <;> omega
    have hequalNormalized := hshape.2 hnormalizedCapacity
      (layer.normalizePlanarWord x) (layer.normalizePlanarWord y)
      (by simpa [← hpresentation] using hxNormalized)
      (by simpa [← hpresentation] using hyNormalized) hnormalizedExtreme
    exact normalizePlanarWord_injective layer hdimension x hx y hy hequalNormalized

end PeelRoute

end BrualdiInterchange.TraversalT2
