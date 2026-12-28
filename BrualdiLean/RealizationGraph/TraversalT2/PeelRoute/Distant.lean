/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Rail
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Rejection

/-! # Lemma 6.3: cuts between distant terminals -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private theorem properCut_of_bounds
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hthree : ProperThreeBin layer)
    (hlower : layer.t0 cut.coordinate < cut.cut)
    (hupper : cut.cut + 1 < layer.t1 cut.coordinate) :
    ProperCut cut := by
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  have hstructure := halfStructure layer cut hpositive hproper
    (le_of_lt hlower) (le_of_lt hupper)
  have hhalves := hstructure.2.2.2.2.mpr ⟨hlower, hupper⟩
  exact hstructure.2.2.2.2.mp hhalves

private theorem translateUpper_ne_of_ne
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (left right : Vertex) (hleft : cut.OnUpperSide left)
    (hright : cut.OnUpperSide right) (hne : left ≠ right) :
    cut.translateUpper left ≠ cut.translateUpper right := by
  intro hequal
  apply hne
  have hlifted := congrArg cut.liftUpper hequal
  rw [cut.liftUpper_translateUpper left
      (layer.isVertex_length left hleft.1) hleft.2,
    cut.liftUpper_translateUpper right
      (layer.isVertex_length right hright.1) hright.2] at hlifted
  exact hlifted

/-- Lemma 6.3, in its three stated cases. -/
theorem distantTerminals : DistantTerminalsStatement := by
  intro layer cut u v hthree hu hv hcase
  have hpositive := hthree.1
  have hproper := hthree.2.1
  have hdimension := hthree.2.2
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have huMinimum : layer.t0 cut.coordinate ≤
      layer.coordinate u cut.coordinate := by
    rw [t0_eq_coordinateMinimum]
    exact coordinateMinimum_le_coordinate_of_isVertex layer cut.coordinate u
      hdimension hcoordinate hu
  have hvMaximum : layer.coordinate v cut.coordinate ≤
      layer.t1 cut.coordinate := by
    rw [t1_eq_coordinateMaximum]
    exact coordinate_le_coordinateMaximum_of_isVertex layer cut.coordinate v
      hdimension hcoordinate hv
  rcases hcase with ⟨hgap, hfar | hnearLower | hnearUpper⟩
  · rcases hfar with ⟨hcut, hgapSeven⟩
    have hlowerBound : layer.t0 cut.coordinate < cut.cut := by omega
    have hupperBound : cut.cut + 1 < layer.t1 cut.coordinate := by omega
    have hproperCut := properCut_of_bounds layer cut hthree hlowerBound hupperBound
    have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
    have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
    obtain ⟨p, q, hcrossing, hpNe⟩ :=
      (rail layer cut u hthree hproperCut).1
    have hqNe : q ≠ v := by
      intro hequal
      have hqRow := hcrossing.2.2
      rw [hequal] at hqRow
      omega
    have htranslateNe := translateUpper_ne_of_ne cut q v
      ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩ hvUpper hqNe
    have hlowerBad : ¬ cut.lowerLayer.BadStar u p := by
      rcases (rejectionLower layer cut u p hthree hproperCut huLower
        hcrossing.1.1 hcrossing.2.1).2 (by omega) with hnot | hexc
      · exact hnot
      · omega
    have hupperBad :
        ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v) := by
      rcases (rejectionUpper layer cut v q hthree hproperCut hvUpper
        hcrossing.1.2.1 hcrossing.2.2).2 (by omega) with hnot | hexc
      · exact hnot
      · omega
    exact ⟨hproperCut, ⟨huLower, hvUpper⟩, p, q,
      hcrossing, hpNe, hlowerBad, htranslateNe, hupperBad⟩
  · rcases hnearLower with ⟨hcut, huAbove, hwide | hnotExceptional⟩
    · have hlowerBound : layer.t0 cut.coordinate < cut.cut := by omega
      have hupperBound : cut.cut + 1 < layer.t1 cut.coordinate := by omega
      have hproperCut := properCut_of_bounds layer cut hthree hlowerBound hupperBound
      have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
      have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
      obtain ⟨p, q, hcrossing, hpNe⟩ :=
        (rail layer cut u hthree hproperCut).1
      have hqNe : q ≠ v := by
        intro hequal
        have hqRow := hcrossing.2.2
        rw [hequal] at hqRow
        omega
      have htranslateNe := translateUpper_ne_of_ne cut q v
        ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩ hvUpper hqNe
      have hlowerBad :=
        (rejectionLower layer cut u p hthree hproperCut huLower
          hcrossing.1.1 hcrossing.2.1).1 (by omega) hpNe
      have hupperBad :
          ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v) := by
        rcases (rejectionUpper layer cut v q hthree hproperCut hvUpper
          hcrossing.1.2.1 hcrossing.2.2).2 (by omega) with hnot | hexc
        · exact hnot
        · omega
      exact ⟨hproperCut, ⟨huLower, hvUpper⟩, p, q,
        hcrossing, hpNe, hlowerBad, htranslateNe, hupperBad⟩
    · have hlowerBound : layer.t0 cut.coordinate < cut.cut := by omega
      have hupperBound : cut.cut + 1 < layer.t1 cut.coordinate := by omega
      have hproperCut := properCut_of_bounds layer cut hthree hlowerBound hupperBound
      have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
      have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
      obtain ⟨p, q, hcrossing, hpNe⟩ :=
        (rail layer cut u hthree hproperCut).1
      have hqNe : q ≠ v := by
        intro hequal
        have hqRow := hcrossing.2.2
        rw [hequal] at hqRow
        omega
      have htranslateNe := translateUpper_ne_of_ne cut q v
        ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩ hvUpper hqNe
      have hlowerBad :=
        (rejectionLower layer cut u p hthree hproperCut huLower
          hcrossing.1.1 hcrossing.2.1).1 (by omega) hpNe
      have hupperBad :
          ¬ cut.upperLayer.BadStar (cut.translateUpper q) (cut.translateUpper v) := by
        rcases (rejectionUpper layer cut v q hthree hproperCut hvUpper
          hcrossing.1.2.1 hcrossing.2.2).2 (by omega) with hnot | hexc
        · exact hnot
        · exact False.elim (hnotExceptional hexc.2)
      exact ⟨hproperCut, ⟨huLower, hvUpper⟩, p, q,
        hcrossing, hpNe, hlowerBad, htranslateNe, hupperBad⟩
  · rcases hnearUpper with ⟨hcut, hvBelow, hwide | hnotExceptional⟩
    · have hlowerBound : layer.t0 cut.coordinate < cut.cut := by omega
      have hupperBound : cut.cut + 1 < layer.t1 cut.coordinate := by omega
      have hproperCut := properCut_of_bounds layer cut hthree hlowerBound hupperBound
      have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
      have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
      obtain ⟨p, q, hcrossing, hqNe⟩ :=
        (rail layer cut v hthree hproperCut).2
      have hpNe : p ≠ u := by
        intro hequal
        have hpRow := hcrossing.2.1
        rw [hequal] at hpRow
        omega
      have htranslateNe := translateUpper_ne_of_ne cut q v
        ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩ hvUpper hqNe
      have hupperBad :=
        (rejectionUpper layer cut v q hthree hproperCut hvUpper
          hcrossing.1.2.1 hcrossing.2.2).1 (by omega) hqNe
      have hlowerBad : ¬ cut.lowerLayer.BadStar u p := by
        rcases (rejectionLower layer cut u p hthree hproperCut huLower
          hcrossing.1.1 hcrossing.2.1).2 (by omega) with hnot | hexc
        · exact hnot
        · omega
      exact ⟨hproperCut, ⟨huLower, hvUpper⟩, p, q,
        hcrossing, hpNe, hlowerBad, htranslateNe, hupperBad⟩
    · have hlowerBound : layer.t0 cut.coordinate < cut.cut := by omega
      have hupperBound : cut.cut + 1 < layer.t1 cut.coordinate := by omega
      have hproperCut := properCut_of_bounds layer cut hthree hlowerBound hupperBound
      have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
      have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
      obtain ⟨p, q, hcrossing, hqNe⟩ :=
        (rail layer cut v hthree hproperCut).2
      have hpNe : p ≠ u := by
        intro hequal
        have hpRow := hcrossing.2.1
        rw [hequal] at hpRow
        omega
      have htranslateNe := translateUpper_ne_of_ne cut q v
        ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩ hvUpper hqNe
      have hupperBad :=
        (rejectionUpper layer cut v q hthree hproperCut hvUpper
          hcrossing.1.2.1 hcrossing.2.2).1 (by omega) hqNe
      have hlowerBad : ¬ cut.lowerLayer.BadStar u p := by
        rcases (rejectionLower layer cut u p hthree hproperCut huLower
          hcrossing.1.1 hcrossing.2.1).2 (by omega) with hnot | hexc
        · exact hnot
        · exact False.elim (hnotExceptional hexc.2)
      exact ⟨hproperCut, ⟨huLower, hvUpper⟩, p, q,
        hcrossing, hpNe, hlowerBad, htranslateNe, hupperBad⟩

end PeelRoute

end BrualdiInterchange.TraversalT2
