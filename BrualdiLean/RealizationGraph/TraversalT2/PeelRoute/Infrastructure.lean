/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly
import BrualdiLean.RealizationGraph.TraversalT2.LayerMoves

/-!
# Infrastructure for the cut-and-peel route

This module proves the active-extrema, peel-setup, and normalization facts used by the
strong-induction assembly of Section 6.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def graphIsoTrans
    {source middle target : BoundedCompositionLayer}
    (first : LayerGraphIso source middle)
    (second : LayerGraphIso middle target) :
    LayerGraphIso source target where
  map := fun word => second.map (first.map word)
  inv := fun word => first.inv (second.inv word)
  map_vertex := by
    intro word hword
    exact second.map_vertex (first.map word) (first.map_vertex word hword)
  inv_vertex := by
    intro word hword
    exact first.inv_vertex (second.inv word) (second.inv_vertex word hword)
  left_inv := by
    intro word hword
    rw [second.left_inv (first.map word) (first.map_vertex word hword)]
    exact first.left_inv word hword
  right_inv := by
    intro word hword
    rw [first.right_inv (second.inv word) (second.inv_vertex word hword)]
    exact second.right_inv word hword
  adjacent_iff := by
    intro left right hleft hright
    exact (second.adjacent_iff (first.map left) (first.map right)
      (first.map_vertex left hleft) (first.map_vertex right hright)).trans
      (first.adjacent_iff left right hleft hright)

private def clipCoordinateGraphIso
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    LayerGraphIso layer (layer.clipCoordinate coordinate) := by
  have hcomplementPositive := globalComplement_positiveCapacities layer hpositive
  have hcomplementProper := globalComplement_properRank layer hproper
  have hcomplementDimension : layer.globalComplement.dimension = 3 := by
    simpa using hdimension
  have htrimmedProper := trimCoordinate_properRank layer.globalComplement coordinate
    hcomplementPositive hcomplementProper hcomplementDimension hcoordinate
  unfold clipCoordinate
  exact graphIsoTrans
    (graphIsoTrans (complementGraphIso layer hproper.2.le)
      (trimCoordinateGraphIso layer.globalComplement coordinate hcomplementPositive
        hcomplementProper hcomplementDimension hcoordinate))
    (complementGraphIso (layer.globalComplement.trimCoordinate coordinate)
      htrimmedProper.2.le)

private def trimPlanarGraphIso
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    LayerGraphIso layer layer.trimPlanar := by
  let layer0 := layer.trimCoordinate 0
  let layer1 := layer0.trimCoordinate 1
  have hpositive0 := trimCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hproper0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hdimension0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hpositive1 := trimCoordinate_positiveCapacities layer0 1 hpositive0 hproper0
    hdimension0 (by omega)
  have hproper1 := trimCoordinate_properRank layer0 1 hpositive0 hproper0
    hdimension0 (by omega)
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hdimension0
  exact graphIsoTrans
    (graphIsoTrans
      (trimCoordinateGraphIso layer 0 hpositive hproper hdimension (by omega))
      (trimCoordinateGraphIso layer0 1 hpositive0 hproper0 hdimension0 (by omega)))
    (trimCoordinateGraphIso layer1 2 hpositive1 hproper1 hdimension1 (by omega))

private def clipPlanarGraphIso
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    LayerGraphIso layer layer.clipPlanar := by
  let layer0 := layer.clipCoordinate 0
  let layer1 := layer0.clipCoordinate 1
  have hpositive0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hproper0 := clipCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hdimension0 : layer0.dimension = 3 := by
    simpa [layer0] using hdimension
  have hpositive1 := clipCoordinate_positiveCapacities layer0 1 hpositive0 hproper0
    hdimension0 (by omega)
  have hproper1 := clipCoordinate_properRank layer0 1 hpositive0 hproper0
    hdimension0 (by omega)
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1] using hdimension0
  unfold clipPlanar
  exact graphIsoTrans
    (graphIsoTrans
      (clipCoordinateGraphIso layer 0 hpositive hproper hdimension (by omega))
      (clipCoordinateGraphIso layer0 1 hpositive0 hproper0 hdimension0 (by omega)))
    (clipCoordinateGraphIso layer1 2 hpositive1 hproper1 hdimension1 (by omega))

private def normalizationGraphIso
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    LayerGraphIso layer layer.normalizePlanar := by
  have htrimmedPositive := trimPlanar_positiveCapacities layer hpositive hproper hdimension
  have htrimmedProper := trimPlanar_properRank layer hpositive hproper hdimension
  have htrimmedDimension : layer.trimPlanar.dimension = 3 := by
    simpa [trimPlanar, trimCoordinate_dimension] using hdimension
  unfold normalizePlanar
  exact graphIsoTrans (trimPlanarGraphIso layer hpositive hproper hdimension)
    (clipPlanarGraphIso layer.trimPlanar htrimmedPositive htrimmedProper
      htrimmedDimension)

/-- In an actively trimmed graph, all three attainable coordinate intervals are full. -/
theorem trimmedExtrema : TrimmedExtremaStatement := by
  intro layer htrimmed hthree i hi
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hthree.2.2 with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  simp only [IsActivelyTrimmed, dimension, rowLower, rowUpper, capacity,
    OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_zero,
    List.getD_cons_succ] at htrimmed
  interval_cases i <;>
    simp [BoundedCompositionLayer.t0, BoundedCompositionLayer.t1, totalCapacity,
      capacity] at htrimmed ⊢ <;>
    omega

/-- Peeling two extreme rows leaves a smaller proper three-bin graph containing the terminals. -/
theorem peelSetup : PeelSetupStatement := by
  intro layer cut u v hthree hu hv hne
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have huMinimum : layer.t0 cut.coordinate ≤ layer.coordinate u cut.coordinate := by
    exact coordinateMinimum_le_coordinate_of_isVertex layer cut.coordinate u
      hdimension hcoordinate hu
  have huMaximum : layer.coordinate u cut.coordinate ≤ layer.t1 cut.coordinate := by
    exact coordinate_le_coordinateMaximum_of_isVertex layer cut.coordinate u
      hdimension hcoordinate hu
  have hvMinimum : layer.t0 cut.coordinate ≤ layer.coordinate v cut.coordinate := by
    exact coordinateMinimum_le_coordinate_of_isVertex layer cut.coordinate v
      hdimension hcoordinate hv
  have hvMaximum : layer.coordinate v cut.coordinate ≤ layer.t1 cut.coordinate := by
    exact coordinate_le_coordinateMaximum_of_isVertex layer cut.coordinate v
      hdimension hcoordinate hv
  constructor
  · rintro ⟨hcut, huTop, hvTop⟩
    have hproperCut : ProperCut cut := by
      constructor <;> omega
    have hhalves :=
      (halfStructure layer cut hpositive hproper (le_of_lt hproperCut.1)
        (le_of_lt hproperCut.2)).2.2.2.2.mpr hproperCut
    have huLower : cut.OnLowerSide u := ⟨hu, by omega⟩
    have hvLower : cut.OnLowerSide v := ⟨hv, by omega⟩
    have huPeeled := cut.lowerLayer_isVertex_of_onLowerSide u huLower
    have hvPeeled := cut.lowerLayer_isVertex_of_onLowerSide v hvLower
    obtain ⟨upperWord, hupperWord⟩ :=
      exists_isVertex_of_rank_le_totalCapacity cut.upperLayer
        (Nat.le_of_lt hhalves.2.2.2)
    have ht1Rank : layer.t1 cut.coordinate ≤ layer.rank := by
      exact min_le_right _ _
    have hcutRank : cut.cut < layer.rank := by omega
    have hupperSide := cut.onUpperSide_liftUpper upperWord hcutRank hupperWord
    exact ⟨⟨hhalves.1.1, hhalves.1.2,
        cut.lowerLayer_dimension.trans hdimension⟩,
      cut.lowerLayer_vertices_length_lt_of_onUpperSide _ hupperSide,
      huPeeled, hvPeeled⟩
  · rintro ⟨hcut, huBottom, hvBottom⟩
    have hproperCut : ProperCut cut := by
      constructor <;> omega
    have hhalves :=
      (halfStructure layer cut hpositive hproper (le_of_lt hproperCut.1)
        (le_of_lt hproperCut.2)).2.2.2.2.mpr hproperCut
    have huUpper : cut.OnUpperSide u := ⟨hu, by omega⟩
    have hvUpper : cut.OnUpperSide v := ⟨hv, by omega⟩
    have huPeeled := cut.upperLayer_isVertex_translateUpper u huUpper
    have hvPeeled := cut.upperLayer_isVertex_translateUpper v hvUpper
    have hcutRank : cut.cut < layer.rank := by
      have huRank := layer.coordinate_le_rank_of_isVertex u cut.coordinate
        cut.coordinate_lt_dimension hu
      omega
    obtain ⟨lowerWord, hlowerWord⟩ :=
      exists_isVertex_of_rank_le_totalCapacity cut.lowerLayer
        (Nat.le_of_lt hhalves.1.2.2)
    have hlowerSide := (cut.lowerLayer_isVertex_iff lowerWord).mp hlowerWord
    have hnePeeled : cut.translateUpper u ≠ cut.translateUpper v := by
      intro hequal
      have hlifted := congrArg cut.liftUpper hequal
      rw [cut.liftUpper_translateUpper u (layer.isVertex_length u hu) (by omega),
        cut.liftUpper_translateUpper v (layer.isVertex_length v hv) (by omega)] at hlifted
      exact hne hlifted
    exact ⟨⟨hhalves.2.1, hhalves.2.2,
        cut.upperLayer_dimension.trans hdimension⟩,
      cut.upperLayer_vertices_length_lt_of_onLowerSide hcutRank lowerWord hlowerSide,
      huPeeled, hvPeeled, hnePeeled⟩

/-- Active normalization is a graph isomorphism preserving the induction data. -/
theorem normalization : NormalizationStatement := by
  intro layer hthree
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  let iso := normalizationGraphIso layer hpositive hproper hdimension
  have hmap (word : Vertex) : iso.map word = layer.normalizePlanarWord word := by
    simp only [iso, normalizationGraphIso, graphIsoTrans, trimPlanarGraphIso,
      clipPlanarGraphIso, clipCoordinateGraphIso, normalizePlanarWord,
      trimPlanarWord, clipPlanarWord, clipCoordinateWord, complementGraphIso,
      trimCoordinateGraphIso]
    rfl
  refine ⟨normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension,
    ⟨normalizePlanar_positiveCapacities layer hpositive hproper hdimension,
      normalizePlanar_properRank layer hpositive hproper hdimension, ?_⟩,
    iso.vertices_length.symm, ?_⟩
  · simpa [normalizePlanar, clipPlanar, clipCoordinate_dimension,
      trimPlanar, trimCoordinate_dimension] using hdimension
  · intro u v hu hv hne
    have huNormal : layer.normalizePlanar.IsVertex (layer.normalizePlanarWord u) := by
      simpa only [← hmap] using iso.map_vertex u hu
    have hvNormal : layer.normalizePlanar.IsVertex (layer.normalizePlanarWord v) := by
      simpa only [← hmap] using iso.map_vertex v hv
    have hneNormal : layer.normalizePlanarWord u ≠ layer.normalizePlanarWord v := by
      intro hequal
      have hequalMap : iso.map u = iso.map v := by
        simpa only [hmap] using hequal
      have hequalInv := congrArg iso.inv hequalMap
      rw [iso.left_inv u hu, iso.left_inv v hv] at hequalInv
      exact hne hequalInv
    refine ⟨huNormal, hvNormal, hneNormal,
      badStar_normalizePlanarWord_iff layer u v hpositive hproper hdimension hu hv, ?_⟩
    intro hpath
    have hpathMap : layer.normalizePlanar.HasSpanningPath (iso.map u) (iso.map v) := by
      simpa only [hmap] using hpath
    have hpulled := iso.symm.hasSpanningPath (iso.map u) (iso.map v) hpathMap
    simpa only [LayerGraphIso.symm, iso.left_inv u hu, iso.left_inv v hv] using hpulled

end PeelRoute

end BrualdiInterchange.TraversalT2
