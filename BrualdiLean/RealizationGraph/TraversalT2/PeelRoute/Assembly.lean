/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements

/-!
# Section 6.5 of the paper: the strong-induction assembly

Theorem 1.3 follows from the statements of `Statements.lean`, exactly as in the printed proof:

* if some coordinate satisfies the hypotheses of Lemma 6.3, cut there and join Hamilton paths of the
  two halves across the admissible crossing edge (Section 2.3);
* otherwise, if some peeling leaves the pair unblocked, find a Hamilton path of the peeled graph and
  extend it by Lemma 6.5 (i);
* otherwise every capacity is at most six (Proposition 6.6) and Lemma 6.7 applies.

The graph is first replaced by its actively normalized presentation. Only the statements named as
hypotheses below are used. Lemmas 6.2, 6.4 and 6.5 (ii), `RailStatement` and
`ExceptionalShapeStatement` do not appear: they are used inside the proofs of Lemma 6.3,
Lemma 6.5 (i) and Proposition 6.6.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer (Vertex)

/-- The induction hypothesis of the strong induction on the order of the graph. -/
def InductionHypothesis (order : Nat) : Prop :=
  ∀ (smaller : BoundedCompositionLayer) (smallerLeft smallerRight : Vertex),
    smaller.PositiveCapacities →
    smaller.ProperRank →
    smaller.dimension = 3 →
    smaller.vertices.length < order →
    smaller.IsVertex smallerLeft →
    smaller.IsVertex smallerRight →
    smallerLeft ≠ smallerRight →
    ¬ smaller.BadStar smallerLeft smallerRight →
    smaller.HasSpanningPath smallerLeft smallerRight

/-- Strong induction on the order of the graph. -/
theorem planarSufficiency_of_step (step : PlanarStrongInductionStepStatement) :
    PlanarSufficiencyStatement := by
  intro layer
  generalize hlength : layer.vertices.length = length
  induction length using Nat.strong_induction_on generalizing layer with
  | h length ih =>
      intro left right hpositive hproper hdimension hleft hright hne hbad
      apply step layer left right hpositive hproper hdimension hleft hright hne hbad
      intro smaller smallerLeft smallerRight hsmallerPositive hsmallerProper
        hsmallerDimension hsmallerLength hsmallerLeft hsmallerRight hsmallerNe hsmallerBad
      exact ih smaller.vertices.length (by omega) smaller rfl smallerLeft smallerRight
        hsmallerPositive hsmallerProper hsmallerDimension hsmallerLeft hsmallerRight
        hsmallerNe hsmallerBad

theorem hasSpanningPath_symm {layer : BoundedCompositionLayer} {u v : Vertex}
    (h : layer.HasSpanningPath u v) : layer.HasSpanningPath v u := by
  obtain ⟨order, horder⟩ := h
  exact ⟨order.reverse, BoundedCompositionLayer.spanningPathOrder_reverse horder⟩

/-- The cut step: Lemma 6.3 gives a proper cut and an admissible crossing edge `pq`; the induction
hypothesis gives Hamilton paths of the two halves, from `u` to `p` and from `q` to `v`; the edge
`pq` joins them (Section 2.3, `planarHalfPathGlue`). -/
theorem cutStep (hdistant : DistantTerminalsStatement)
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hcase : DistantCase cut u v)
    (ih : InductionHypothesis layer.vertices.length) :
    layer.HasSpanningPath u v := by
  obtain ⟨hproperCut, hseparates, p, q, hcrossing, hpu, hlowerBad, hqv, hupperBad⟩ :=
    hdistant layer cut u v hthree hu hv hcase
  obtain ⟨hpositive, hproper, hdimension⟩ := hthree
  have hhalves :=
    (BoundedCompositionLayer.halfStructure layer cut hpositive hproper
      (le_of_lt hproperCut.1) (le_of_lt hproperCut.2)).2.2.2.2.mpr hproperCut
  have hsmaller := cut.half_vertices_length_lt_of_separates u v hseparates
  have huLower : cut.lowerLayer.IsVertex u :=
    cut.lowerLayer_isVertex_of_onLowerSide u hseparates.1
  have hpLower : cut.lowerLayer.IsVertex p :=
    cut.lowerLayer_isVertex_of_onLowerSide p ⟨hcrossing.1.1, le_of_eq hcrossing.2.1⟩
  have hqUpper : cut.upperLayer.IsVertex (cut.translateUpper q) :=
    cut.upperLayer_isVertex_translateUpper q
      ⟨hcrossing.1.2.1, by have := hcrossing.2.2; omega⟩
  have hvUpper : cut.upperLayer.IsVertex (cut.translateUpper v) :=
    cut.upperLayer_isVertex_translateUpper v hseparates.2
  obtain ⟨lowerOrder, hlowerOrder⟩ :=
    ih cut.lowerLayer u p hhalves.1.1 hhalves.1.2
      (cut.lowerLayer_dimension.trans hdimension) hsmaller.1 huLower hpLower
      (Ne.symm hpu) hlowerBad
  obtain ⟨upperOrder, hupperOrder⟩ :=
    ih cut.upperLayer (cut.translateUpper q) (cut.translateUpper v) hhalves.2.1 hhalves.2.2
      (cut.upperLayer_dimension.trans hdimension) hsmaller.2 hqUpper hvUpper hqv hupperBad
  exact ⟨_, BoundedCompositionLayer.planarHalfPathGlue layer cut u v p q lowerOrder upperOrder
    hseparates hcrossing hlowerOrder hupperOrder⟩

/-- The peeling step: the peeled graph is a proper three-bin graph of smaller order in which the
pair is unblocked, so the induction hypothesis gives a Hamilton path of it, and Lemma 6.5 (i)
extends that path to the whole graph. -/
theorem peelStep (hsetup : PeelSetupStatement) (hlift : PeelLiftStatement)
    (layer : BoundedCompositionLayer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hne : u ≠ v) (hpeel : PeelStepAvailable layer u v)
    (ih : InductionHypothesis layer.vertices.length) :
    layer.HasSpanningPath u v := by
  obtain ⟨cut, ⟨htop, hunblocked⟩ | ⟨hbottom, hunblocked⟩⟩ := hpeel
  · obtain ⟨⟨hpositive, hproper, hdimension⟩, hsmaller, huPeeled, hvPeeled⟩ :=
      (hsetup layer cut u v hthree hu hv hne).1 htop
    exact (hlift layer cut u v hthree hu hv).1 htop
      (ih cut.lowerLayer u v hpositive hproper hdimension hsmaller huPeeled hvPeeled hne
        hunblocked)
  · obtain ⟨⟨hpositive, hproper, hdimension⟩, hsmaller, huPeeled, hvPeeled, hnePeeled⟩ :=
      (hsetup layer cut u v hthree hu hv hne).2 hbottom
    exact (hlift layer cut u v hthree hu hv).2 hbottom
      (ih cut.upperLayer (cut.translateUpper u) (cut.translateUpper v) hpositive hproper
        hdimension hsmaller huPeeled hvPeeled hnePeeled hunblocked)

/-- The induction step for an actively normalized graph: cut, else peel, else Proposition 6.6 and
Lemma 6.7. -/
theorem trimmedStep (hdistant : DistantTerminalsStatement) (hsetup : PeelSetupStatement)
    (hlift : PeelLiftStatement) (hneither : NeitherAppliesStatement)
    (hsmall : SmallGraphsReachedStatement) (hextrema : TrimmedExtremaStatement)
    (layer : BoundedCompositionLayer) (u v : Vertex)
    (htrimmed : layer.IsActivelyTrimmed) (hthree : ProperThreeBin layer)
    (hu : layer.IsVertex u) (hv : layer.IsVertex v) (hne : u ≠ v)
    (hbad : ¬ layer.BadStar u v)
    (ih : InductionHypothesis layer.vertices.length) :
    layer.HasSpanningPath u v := by
  by_cases hcut : CutStepAvailable layer u v
  · obtain ⟨cut, hcase | hcase⟩ := hcut
    · exact cutStep hdistant layer cut u v hthree hu hv hcase ih
    · exact hasSpanningPath_symm (cutStep hdistant layer cut v u hthree hv hu hcase ih)
  by_cases hpeel : PeelStepAvailable layer u v
  · exact peelStep hsetup hlift layer u v hthree hu hv hne hpeel ih
  have hrange := hneither layer u v hthree hu hv hne hbad hcut hpeel
  have hcapacity : ∀ i : Nat, i < 3 → layer.capacity i ≤ 6 := by
    intro i hi
    obtain ⟨h0, h1⟩ := hextrema layer htrimmed hthree i hi
    have := hrange i hi
    omega
  exact hsmall layer u v htrimmed hthree hcapacity hu hv hne hbad hcut hpeel

/-- The induction step for any proper three-bin graph: pass to the actively normalized
presentation, which has the same order. -/
theorem routeInductionStep (hdistant : DistantTerminalsStatement)
    (hsetup : PeelSetupStatement) (hlift : PeelLiftStatement)
    (hneither : NeitherAppliesStatement) (hsmall : SmallGraphsReachedStatement)
    (hnormalization : NormalizationStatement) (hextrema : TrimmedExtremaStatement) :
    PlanarStrongInductionStepStatement := by
  intro layer u v hpositive hproper hdimension hu hv hne hbad ih
  have hthree : ProperThreeBin layer := ⟨hpositive, hproper, hdimension⟩
  obtain ⟨htrimmed, hthreeNormal, hlength, hwords⟩ := hnormalization layer hthree
  obtain ⟨huNormal, hvNormal, hneNormal, hbadIff, hback⟩ := hwords u v hu hv hne
  apply hback
  refine trimmedStep hdistant hsetup hlift hneither hsmall hextrema layer.normalizePlanar
    (layer.normalizePlanarWord u) (layer.normalizePlanarWord v) htrimmed hthreeNormal
    huNormal hvNormal hneNormal (fun h => hbad (hbadIff.mp h)) ?_
  intro smaller smallerLeft smallerRight hsmallerPositive hsmallerProper hsmallerDimension
    hsmallerLength hsmallerLeft hsmallerRight hsmallerNe hsmallerBad
  exact ih smaller smallerLeft smallerRight hsmallerPositive hsmallerProper hsmallerDimension
    (hlength ▸ hsmallerLength) hsmallerLeft hsmallerRight hsmallerNe hsmallerBad

/-- **Theorem 1.3, sufficiency**, from the statements of Section 6. -/
theorem planarSufficiency_of_route (hdistant : DistantTerminalsStatement)
    (hsetup : PeelSetupStatement) (hlift : PeelLiftStatement)
    (hneither : NeitherAppliesStatement) (hsmall : SmallGraphsReachedStatement)
    (hnormalization : NormalizationStatement) (hextrema : TrimmedExtremaStatement) :
    PlanarSufficiencyStatement :=
  planarSufficiency_of_step
    (routeInductionStep hdistant hsetup hlift hneither hsmall hnormalization hextrema)

/-- **Theorem 1.3 (three bins)**, from the statements of Section 6 and the
necessity proof of Section 5 (`badStarNecessity`). -/
theorem planarCharacterization_of_route (hdistant : DistantTerminalsStatement)
    (hsetup : PeelSetupStatement) (hlift : PeelLiftStatement)
    (hneither : NeitherAppliesStatement) (hsmall : SmallGraphsReachedStatement)
    (hnormalization : NormalizationStatement) (hextrema : TrimmedExtremaStatement) :
    PlanarCharacterizationStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne
  constructor
  · intro hnoPath
    by_contra hnotBad
    exact hnoPath (planarSufficiency_of_route hdistant hsetup hlift hneither hsmall
      hnormalization hextrema layer left right hpositive hproper hdimension hleft hright hne
      hnotBad)
  · exact badStarNecessity layer left right hpositive hproper hdimension hne

end PeelRoute

end BrualdiInterchange.TraversalT2
