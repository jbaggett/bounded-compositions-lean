/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelectionCuts
import BrualdiLean.RealizationGraph.TraversalT2.BadStarNecessity
import Mathlib.Tactic

/-! # Traversal T2: planar sufficiency skeleton

This module proves the list surgery, the degenerate-aware strong-induction
step, and the final strong-induction assembly.  It deliberately does not
prove `PlanarSelectionStatement`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

theorem listConsecutive_iff_isChain_t2 {α : Type}
    (relation : α → α → Prop) (items : List α) :
    ListConsecutive relation items ↔ items.IsChain relation := by
  induction items with
  | nil => simp [ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [ListConsecutive]
      | cons second rest =>
          simp only [ListConsecutive, List.isChain_cons_cons, ih]

theorem listConsecutive_map_t2 {α β : Type}
    {relation : α → α → Prop} {targetRelation : β → β → Prop}
    (map : α → β)
    (hmap : ∀ {first second}, relation first second →
      targetRelation (map first) (map second))
    {items : List α} (hitems : ListConsecutive relation items) :
    ListConsecutive targetRelation (items.map map) := by
  rw [listConsecutive_iff_isChain_t2] at hitems ⊢
  exact List.isChain_map_of_isChain map (fun _ _ => hmap) hitems

theorem listConsecutive_reverse_t2 {α : Type}
    {relation : α → α → Prop}
    (hsymmetric : ∀ {first second}, relation first second →
      relation second first)
    {items : List α} (hitems : ListConsecutive relation items) :
    ListConsecutive relation items.reverse := by
  apply (listConsecutive_iff_isChain_t2 relation items.reverse).2
  rw [List.isChain_reverse]
  exact List.IsChain.imp (R := relation)
    (S := fun first second => relation second first)
    (fun {_first _second} h => hsymmetric h)
    ((listConsecutive_iff_isChain_t2 relation items).1 hitems)

theorem listConsecutive_imp_t2 {α : Type}
    {relation targetRelation : α → α → Prop}
    (himp : ∀ {first second}, relation first second →
      targetRelation first second)
    {items : List α} (hitems : ListConsecutive relation items) :
    ListConsecutive targetRelation items := by
  apply (listConsecutive_iff_isChain_t2 targetRelation items).2
  exact List.IsChain.imp (R := relation) (S := targetRelation)
    (fun {_first _second} h => himp h)
    ((listConsecutive_iff_isChain_t2 relation items).1 hitems)

theorem listConsecutive_append_t2 {α : Type}
    {relation : α → α → Prop} {left right : List α}
    {leftLast rightFirst : α}
    (hleft : ListConsecutive relation left)
    (hright : ListConsecutive relation right)
    (hlast : left.getLast? = some leftLast)
    (hhead : right.head? = some rightFirst)
    (hseam : relation leftLast rightFirst) :
    ListConsecutive relation (left ++ right) := by
  rw [listConsecutive_iff_isChain_t2] at hleft hright ⊢
  apply hleft.append hright
  intro last hlastMem first hfirstMem
  have hlastEq : last = leftLast := by
    have heq : leftLast = last := by simpa [hlast] using hlastMem
    exact heq.symm
  have hfirstEq : first = rightFirst := by
    have heq : rightFirst = first := by simpa [hhead] using hfirstMem
    exact heq.symm
  simpa [hlastEq, hfirstEq] using hseam

namespace BoundedCompositionLayer

theorem adjacent_symm_t2 {layer : BoundedCompositionLayer}
    {first second : Vertex} (hadjacent : layer.Adjacent first second) :
    layer.Adjacent second first := by
  exact ⟨hadjacent.2.1, hadjacent.1, hadjacent.2.2.symm⟩

theorem parent_adjacent_of_lowerLayer_adjacent
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    {first second : Vertex}
    (hadjacent : cut.lowerLayer.Adjacent first second) :
    layer.Adjacent first second := by
  refine ⟨cut.parent_isVertex_of_lowerLayer_isVertex first hadjacent.1,
    cut.parent_isVertex_of_lowerLayer_isVertex second hadjacent.2.1, ?_⟩
  rcases hadjacent.2.2 with hforward | hbackward
  · left
    have hunitTransferB :
        cut.lowerLayer.unitTransferB first second =
          layer.unitTransferB first second := by
      unfold unitTransferB
      rw [cut.lowerLayer_dimension]
      rfl
    change cut.lowerLayer.unitTransferB first second = true at hforward
    change layer.unitTransferB first second = true
    rw [← hunitTransferB]
    exact hforward
  · right
    have hunitTransferB :
        cut.lowerLayer.unitTransferB second first =
          layer.unitTransferB second first := by
      unfold unitTransferB
      rw [cut.lowerLayer_dimension]
      rfl
    change cut.lowerLayer.unitTransferB second first = true at hbackward
    change layer.unitTransferB second first = true
    rw [← hunitTransferB]
    exact hbackward

theorem unitTransfer_liftUpper {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (source target : Vertex)
    (hsource : cut.upperLayer.IsVertex source)
    (htarget : cut.upperLayer.IsVertex target)
    (htransfer : cut.upperLayer.UnitTransfer source target) :
    layer.UnitTransfer (cut.liftUpper source) (cut.liftUpper target) := by
  have hsourceLength : source.length = layer.dimension := by
    rw [cut.upperLayer.isVertex_length source hsource,
      cut.upperLayer_dimension]
  have htargetLength : target.length = layer.dimension := by
    rw [cut.upperLayer.isVertex_length target htarget,
      cut.upperLayer_dimension]
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer ⊢
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  refine ⟨gain, by simpa [cut.upperLayer_dimension] using hgain,
    loss, by simpa [cut.upperLayer_dimension] using hloss,
    ⟨⟨hne, ?_⟩, ?_⟩, ?_⟩
  · by_cases hgainCut : gain = cut.coordinate
    · subst gain
      rw [cut.liftUpper_coordinate_self target htargetLength,
        cut.liftUpper_coordinate_self source hsourceLength]
      change layer.coordinate target cut.coordinate =
        layer.coordinate source cut.coordinate + 1 at hgainEq
      omega
    · rw [cut.liftUpper_coordinate_of_ne target gain hgainCut,
        cut.liftUpper_coordinate_of_ne source gain hgainCut]
      exact hgainEq
  · by_cases hlossCut : loss = cut.coordinate
    · subst loss
      rw [cut.liftUpper_coordinate_self source hsourceLength,
        cut.liftUpper_coordinate_self target htargetLength]
      change layer.coordinate source cut.coordinate =
        layer.coordinate target cut.coordinate + 1 at hlossEq
      omega
    · rw [cut.liftUpper_coordinate_of_ne source loss hlossCut,
        cut.liftUpper_coordinate_of_ne target loss hlossCut]
      exact hlossEq
  · intro current hcurrent
    have hold := hother current (by
      simpa [cut.upperLayer_dimension] using hcurrent)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hold ⊢
    rcases hold with hspecial | hequal
    · exact Or.inl hspecial
    · right
      by_cases hcurrentCut : current = cut.coordinate
      · subst current
        rw [cut.liftUpper_coordinate_self source hsourceLength,
          cut.liftUpper_coordinate_self target htargetLength]
        change layer.coordinate source cut.coordinate =
          layer.coordinate target cut.coordinate at hequal
        omega
      · rw [cut.liftUpper_coordinate_of_ne source current hcurrentCut,
          cut.liftUpper_coordinate_of_ne target current hcurrentCut]
        exact hequal

theorem adjacent_liftUpper {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) (source target : Vertex)
    (hcutRank : cut.cut < layer.rank)
    (hadjacent : cut.upperLayer.Adjacent source target) :
    layer.Adjacent (cut.liftUpper source) (cut.liftUpper target) := by
  refine ⟨(cut.onUpperSide_liftUpper source hcutRank hadjacent.1).1,
    (cut.onUpperSide_liftUpper target hcutRank hadjacent.2.1).1, ?_⟩
  rcases hadjacent.2.2 with hforward | hbackward
  · exact Or.inl (unitTransfer_liftUpper cut source target
      hadjacent.1 hadjacent.2.1 hforward)
  · exact Or.inr (unitTransfer_liftUpper cut target source
      hadjacent.2.1 hadjacent.1 hbackward)

theorem spanningPathOrder_reverse {layer : BoundedCompositionLayer}
    {start finish : Vertex} {order : List Vertex}
    (horder : layer.SpanningPathOrder start finish order) :
    layer.SpanningPathOrder finish start order.reverse := by
  rcases horder with
    ⟨hstart, hfinish, hhead, hlast, hnodup, hconsecutive, hspans⟩
  refine ⟨hfinish, hstart, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.head?_reverse] using hlast
  · simpa only [List.getLast?_reverse] using hhead
  · exact List.nodup_reverse.mpr hnodup
  · exact listConsecutive_reverse_t2 adjacent_symm_t2 hconsecutive
  · intro vertex
    rw [List.mem_reverse, hspans]

theorem planarHalfPathGlue : PlanarHalfPathGlueStatement := by
  intro layer cut lowerTerminal upperTerminal lowerInterface upperInterface
    lowerOrder upperOrder hseparates hcrossing hlower hupper
  rcases hlower with
    ⟨hlowerTerminal, hlowerInterface, hlowerHead, hlowerLast,
      hlowerNodup, hlowerConsecutive, hlowerSpans⟩
  rcases hupper with
    ⟨hupperInterface, hupperTerminal, hupperHead, hupperLast,
      hupperNodup, hupperConsecutive, hupperSpans⟩
  have hcutRank := cut.cut_lt_rank_of_separates
    lowerTerminal upperTerminal hseparates
  have hlowerNe : lowerOrder ≠ [] := by
    intro hequal
    simp [hequal] at hlowerHead
  have hupperNe : upperOrder ≠ [] := by
    intro hequal
    simp [hequal] at hupperHead
  have hupperMapNe : upperOrder.map cut.liftUpper ≠ [] := by
    simpa using hupperNe
  have hupperMapNodup : (upperOrder.map cut.liftUpper).Nodup := by
    apply hupperNodup.map_on
    intro first hfirst second hsecond hequal
    have hfirstVertex : cut.upperLayer.IsVertex first :=
      (hupperSpans first).1 hfirst
    have hsecondVertex : cut.upperLayer.IsVertex second :=
      (hupperSpans second).1 hsecond
    have hfirstLength : first.length = layer.dimension := by
      rw [cut.upperLayer.isVertex_length first hfirstVertex,
        cut.upperLayer_dimension]
    have hsecondLength : second.length = layer.dimension := by
      rw [cut.upperLayer.isVertex_length second hsecondVertex,
        cut.upperLayer_dimension]
    calc
      first = cut.translateUpper (cut.liftUpper first) :=
        (cut.translateUpper_liftUpper first hfirstLength).symm
      _ = cut.translateUpper (cut.liftUpper second) := by rw [hequal]
      _ = second := cut.translateUpper_liftUpper second hsecondLength
  have hdisjoint : lowerOrder.Disjoint (upperOrder.map cut.liftUpper) := by
    rw [List.disjoint_left]
    intro word hlowerMem hupperMem
    rcases List.mem_map.mp hupperMem with ⟨upperWord, hupperWord, rfl⟩
    have hlowerSide :=
      (cut.lowerLayer_isVertex_iff (cut.liftUpper upperWord)).mp
        ((hlowerSpans (cut.liftUpper upperWord)).1 hlowerMem)
    have hupperSide := cut.onUpperSide_liftUpper upperWord hcutRank
      ((hupperSpans upperWord).1 hupperWord)
    exact (Nat.not_lt_of_ge hlowerSide.2) hupperSide.2
  refine ⟨hseparates.1.1, hseparates.2.1, ?_, ?_,
    hlowerNodup.append hupperMapNodup hdisjoint, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil lowerOrder hlowerNe, hlowerHead]
  · rw [List.getLast?_append_of_ne_nil lowerOrder hupperMapNe,
      List.getLast?_map, hupperLast]
    simp only [Option.map_some]
    have hupperLength := layer.isVertex_length upperTerminal hseparates.2.1
    rw [cut.liftUpper_translateUpper upperTerminal hupperLength
      hseparates.2.2]
  · apply listConsecutive_append_t2
    · exact listConsecutive_imp_t2 (fun hadjacent =>
        parent_adjacent_of_lowerLayer_adjacent cut hadjacent
        ) hlowerConsecutive
    · exact listConsecutive_map_t2 cut.liftUpper
        (fun hadjacent => adjacent_liftUpper cut _ _ hcutRank hadjacent)
        hupperConsecutive
    · exact hlowerLast
    · simpa using congrArg (Option.map cut.liftUpper) hupperHead
    · have hinterfaceLength := layer.isVertex_length upperInterface
        hcrossing.1.2.1
      have hupperInterface :
          cut.cut < layer.coordinate upperInterface cut.coordinate := by
        rw [hcrossing.2.2]
        omega
      rw [cut.liftUpper_translateUpper upperInterface hinterfaceLength
        hupperInterface]
      exact hcrossing.1
  · intro vertex
    constructor
    · intro hvertex
      rcases List.mem_append.mp hvertex with hlowerMem | hupperMem
      · exact cut.parent_isVertex_of_lowerLayer_isVertex vertex
          ((hlowerSpans vertex).1 hlowerMem)
      · rcases List.mem_map.mp hupperMem with ⟨upperWord, hupperWord, rfl⟩
        exact (cut.onUpperSide_liftUpper upperWord hcutRank
          ((hupperSpans upperWord).1 hupperWord)).1
    · intro hvertex
      by_cases hlowerSide : layer.coordinate vertex cut.coordinate ≤ cut.cut
      · apply List.mem_append_left
        exact (hlowerSpans vertex).2
          (cut.lowerLayer_isVertex_of_onLowerSide vertex ⟨hvertex, hlowerSide⟩)
      · apply List.mem_append_right
        have hupperSide : cut.cut < layer.coordinate vertex cut.coordinate := by
          omega
        have htranslated := cut.upperLayer_isVertex_translateUpper vertex
          ⟨hvertex, hupperSide⟩
        have htranslatedMem := (hupperSpans (cut.translateUpper vertex)).2
          htranslated
        apply List.mem_map.mpr
        refine ⟨cut.translateUpper vertex, htranslatedMem, ?_⟩
        exact cut.liftUpper_translateUpper vertex
          (layer.isVertex_length vertex hvertex) hupperSide

theorem effectiveDimension_le_dimension (layer : BoundedCompositionLayer) :
    layer.effectiveDimension ≤ layer.dimension := by
  exact List.length_filter_le _ _

theorem effectiveLayer_eq_self_of_dimensions_eq
    (layer : BoundedCompositionLayer)
    (hdimensions : layer.effectiveDimension = layer.dimension) :
    layer.effectiveLayer = layer := by
  cases layer with
  | mk capacities rank =>
      simp only [effectiveDimension, effectiveLayer, dimension] at hdimensions ⊢
      have hall := (List.length_filter_eq_length_iff.mp hdimensions)
      rw [List.filter_eq_self.mpr hall]

theorem eraseZeroCoordinates_eq_self_of_forall₂_of_filter_eq
    {capacities word : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) word capacities)
    (hfilter : capacities.filter (fun capacity => decide (0 < capacity)) =
      capacities) :
    eraseZeroCoordinates capacities word = word := by
  have hall := List.filter_eq_self.mp hfilter
  induction hbounded with
  | nil => rfl
  | @cons entry capacity word capacities hentry htail ih =>
      have hcapacity : 0 < capacity := by
        simpa only [decide_eq_true_eq] using hall capacity (by simp)
      have htailFilter :
          capacities.filter (fun current => decide (0 < current)) =
            capacities := by
        apply List.filter_eq_self.mpr
        intro current hcurrent
        exact hall current (by simp [hcurrent])
      have htailAll := List.filter_eq_self.mp htailFilter
      rw [eraseZeroCoordinates, if_neg (Nat.ne_of_gt hcapacity),
        ih htailFilter htailAll]

theorem effectiveWord_eq_self_of_dimensions_eq
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimensions : layer.effectiveDimension = layer.dimension)
    (hword : layer.IsVertex word) :
    layer.effectiveWord word = word := by
  rw [isVertex_iff_forall₂] at hword
  apply eraseZeroCoordinates_eq_self_of_forall₂_of_filter_eq hword.1
  have hlength :
      (layer.capacities.filter fun capacity => decide (0 < capacity)).length =
        layer.capacities.length := by
    simpa [effectiveDimension, effectiveLayer, dimension] using hdimensions
  exact List.filter_eq_self.mpr
    (List.length_filter_eq_length_iff.mp hlength)

theorem spanningPathOrder_of_singleton
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsingleton : layer.IsSingleton) (hequal : left = right) :
    layer.SpanningPathOrder left right [left] := by
  subst right
  rcases hsingleton with ⟨unique, hunique⟩
  have huniqueLeft : unique = left := by
    change left ∈ layer.vertices at hleft
    rw [hunique] at hleft
    have hleftEq : left = unique := by
      simpa only [List.mem_singleton] using hleft
    exact hleftEq.symm
  subst unique
  refine ⟨hleft, hleft, by simp, by simp, by simp,
    by simp [ListConsecutive], ?_⟩
  intro vertex
  simp [hunique]

theorem eq_of_two_members_of_length_eq_one {α : Type}
    {items : List α} {first second : α}
    (hlength : items.length = 1)
    (hfirst : first ∈ items) (hsecond : second ∈ items) :
    first = second := by
  cases items with
  | nil => simp at hlength
  | cons head tail =>
      cases tail with
      | nil =>
          have hfirstEq : first = head := by simpa using hfirst
          have hsecondEq : second = head := by simpa using hsecond
          exact hfirstEq.trans hsecondEq.symm
      | cons next rest => simp at hlength

theorem path_degree_one_at_end
    (layer : BoundedCompositionLayer) (order : List Vertex)
    (hlength : 2 ≤ order.length) (hnodup : order.Nodup)
    (hconsecutive : ListConsecutive layer.Adjacent order)
    (vertex : Vertex) (hmem : vertex ∈ order)
    (hdegree : (layer.neighbors vertex).length = 1) :
    order.head? = some vertex ∨ order.getLast? = some vertex := by
  rcases List.mem_iff_getElem.mp hmem with ⟨index, hindex, hget⟩
  have hchain := (listConsecutive_iff_isChain_t2 _ _).mp hconsecutive
  have hatEnd : index = 0 ∨ index = order.length - 1 := by
    by_contra hnot
    push Not at hnot
    have hindexPositive : 0 < index := Nat.pos_of_ne_zero hnot.1
    have hindexNotLast : index + 1 < order.length := by omega
    have hpreviousIndex : index - 1 + 1 < order.length := by omega
    have hpreviousAdjacent := (List.isChain_iff_getElem.mp hchain)
      (index - 1) hpreviousIndex
    have hnextAdjacent := (List.isChain_iff_getElem.mp hchain)
      index hindexNotLast
    have hpreviousValue : order[index - 1 + 1] = vertex := by
      have hindexEq : index - 1 + 1 = index := by omega
      simpa only [hindexEq] using hget
    have hpreviousNeighbor : order[index - 1] ∈ layer.neighbors vertex := by
      rw [mem_neighbors_iff]
      rw [hpreviousValue] at hpreviousAdjacent
      exact adjacent_symm_t2 hpreviousAdjacent
    have hnextNeighbor : order[index + 1] ∈ layer.neighbors vertex := by
      rw [mem_neighbors_iff]
      exact hget ▸ hnextAdjacent
    have hequal := eq_of_two_members_of_length_eq_one hdegree
      hpreviousNeighbor hnextNeighbor
    have hindices := hnodup.getElem_inj_iff.mp hequal
    omega
  rcases hatEnd with hzero | hlast
  · left
    subst index
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hindex]
    simpa using congrArg some hget
  · right
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have : order[order.length - 1] = vertex := by
      simpa [hlast] using hget
    simpa using congrArg some this

theorem spanningPathOrder_of_nontrivialPathLayer_extremes
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpath : layer.IsNontrivialPathLayer)
    (hextremes : layer.ArePathExtremes left right) :
    layer.HasSpanningPath left right := by
  rcases hpath with
    ⟨order, hlength, hnodup, hspans, hconsecutive, hedges⟩
  have hleftMem := (hspans left).2 hextremes.1
  have hrightMem := (hspans right).2 hextremes.2.1
  have hleftEnd := path_degree_one_at_end layer order hlength hnodup
    hconsecutive left hleftMem hextremes.2.2.2.1
  have hrightEnd := path_degree_one_at_end layer order hlength hnodup
    hconsecutive right hrightMem hextremes.2.2.2.2
  rcases hleftEnd with hleftHead | hleftLast <;>
    rcases hrightEnd with hrightHead | hrightLast
  · exact (hextremes.2.2.1 (Option.some.inj
      (hleftHead.symm.trans hrightHead))).elim
  · exact ⟨order, hextremes.1, hextremes.2.1, hleftHead, hrightLast,
      hnodup, hconsecutive, hspans⟩
  · refine ⟨order.reverse, hextremes.1, hextremes.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.head?_reverse] using hleftLast
    · simpa only [List.getLast?_reverse] using hrightHead
    · exact List.nodup_reverse.mpr hnodup
    · exact listConsecutive_reverse_t2 adjacent_symm_t2 hconsecutive
    · intro vertex
      rw [List.mem_reverse, hspans]
  · exact (hextremes.2.2.1 (Option.some.inj
      (hleftLast.symm.trans hrightLast))).elim

theorem hasSpanningPath_of_degenerateAwarePair
    (parent : BoundedCompositionLayer) (layer : BoundedCompositionLayer)
    (left right : Vertex)
    (_hparentDimension : parent.dimension = 3)
    (hlayerDimension : layer.dimension = 3)
    (hsmaller : layer.vertices.length < parent.vertices.length)
    (hpair : layer.DegenerateAwarePair left right)
    (ih : ∀ smaller : BoundedCompositionLayer,
      ∀ smallerLeft : Vertex,
        ∀ smallerRight : Vertex,
          smaller.PositiveCapacities →
          smaller.ProperRank →
          smaller.dimension = 3 →
          smaller.vertices.length < parent.vertices.length →
          smaller.IsVertex smallerLeft →
          smaller.IsVertex smallerRight →
          smallerLeft ≠ smallerRight →
          ¬ smaller.BadStar smallerLeft smallerRight →
          smaller.HasSpanningPath smallerLeft smallerRight) :
    layer.HasSpanningPath left right := by
  rcases hpair with ⟨hleft, hright,
    hsingleton | hpath | heffective | hhigher⟩
  · exact ⟨[left], spanningPathOrder_of_singleton layer left right
      hleft hright hsingleton.1 hsingleton.2⟩
  · exact spanningPathOrder_of_nontrivialPathLayer_extremes layer left right
      hpath.1 hpath.2
  · rcases heffective with
      ⟨hpositive, hproper, heffectiveDimension, hne, hbad⟩
    have hdimensions : layer.effectiveDimension = layer.dimension :=
      heffectiveDimension.trans hlayerDimension.symm
    have heffectiveLayer :=
      effectiveLayer_eq_self_of_dimensions_eq layer hdimensions
    have hleftWord := effectiveWord_eq_self_of_dimensions_eq layer left
      hdimensions hleft
    have hrightWord := effectiveWord_eq_self_of_dimensions_eq layer right
      hdimensions hright
    have hleftEffective := layer.isVertex_effectiveWord left hleft
    have hrightEffective := layer.isVertex_effectiveWord right hright
    have hneEffective : layer.effectiveWord left ≠ layer.effectiveWord right := by
      intro hequal
      exact hne (layer.effectiveWord_injective_on_vertices left right
        hleft hright hequal)
    have hsmallerEffective :
        layer.effectiveLayer.vertices.length < parent.vertices.length := by
      simpa [heffectiveLayer] using hsmaller
    have hdimensionEffective : layer.effectiveLayer.dimension = 3 := by
      simpa [effectiveDimension] using heffectiveDimension
    have hresult := ih layer.effectiveLayer
      (layer.effectiveWord left) (layer.effectiveWord right)
      hpositive hproper hdimensionEffective hsmallerEffective
      hleftEffective hrightEffective hneEffective hbad
    simpa [heffectiveLayer, hleftWord, hrightWord] using hresult
  · have := effectiveDimension_le_dimension layer
    omega

theorem planarStrongInductionStep
    (hsel : PlanarSelectionStatement) :
    PlanarStrongInductionStepStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad ih
  rcases hsel layer left right hpositive hproper hdimension hleft hright
    hne hbad with
    ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
      horientation, hseparates, hcrossing, hlowerPair, hupperPair⟩
  have hsmaller := cut.half_vertices_length_lt_of_separates
    lowerTerminal upperTerminal hseparates
  have hlowerPath := hasSpanningPath_of_degenerateAwarePair
    layer cut.lowerLayer lowerTerminal lowerInterface hdimension
    (cut.lowerLayer_dimension.trans hdimension) hsmaller.1 hlowerPair ih
  have hupperPath := hasSpanningPath_of_degenerateAwarePair
    layer cut.upperLayer (cut.translateUpper upperInterface)
    (cut.translateUpper upperTerminal) hdimension
    (cut.upperLayer_dimension.trans hdimension) hsmaller.2 hupperPair ih
  rcases hlowerPath with ⟨lowerOrder, hlowerOrder⟩
  rcases hupperPath with ⟨upperOrder, hupperOrder⟩
  have hglued := planarHalfPathGlue layer cut lowerTerminal upperTerminal lowerInterface
    upperInterface lowerOrder upperOrder hseparates hcrossing
    hlowerOrder hupperOrder
  rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hglued⟩
  · exact ⟨_, spanningPathOrder_reverse hglued⟩

theorem planarGlueInductionAssembly :
    PlanarGlueInductionAssemblyStatement := by
  intro _selection _glue step layer
  generalize hlength : layer.vertices.length = length
  induction length using Nat.strong_induction_on generalizing layer with
  | h length ih =>
      intro left right hpositive hproper hdimension hleft hright hne hbad
      apply step layer left right hpositive hproper hdimension hleft hright hne
        hbad
      intro smaller smallerLeft smallerRight hsmallerPositive hsmallerProper
        hsmallerDimension hsmallerLength hsmallerLeft hsmallerRight
        hsmallerNe hsmallerBad
      exact ih smaller.vertices.length (by omega) smaller rfl smallerLeft
        smallerRight hsmallerPositive hsmallerProper hsmallerDimension
        hsmallerLeft hsmallerRight hsmallerNe hsmallerBad

/-- Conditional planar sufficiency: the selector supplies the recursive cut,
and the concrete half-path glue plus strong induction discharge the rest. -/
theorem planarSufficiency
    (hsel : PlanarSelectionStatement) :
    PlanarSufficiencyStatement := by
  exact planarGlueInductionAssembly hsel planarHalfPathGlue
    (planarStrongInductionStep hsel)

/-- Conditional planar characterization.  Sufficiency gives the forward
contrapositive, while `badStarNecessity` gives the obstruction direction. -/
theorem planarCharacterization
    (hsel : PlanarSelectionStatement) :
    PlanarCharacterizationStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne
  constructor
  · intro hnoPath
    by_contra hnotBad
    exact hnoPath (planarSufficiency hsel layer left right hpositive hproper
      hdimension hleft hright hne hnotBad)
  · exact badStarNecessity layer left right hpositive hproper hdimension hne

/-- A concrete positive, proper, three-dimensional layer with two distinct
vertices, witnessing that the domain of the planar statements is inhabited. -/
theorem exists_planarPositiveProperPair_input :
    ∃ layer : BoundedCompositionLayer, ∃ left right : Vertex,
      layer.PositiveCapacities ∧
      layer.ProperRank ∧
      layer.dimension = 3 ∧
      layer.IsVertex left ∧
      layer.IsVertex right ∧
      left ≠ right := by
  refine ⟨{ capacities := [1, 1, 1], rank := 1 },
    [1, 0, 0], [0, 1, 0], ?_, ?_, rfl, ?_, ?_, by decide⟩
  · intro coordinate
    fin_cases coordinate <;> decide
  · norm_num [ProperRank, totalCapacity]
  · simp only [BoundedCompositionLayer.IsVertex]; decide
  · simp only [BoundedCompositionLayer.IsVertex]; decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
