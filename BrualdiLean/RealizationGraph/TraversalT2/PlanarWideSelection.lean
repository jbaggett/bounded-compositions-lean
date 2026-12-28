/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCornerWitnesses
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorExclusion
import Mathlib.Tactic

/-! # Traversal T2: the proper/proper wide-cut branch

The actual coupled crossing edges are enumerated from the computed vertex
lists.  A wide cut has more than `8 + 2e` such edges, where `e` counts the
terminals which lie on their respective interface rows.  Four corridor
centres on each side and the active terminal equalities account for every
rejected edge; a frozen-table argument shows that an active SmallFactor*
half would force at most eight crossing edges.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The base deletion allowance in the proper/proper rail count. -/
def wideCutBase : Nat := 8

/-- Actual coupled crossing edges, with their lower endpoint first. -/
def crossingEdges (layer : BoundedCompositionLayer) (cut : LayerCut layer) :
    List (Vertex × Vertex) :=
  (layer.vertices.product layer.vertices).filter fun edge =>
    layer.adjacentB edge.1 edge.2 &&
      decide (layer.coordinate edge.1 cut.coordinate = cut.cut) &&
      decide (layer.coordinate edge.2 cut.coordinate = cut.cut + 1)

@[simp] theorem mem_crossingEdges_iff
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (edge : Vertex × Vertex) :
    edge ∈ layer.crossingEdges cut ↔ cut.CrossingEdge edge.1 edge.2 := by
  rcases edge with ⟨lower, upper⟩
  simp only [crossingEdges, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, adjacentB_eq_true_iff, LayerCut.CrossingEdge]
  constructor
  · rintro ⟨_, ⟨hadjacent, hlower⟩, hupper⟩
    exact ⟨hadjacent, hlower, hupper⟩
  · rintro ⟨hadjacent, hlower, hupper⟩
    exact ⟨List.mem_product.mpr ⟨hadjacent.1, hadjacent.2.1⟩,
      ⟨hadjacent, hlower⟩, hupper⟩

theorem crossingEdges_nodup
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) :
    (layer.crossingEdges cut).Nodup := by
  exact (layer.vertices_nodup.product layer.vertices_nodup).filter _

/-- Number of active equality exclusions at a selected oriented cut. -/
def terminalEqualityCount (layer : BoundedCompositionLayer)
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Nat :=
  (if layer.coordinate lowerTerminal cut.coordinate = cut.cut then 1 else 0) +
    (if layer.coordinate upperTerminal cut.coordinate = cut.cut + 1 then 1 else 0)

/-- The shared strict wide boundary, defined once for the wide/thin split. -/
def wideCutThreshold (layer : BoundedCompositionLayer)
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Nat :=
  wideCutBase + 2 * layer.terminalEqualityCount cut lowerTerminal upperTerminal

/-- A separating proper/proper cut whose actual coupled rail beats the
shared `8 + 2e` deletion bound. -/
def IsWideProperCut (layer : BoundedCompositionLayer)
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex) : Prop :=
  cut.Separates lowerTerminal upperTerminal ∧
    layer.t0 cut.coordinate < cut.cut ∧
    cut.cut + 1 < layer.t1 cut.coordinate ∧
    (layer.crossingEdges cut).length >
      layer.wideCutThreshold cut lowerTerminal upperTerminal

/-- Pair-level wide case.  A displayed permutation is included so every
selected coordinate is handled by the same coordinate-zero rail proof. -/
def WideSelectionCase (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  ∃ view : OrderedPlanarView,
    ∃ lowerTerminal upperTerminal : Vertex,
      ∃ cut : LayerCut (layer.permute view),
        cut.coordinate = 0 ∧
        ((lowerTerminal = view.permuteWord left ∧
            upperTerminal = view.permuteWord right) ∨
          (lowerTerminal = view.permuteWord right ∧
            upperTerminal = view.permuteWord left)) ∧
        (layer.permute view).IsWideProperCut cut lowerTerminal upperTerminal

/-- Residual thin case.  This is the exact complement of the shared wide
boundary inside the both-proper branch. -/
def ThinSelectionCase (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.HasBothProperCut ∧ ¬ layer.WideSelectionCase left right

private theorem vertex_eq_of_zero_one_coordinates
    (layer : BoundedCompositionLayer) (first second : Vertex)
    (hdimension : layer.dimension = 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hzero : layer.coordinate first 0 = layer.coordinate second 0)
    (hone : layer.coordinate first 1 = layer.coordinate second 1) :
    first = second := by
  have hposition : layer.rowPosition .view012 first =
      layer.rowPosition .view012 second := by
    simp only [rowPosition, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate]
    congr
  exact rowPosition_injective_on_vertices layer .view012 first second
    hdimension hfirst hsecond hposition

private theorem edge_eq_of_same_lower_and_upper_column
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (first second : Vertex × Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hfirst : cut.CrossingEdge first.1 first.2)
    (hsecond : cut.CrossingEdge second.1 second.2)
    (hlower : first.1 = second.1)
    (hcolumn : layer.coordinate first.2 1 = layer.coordinate second.2 1) :
    first = second := by
  apply Prod.ext hlower
  apply vertex_eq_of_zero_one_coordinates layer first.2 second.2 hdimension
      hfirst.1.2.1 hsecond.1.2.1
  · have hfirstZero := hfirst.2.2
    have hsecondZero := hsecond.2.2
    rw [hcoordinate] at hfirstZero hsecondZero
    omega
  · exact hcolumn

private theorem edge_eq_of_same_upper_and_lower_column
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (first second : Vertex × Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hfirst : cut.CrossingEdge first.1 first.2)
    (hsecond : cut.CrossingEdge second.1 second.2)
    (hupper : first.2 = second.2)
    (hcolumn : layer.coordinate first.1 1 = layer.coordinate second.1 1) :
    first = second := by
  apply Prod.ext
  · apply vertex_eq_of_zero_one_coordinates layer first.1 second.1 hdimension
        hfirst.1.1 hsecond.1.1
    · have hfirstZero := hfirst.2.1
      have hsecondZero := hsecond.2.1
      rw [hcoordinate] at hfirstZero hsecondZero
      omega
    · exact hcolumn
  · exact hupper

private theorem length_le_two_of_columns
    {α : Type} (items : List α) (value : α → Nat)
    (first second : Nat) (hnodup : items.Nodup)
    (hvalues : ∀ item ∈ items, value item = first ∨ value item = second)
    (hinjective : ∀ a ∈ items, ∀ b ∈ items, value a = value b → a = b) :
    items.length ≤ 2 := by
  classical
  have hmapNodup : (items.map value).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a ha b hb hab
    exact hinjective a ha b hb hab
  have hsubset : (items.map value).toFinset ⊆ ({first, second} : Finset Nat) := by
    intro current hcurrent
    simp only [List.mem_toFinset, List.mem_map] at hcurrent
    rcases hcurrent with ⟨item, hitem, rfl⟩
    simpa using hvalues item hitem
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map] at hcard
  exact hcard.trans Finset.card_le_two

private theorem fixed_lower_edges_length_le_two
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lower : Vertex) (items : List (Vertex × Vertex))
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hnodup : items.Nodup)
    (hedges : ∀ edge ∈ items, cut.CrossingEdge edge.1 edge.2)
    (hlower : ∀ edge ∈ items, edge.1 = lower) :
    items.length ≤ 2 := by
  let column := layer.coordinate lower 1
  apply length_le_two_of_columns items
      (fun edge => layer.coordinate edge.2 1) column (column - 1) hnodup
  · intro edge hedge
    have hrail := crossing_column_alternatives_zero layer cut edge.1 edge.2
      hdimension hcoordinate (hedges edge hedge)
    rw [hlower edge hedge] at hrail
    rcases hrail with hsame | hdrop
    · exact Or.inl hsame
    · exact Or.inr (by omega)
  · intro first hfirst second hsecond hequal
    exact edge_eq_of_same_lower_and_upper_column layer cut first second
      hdimension hcoordinate (hedges first hfirst) (hedges second hsecond)
      ((hlower first hfirst).trans (hlower second hsecond).symm) hequal

private theorem fixed_upper_edges_length_le_two
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (upper : Vertex) (items : List (Vertex × Vertex))
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hnodup : items.Nodup)
    (hedges : ∀ edge ∈ items, cut.CrossingEdge edge.1 edge.2)
    (hupper : ∀ edge ∈ items, edge.2 = upper) :
    items.length ≤ 2 := by
  let column := layer.coordinate upper 1
  apply length_le_two_of_columns items
      (fun edge => layer.coordinate edge.1 1) column (column + 1) hnodup
  · intro edge hedge
    have hrail := crossing_column_alternatives_zero layer cut edge.1 edge.2
      hdimension hcoordinate (hedges edge hedge)
    rw [hupper edge hedge] at hrail
    rcases hrail with hsame | hrise
    · exact Or.inl hsame.symm
    · exact Or.inr hrise.symm
  · intro first hfirst second hsecond hequal
    exact edge_eq_of_same_upper_and_lower_column layer cut first second
      hdimension hcoordinate (hedges first hfirst) (hedges second hsecond)
      ((hupper first hfirst).trans (hupper second hsecond).symm) hequal

private theorem filter_partition_length
    {α : Type} (items : List α) (predicate : α → Prop)
    [DecidablePred predicate] :
    items.length =
      (items.filter fun item => decide (predicate item)).length +
      (items.filter fun item => !(decide (predicate item))).length := by
  induction items with
  | nil => simp
  | cons item items ih =>
      by_cases hitem : predicate item
      · simp [hitem, ih]
        omega
      · simp [hitem, ih]
        omega

private theorem length_le_twice_of_cover
    {α β : Type}
    (items : List α) (tags : List β) (relation : β → α → Prop)
    (hnodup : items.Nodup)
    (hcover : ∀ item ∈ items, ∃ tag ∈ tags, relation tag item)
    (hfiber : ∀ tag ∈ tags, ∀ subitems : List α,
      subitems.Nodup →
      (∀ item ∈ subitems, item ∈ items) →
      (∀ item ∈ subitems, relation tag item) →
      subitems.length ≤ 2) :
    items.length ≤ 2 * tags.length := by
  classical
  induction tags generalizing items with
  | nil =>
      cases items with
      | nil => simp
      | cons item tail =>
          exfalso
          rcases hcover item (by simp) with ⟨tag, htag, _⟩
          simp at htag
  | cons tag tags ih =>
      let hit := items.filter fun item => relation tag item
      let miss := items.filter fun item => !(decide (relation tag item))
      have hsplit : items.length = hit.length + miss.length := by
        exact filter_partition_length items (relation tag)
      have hhit : hit.length ≤ 2 := by
        apply hfiber tag (by simp) hit
        · exact hnodup.filter _
        · intro item hitem
          exact List.mem_of_mem_filter hitem
        · intro item hitem
          exact of_decide_eq_true (List.mem_filter.mp hitem).2
      have hmissCover : ∀ item ∈ miss,
          ∃ next ∈ tags, relation next item := by
        intro item hitem
        have hitemOriginal := List.mem_of_mem_filter hitem
        have hfalse : decide (relation tag item) = false := by
          simpa using (List.mem_filter.mp hitem).2
        have hnot := of_decide_eq_false hfalse
        rcases hcover item hitemOriginal with ⟨next, hnext, hrelation⟩
        simp only [List.mem_cons] at hnext
        rcases hnext with rfl | hnext
        · exact False.elim (hnot hrelation)
        · exact ⟨next, hnext, hrelation⟩
      have hmissFiber : ∀ next ∈ tags, ∀ subitems : List α,
          subitems.Nodup →
          (∀ item ∈ subitems, item ∈ miss) →
          (∀ item ∈ subitems, relation next item) →
          subitems.length ≤ 2 := by
        intro next hnext subitems hsubNodup hsubmem hrelation
        apply hfiber next (by simp [hnext]) subitems hsubNodup
        · intro item hitem
          exact List.mem_of_mem_filter (hsubmem item hitem)
        · exact hrelation
      have hmiss := ih miss (hnodup.filter _) hmissCover hmissFiber
      rw [hsplit]
      simp only [List.length_cons]
      omega

private theorem length_le_of_injective_into
    {α β : Type}
    (source : List α) (target : List β) (map : α → β)
    (hsource : source.Nodup)
    (hinjective : ∀ first ∈ source, ∀ second ∈ source,
      map first = map second → first = second)
    (hinto : ∀ item ∈ source, map item ∈ target) :
    source.length ≤ target.length := by
  classical
  have hmapNodup : (source.map map).Nodup := by
    rw [List.nodup_map_iff_inj_on hsource]
    exact hinjective
  have hsubset : (source.map map).toFinset ⊆ target.toFinset := by
    intro item hitem
    simp only [List.mem_toFinset, List.mem_map] at hitem ⊢
    rcases hitem with ⟨sourceItem, hsourceItem, rfl⟩
    exact hinto sourceItem hsourceItem
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map] at hcard
  exact hcard.trans (List.toFinset_card_le target)

/-- Vertices on coordinate zero's minimum row. -/
def zeroInterfaceVertices (layer : BoundedCompositionLayer) : List Vertex :=
  layer.vertices.filter fun word => decide (layer.coordinate word 0 = 0)

/-- Vertices on coordinate zero's maximum row. -/
def maxInterfaceVertices (layer : BoundedCompositionLayer) : List Vertex :=
  layer.vertices.filter fun word =>
    decide (layer.coordinate word 0 = layer.capacity 0)

private theorem zeroCoordinatePositions_length_le_four
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (view : OrderedPlanarView) :
    ((profileVertices literal.profile).filter fun position =>
      decide (ZeroCoordinatePosition view literal.profile position)).length ≤ 4 := by
  simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil,
    or_false] at hliteral
  rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals cases view <;> decide

private theorem zeroInterfaceVertices_length_le_four_of_smallFactorStar
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsmall : layer.SmallFactorStar left right) :
    layer.zeroInterfaceVertices.length ≤ 4 := by
  rcases hsmall with ⟨hdimension, _, _, _, _, view, _, literal,
    hliteral, hprofile, _⟩
  let positions := (profileVertices literal.profile).filter fun position =>
    decide (ZeroCoordinatePosition view literal.profile position)
  have hbound : positions.length ≤ 4 :=
    zeroCoordinatePositions_length_le_four literal hliteral view
  have hsourceNodup : layer.zeroInterfaceVertices.Nodup :=
    layer.vertices_nodup.filter _
  have hinjective : ∀ first ∈ layer.zeroInterfaceVertices,
      ∀ second ∈ layer.zeroInterfaceVertices,
      layer.rowPosition view first = layer.rowPosition view second →
        first = second := by
    intro first hfirst second hsecond hequal
    apply rowPosition_injective_on_vertices layer view first second hdimension
    · exact (List.mem_filter.mp hfirst).1
    · exact (List.mem_filter.mp hsecond).1
    · exact hequal
  have hinto : ∀ word ∈ layer.zeroInterfaceVertices,
      layer.rowPosition view word ∈ positions := by
    intro word hword
    have hvertex := (List.mem_filter.mp hword).1
    have hzero := of_decide_eq_true (List.mem_filter.mp hword).2
    rw [List.mem_filter]
    constructor
    · rw [← hprofile]
      exact rowPosition_mem_profileVertices layer view word hdimension hvertex
    · apply decide_eq_true
      rw [← hprofile]
      exact zeroCoordinatePosition_of_coordinate_zero layer view word
        hdimension hvertex hzero
  exact (length_le_of_injective_into layer.zeroInterfaceVertices positions
    (layer.rowPosition view) hsourceNodup hinjective hinto).trans hbound

private theorem maxInterfaceVertices_length_le_four_of_smallFactorStar
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsmall : layer.SmallFactorStar left right) :
    layer.maxInterfaceVertices.length ≤ 4 := by
  have hdimension := hsmall.1
  have hleft := hsmall.2.1
  have hright := hsmall.2.2.1
  have hsmallComplement :=
    (smallFactorStar_complementWord_iff layer left right hdimension
      hleft hright).2 hsmall
  have hbound := zeroInterfaceVertices_length_le_four_of_smallFactorStar
    layer.globalComplement (layer.complementWord left)
      (layer.complementWord right) hsmallComplement
  have hsourceNodup : layer.maxInterfaceVertices.Nodup :=
    layer.vertices_nodup.filter _
  have hinjective : ∀ first ∈ layer.maxInterfaceVertices,
      ∀ second ∈ layer.maxInterfaceVertices,
      layer.complementWord first = layer.complementWord second →
        first = second := by
    intro first hfirst second hsecond hequal
    have hfirstVertex := (List.mem_filter.mp hfirst).1
    have hsecondVertex := (List.mem_filter.mp hsecond).1
    have := congrArg layer.globalComplement.complementWord hequal
    simpa [complementWord_complementWord layer first hdimension hfirstVertex,
      complementWord_complementWord layer second hdimension hsecondVertex]
      using this
  have hinto : ∀ word ∈ layer.maxInterfaceVertices,
      layer.complementWord word ∈ layer.globalComplement.zeroInterfaceVertices := by
    intro word hword
    have hvertex := (List.mem_filter.mp hword).1
    have hmax := of_decide_eq_true (List.mem_filter.mp hword).2
    simp only [zeroInterfaceVertices, List.mem_filter]
    constructor
    · exact isVertex_complementWord layer word hdimension hvertex
    · apply decide_eq_true
      rw [coordinate_complementWord layer word 0 hdimension
        ((layer.isVertex_length word hvertex).trans hdimension) (by omega), hmax]
      omega
  exact (length_le_of_injective_into layer.maxInterfaceVertices
    layer.globalComplement.zeroInterfaceVertices layer.complementWord
    hsourceNodup hinjective hinto).trans hbound

private theorem crossingEdges_length_le_twice_maxInterfaceVertices
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0) :
    (layer.crossingEdges cut).length ≤
      2 * cut.lowerLayer.maxInterfaceVertices.length := by
  apply length_le_twice_of_cover (layer.crossingEdges cut)
    cut.lowerLayer.maxInterfaceVertices (fun lower edge => edge.1 = lower)
    (layer.crossingEdges_nodup cut)
  · intro edge hedge
    have hcrossing := (layer.mem_crossingEdges_iff cut edge).1 hedge
    refine ⟨edge.1, ?_, rfl⟩
    simp only [maxInterfaceVertices, List.mem_filter]
    exact ⟨cut.lowerLayer_isVertex_of_onLowerSide edge.1
        ⟨hcrossing.1.1, by rw [hcrossing.2.1]⟩, by
      apply decide_eq_true
      have hcapacity := cut.lowerLayer_capacity_self
      rw [hcoordinate] at hcapacity
      change layer.coordinate edge.1 0 = cut.lowerLayer.capacity 0
      rw [hcapacity]
      simpa [hcoordinate] using hcrossing.2.1⟩
  · intro lower hlower subitems hnodup hmem hfixed
    apply fixed_lower_edges_length_le_two layer cut lower subitems hdimension
      hcoordinate hnodup
    · intro edge hedge
      exact (layer.mem_crossingEdges_iff cut edge).1 (hmem edge hedge)
    · exact hfixed

private theorem crossingEdges_length_le_twice_zeroInterfaceVertices
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0) :
    (layer.crossingEdges cut).length ≤
      2 * cut.upperLayer.zeroInterfaceVertices.length := by
  apply length_le_twice_of_cover (layer.crossingEdges cut)
    cut.upperLayer.zeroInterfaceVertices
    (fun upper edge => cut.translateUpper edge.2 = upper)
    (layer.crossingEdges_nodup cut)
  · intro edge hedge
    have hcrossing := (layer.mem_crossingEdges_iff cut edge).1 hedge
    let translated := cut.translateUpper edge.2
    refine ⟨translated, ?_, rfl⟩
    simp only [zeroInterfaceVertices, List.mem_filter]
    have hupperSide : cut.OnUpperSide edge.2 :=
      ⟨hcrossing.1.2.1, by rw [hcrossing.2.2]; omega⟩
    constructor
    · exact cut.upperLayer_isVertex_translateUpper edge.2 hupperSide
    · apply decide_eq_true
      have hlength := layer.isVertex_length edge.2 hcrossing.1.2.1
      have hself := cut.translateUpper_coordinate_self edge.2 hlength
      rw [hcoordinate] at hself
      have hedgeZero : layer.coordinate edge.2 0 = cut.cut + 1 := by
        simpa [hcoordinate] using hcrossing.2.2
      change layer.coordinate translated 0 = 0
      change (cut.translateUpper edge.2).getD 0 0 = 0
      change (cut.translateUpper edge.2).getD 0 0 =
        edge.2.getD 0 0 - cut.cut - 1 at hself
      change edge.2.getD 0 0 = cut.cut + 1 at hedgeZero
      omega
  · intro upper hupper subitems hnodup hmem hfixed
    cases subitems with
    | nil => simp
    | cons first tail =>
      have hfirst : first ∈ first :: tail := by simp
      apply fixed_upper_edges_length_le_two layer cut first.2 (first :: tail) hdimension
        hcoordinate hnodup
      · intro edge hedge
        exact (layer.mem_crossingEdges_iff cut edge).1 (hmem edge hedge)
      · intro edge hedge
        have htranslated : cut.translateUpper edge.2 =
            cut.translateUpper first.2 :=
          (hfixed edge hedge).trans (hfixed first hfirst).symm
        have hedgeCrossing :=
          (layer.mem_crossingEdges_iff cut edge).1 (hmem edge hedge)
        have hfirstCrossing :=
          (layer.mem_crossingEdges_iff cut first).1 (hmem first hfirst)
        have hedgeLength := layer.isVertex_length edge.2 hedgeCrossing.1.2.1
        have hfirstLength := layer.isVertex_length first.2 hfirstCrossing.1.2.1
        have hedgeUpper : cut.cut < layer.coordinate edge.2 cut.coordinate := by
          rw [hedgeCrossing.2.2]
          omega
        have hfirstUpper : cut.cut < layer.coordinate first.2 cut.coordinate := by
          rw [hfirstCrossing.2.2]
          omega
        rw [← cut.liftUpper_translateUpper edge.2 hedgeLength hedgeUpper,
          ← cut.liftUpper_translateUpper first.2 hfirstLength hfirstUpper,
          htranslated]

private theorem crossingEdges_length_le_eight_of_lower_smallFactorStar
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal lowerInterface : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hsmall : cut.lowerLayer.SmallFactorStar lowerTerminal lowerInterface) :
    (layer.crossingEdges cut).length ≤ wideCutBase := by
  have hfour := maxInterfaceVertices_length_le_four_of_smallFactorStar
    cut.lowerLayer lowerTerminal lowerInterface hsmall
  have htwice := crossingEdges_length_le_twice_maxInterfaceVertices layer cut
    hdimension hcoordinate
  simp only [wideCutBase]
  omega

private theorem crossingEdges_length_le_eight_of_upper_smallFactorStar
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (upperInterface upperTerminal : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hsmall : cut.upperLayer.SmallFactorStar
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)) :
    (layer.crossingEdges cut).length ≤ wideCutBase := by
  have hfour := zeroInterfaceVertices_length_le_four_of_smallFactorStar
    cut.upperLayer (cut.translateUpper upperInterface)
      (cut.translateUpper upperTerminal) hsmall
  have htwice := crossingEdges_length_le_twice_zeroInterfaceVertices layer cut
    hdimension hcoordinate
  simp only [wideCutBase]
  omega

private theorem vertex_eq_of_zero_two_coordinates
    (layer : BoundedCompositionLayer) (first second : Vertex)
    (hdimension : layer.dimension = 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hzero : layer.coordinate first 0 = layer.coordinate second 0)
    (htwo : layer.coordinate first 2 = layer.coordinate second 2) :
    first = second := by
  have hposition : layer.rowPosition .view021 first =
      layer.rowPosition .view021 second := by
    simp only [rowPosition, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate]
    congr
  exact rowPosition_injective_on_vertices layer .view021 first second
    hdimension hfirst hsecond hposition

private theorem vertex_eq_of_zero_other_coordinate
    (layer : BoundedCompositionLayer) (first second : Vertex)
    (other : Nat) (hdimension : layer.dimension = 3)
    (hotherPositive : 0 < other) (hotherThree : other < 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hzero : layer.coordinate first 0 = layer.coordinate second 0)
    (hother : layer.coordinate first other = layer.coordinate second other) :
    first = second := by
  have hcases : other = 1 ∨ other = 2 := by omega
  rcases hcases with rfl | rfl
  · exact vertex_eq_of_zero_one_coordinates layer first second hdimension
      hfirst hsecond hzero hother
  · exact vertex_eq_of_zero_two_coordinates layer first second hdimension
      hfirst hsecond hzero hother

private inductive WideForbiddenTag where
  | lowerCorridor (coordinate : Nat)
  | upperCorridor (coordinate : Nat)
  | lowerEquality
  | upperEquality
deriving DecidableEq

private def wideForbiddenTagsZero
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) : List WideForbiddenTag :=
  [.lowerCorridor 1, .lowerCorridor 2,
    .upperCorridor 1, .upperCorridor 2] ++
  (if layer.coordinate lowerTerminal 0 = cut.cut then [.lowerEquality]
    else []) ++
  (if layer.coordinate upperTerminal 0 = cut.cut + 1 then [.upperEquality]
    else [])

private theorem wideForbiddenTagsZero_length
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hcoordinate : cut.coordinate = 0) :
    (wideForbiddenTagsZero layer cut lowerTerminal upperTerminal).length =
      4 + layer.terminalEqualityCount cut lowerTerminal upperTerminal := by
  by_cases hlower : layer.coordinate lowerTerminal 0 = cut.cut <;>
    by_cases hupper : layer.coordinate upperTerminal 0 = cut.cut + 1 <;>
      simp [wideForbiddenTagsZero, terminalEqualityCount, hcoordinate,
        hlower, hupper]

private def WideForbiddenTag.Matches
    (layer : BoundedCompositionLayer) (_cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) :
    WideForbiddenTag → (Vertex × Vertex) → Prop
  | .lowerCorridor coordinate, edge =>
      layer.coordinate edge.1 coordinate =
        layer.coordinate lowerTerminal coordinate
  | .upperCorridor coordinate, edge =>
      layer.coordinate edge.2 coordinate =
        layer.coordinate upperTerminal coordinate
  | .lowerEquality, edge => edge.1 = lowerTerminal
  | .upperEquality, edge => edge.2 = upperTerminal

private instance wideForbiddenTagMatchesDecidable
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) (tag : WideForbiddenTag) :
    DecidablePred (tag.Matches layer cut lowerTerminal upperTerminal) := by
  cases tag <;> unfold WideForbiddenTag.Matches <;> infer_instance

private theorem wideForbiddenTag_fiber_length_le_two
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (tag : WideForbiddenTag)
    (htag : tag ∈ wideForbiddenTagsZero layer cut lowerTerminal upperTerminal)
    (items : List (Vertex × Vertex)) (hnodup : items.Nodup)
    (hedges : ∀ edge ∈ items, edge ∈ layer.crossingEdges cut)
    (hmatches : ∀ edge ∈ items,
      tag.Matches layer cut lowerTerminal upperTerminal edge) :
    items.length ≤ 2 := by
  cases tag with
  | lowerEquality =>
      apply fixed_lower_edges_length_le_two layer cut lowerTerminal items
        hdimension hcoordinate hnodup
      · intro edge hedge
        exact (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
      · exact hmatches
  | upperEquality =>
      apply fixed_upper_edges_length_le_two layer cut upperTerminal items
        hdimension hcoordinate hnodup
      · intro edge hedge
        exact (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
      · exact hmatches
  | lowerCorridor coordinate =>
      have hcoordinateCases : coordinate = 1 ∨ coordinate = 2 := by
        simp only [wideForbiddenTagsZero, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at htag
        aesop
      cases items with
      | nil => simp
      | cons first tail =>
          have hfirst : first ∈ first :: tail := by simp
          apply fixed_lower_edges_length_le_two layer cut first.1 (first :: tail)
            hdimension hcoordinate hnodup
          · intro edge hedge
            exact (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
          · intro edge hedge
            have hedgeCrossing :=
              (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
            have hfirstCrossing :=
              (layer.mem_crossingEdges_iff cut first).1 (hedges first hfirst)
            apply vertex_eq_of_zero_other_coordinate layer edge.1 first.1
              coordinate hdimension
            · omega
            · omega
            · exact hedgeCrossing.1.1
            · exact hfirstCrossing.1.1
            · have hedgeZero := hedgeCrossing.2.1
              have hfirstZero := hfirstCrossing.2.1
              rw [hcoordinate] at hedgeZero hfirstZero
              omega
            · rw [hmatches edge hedge, hmatches first hfirst]
  | upperCorridor coordinate =>
      have hcoordinateCases : coordinate = 1 ∨ coordinate = 2 := by
        simp only [wideForbiddenTagsZero, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at htag
        aesop
      cases items with
      | nil => simp
      | cons first tail =>
          have hfirst : first ∈ first :: tail := by simp
          apply fixed_upper_edges_length_le_two layer cut first.2 (first :: tail)
            hdimension hcoordinate hnodup
          · intro edge hedge
            exact (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
          · intro edge hedge
            have hedgeCrossing :=
              (layer.mem_crossingEdges_iff cut edge).1 (hedges edge hedge)
            have hfirstCrossing :=
              (layer.mem_crossingEdges_iff cut first).1 (hedges first hfirst)
            apply vertex_eq_of_zero_other_coordinate layer edge.2 first.2
              coordinate hdimension
            · omega
            · omega
            · exact hedgeCrossing.1.2.1
            · exact hfirstCrossing.1.2.1
            · have hedgeZero := hedgeCrossing.2.2
              have hfirstZero := hfirstCrossing.2.2
              rw [hcoordinate] at hedgeZero hfirstZero
              omega
            · rw [hmatches edge hedge, hmatches first hfirst]

private theorem lower_corridor_matches_forbidden_tag
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) (edge : Vertex × Vertex)
    (hcoordinate : cut.coordinate = 0)
    (hedge : cut.CrossingEdge edge.1 edge.2)
    (hcorridor : cut.lowerLayer.Corridor lowerTerminal edge.1) :
    ∃ tag ∈ wideForbiddenTagsZero layer cut lowerTerminal upperTerminal,
      tag.Matches layer cut lowerTerminal upperTerminal edge := by
  rcases hcorridor with ⟨_, _, _, _, view, _, hshared, _, hrowUpper, _, _⟩
  have hrowCoordinate : view.rowCoordinate < 3 := by
    cases view <;> norm_num [OrderedPlanarView.rowCoordinate]
  have hnotZero : view.rowCoordinate ≠ 0 := by
    intro hzero
    have hcapacity := cut.lowerLayer_capacity_self
    rw [hcoordinate] at hcapacity
    have hinterfaceZero : cut.lowerLayer.coordinate edge.1 0 = cut.cut := by
      simpa [BoundedCompositionLayer.coordinate, hcoordinate] using hedge.2.1
    have hsharedZero : cut.lowerLayer.coordinate lowerTerminal 0 =
        cut.lowerLayer.coordinate edge.1 0 := by
      simpa only [hzero] using hshared
    have hterminalZero : cut.lowerLayer.coordinate lowerTerminal 0 = cut.cut :=
      hsharedZero.trans hinterfaceZero
    have hterminalLt : cut.lowerLayer.coordinate lowerTerminal 0 <
        cut.lowerLayer.rowUpper view := by
      simpa only [hzero] using hrowUpper
    have hrowUpperLe : cut.lowerLayer.rowUpper view ≤
        cut.lowerLayer.capacity 0 := by
      simp only [rowUpper, hzero]
      exact min_le_left _ _
    rw [hcapacity] at hrowUpperLe
    omega
  interval_cases view.rowCoordinate
  · omega
  · refine ⟨.lowerCorridor 1, by
      simp [wideForbiddenTagsZero], ?_⟩
    exact hshared.symm
  · refine ⟨.lowerCorridor 2, by
      simp [wideForbiddenTagsZero], ?_⟩
    exact hshared.symm

private theorem upper_corridor_matches_forbidden_tag
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) (edge : Vertex × Vertex)
    (hcoordinate : cut.coordinate = 0)
    (hedge : cut.CrossingEdge edge.1 edge.2)
    (hcorridor : cut.upperLayer.Corridor
      (cut.translateUpper edge.2) (cut.translateUpper upperTerminal)) :
    ∃ tag ∈ wideForbiddenTagsZero layer cut lowerTerminal upperTerminal,
      tag.Matches layer cut lowerTerminal upperTerminal edge := by
  rcases hcorridor with ⟨_, _, _, _, view, _, hshared, hrowLower, _, _, _⟩
  have hrowCoordinate : view.rowCoordinate < 3 := by
    cases view <;> norm_num [OrderedPlanarView.rowCoordinate]
  have hinterfaceZero : cut.upperLayer.coordinate
      (cut.translateUpper edge.2) 0 = 0 := by
    have hlength := layer.isVertex_length edge.2 hedge.1.2.1
    have hself := cut.translateUpper_coordinate_self edge.2 hlength
    have hedgeZero : layer.coordinate edge.2 0 = cut.cut + 1 := by
      simpa [hcoordinate] using hedge.2.2
    rw [hcoordinate] at hself
    change (cut.translateUpper edge.2).getD 0 0 = 0
    change (cut.translateUpper edge.2).getD 0 0 =
      edge.2.getD 0 0 - cut.cut - 1 at hself
    change edge.2.getD 0 0 = cut.cut + 1 at hedgeZero
    omega
  have hnotZero : view.rowCoordinate ≠ 0 := by
    intro hzero
    have himpossible : cut.upperLayer.rowLower view < 0 := by
      simpa only [hzero, hinterfaceZero] using hrowLower
    omega
  interval_cases view.rowCoordinate
  · omega
  · refine ⟨.upperCorridor 1, by
      simp [wideForbiddenTagsZero], ?_⟩
    have hinterface := cut.translateUpper_coordinate_of_ne edge.2 1 (by omega)
    have hterminal := cut.translateUpper_coordinate_of_ne upperTerminal 1 (by omega)
    change cut.upperLayer.coordinate (cut.translateUpper edge.2) 1 =
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 1 at hshared
    change layer.coordinate (cut.translateUpper edge.2) 1 =
      layer.coordinate (cut.translateUpper upperTerminal) 1 at hshared
    rw [hinterface, hterminal] at hshared
    exact hshared
  · refine ⟨.upperCorridor 2, by
      simp [wideForbiddenTagsZero], ?_⟩
    have hinterface := cut.translateUpper_coordinate_of_ne edge.2 2 (by omega)
    have hterminal := cut.translateUpper_coordinate_of_ne upperTerminal 2 (by omega)
    change cut.upperLayer.coordinate (cut.translateUpper edge.2) 2 =
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 2 at hshared
    change layer.coordinate (cut.translateUpper edge.2) 2 =
      layer.coordinate (cut.translateUpper upperTerminal) 2 at hshared
    rw [hinterface, hterminal] at hshared
    exact hshared

/-- The strict `M > 8 + 2e` count leaves a single coupled edge accepted by
both positive proper halves. -/
private theorem exists_wide_good_crossing_edge_zero
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hwide : layer.IsWideProperCut cut lowerTerminal upperTerminal) :
    ∃ lowerInterface upperInterface : Vertex,
      cut.CrossingEdge lowerInterface upperInterface ∧
      lowerTerminal ≠ lowerInterface ∧
      ¬ cut.lowerLayer.BadStar lowerTerminal lowerInterface ∧
      cut.translateUpper upperInterface ≠ cut.translateUpper upperTerminal ∧
      ¬ cut.upperLayer.BadStar (cut.translateUpper upperInterface)
        (cut.translateUpper upperTerminal) := by
  rcases hwide with ⟨hseparates, ht0, ht1, hlength⟩
  by_contra hnone
  have hrejected : ∀ edge ∈ layer.crossingEdges cut,
      ∃ tag ∈ wideForbiddenTagsZero layer cut lowerTerminal upperTerminal,
        tag.Matches layer cut lowerTerminal upperTerminal edge := by
    intro edge hedge
    have hcrossing := (layer.mem_crossingEdges_iff cut edge).1 hedge
    by_cases hlowerEqual : edge.1 = lowerTerminal
    · refine ⟨.lowerEquality, ?_, hlowerEqual⟩
      simp [wideForbiddenTagsZero]
      have := hcrossing.2.1
      rw [hcoordinate] at this
      simpa [hlowerEqual] using this
    · by_cases hlowerBad : cut.lowerLayer.BadStar lowerTerminal edge.1
      · rcases hlowerBad with hlowerCorridor | hlowerSmall
        · exact lower_corridor_matches_forbidden_tag layer cut lowerTerminal
            upperTerminal edge hcoordinate hcrossing hlowerCorridor
        · have hsmallBound :=
            crossingEdges_length_le_eight_of_lower_smallFactorStar layer cut
              lowerTerminal edge.1 hdimension hcoordinate hlowerSmall
          simp only [wideCutThreshold, wideCutBase] at hlength
          simp only [wideCutBase] at hsmallBound
          omega
      · by_cases hupperEqual : edge.2 = upperTerminal
        · refine ⟨.upperEquality, ?_, hupperEqual⟩
          simp [wideForbiddenTagsZero]
          have := hcrossing.2.2
          rw [hcoordinate] at this
          simpa [hupperEqual] using this
        · have htranslatedNe : cut.translateUpper edge.2 ≠
              cut.translateUpper upperTerminal := by
            intro hequal
            apply hupperEqual
            have hedgeLength := layer.isVertex_length edge.2 hcrossing.1.2.1
            have hterminalLength := layer.isVertex_length upperTerminal hseparates.2.1
            have hedgeUpper : cut.cut < layer.coordinate edge.2 cut.coordinate := by
              rw [hcrossing.2.2]
              omega
            have hterminalUpper := hseparates.2.2
            rw [← cut.liftUpper_translateUpper edge.2 hedgeLength hedgeUpper,
              ← cut.liftUpper_translateUpper upperTerminal hterminalLength
                hterminalUpper, hequal]
          by_cases hupperBad : cut.upperLayer.BadStar
              (cut.translateUpper edge.2) (cut.translateUpper upperTerminal)
          · rcases hupperBad with hupperCorridor | hupperSmall
            · exact upper_corridor_matches_forbidden_tag layer cut lowerTerminal
                upperTerminal edge hcoordinate hcrossing hupperCorridor
            · have hsmallBound :=
                crossingEdges_length_le_eight_of_upper_smallFactorStar layer cut
                  edge.2 upperTerminal hdimension hcoordinate hupperSmall
              simp only [wideCutThreshold, wideCutBase] at hlength
              simp only [wideCutBase] at hsmallBound
              omega
          · exfalso
            apply hnone
            exact ⟨edge.1, edge.2, hcrossing, Ne.symm hlowerEqual,
              hlowerBad, htranslatedNe, hupperBad⟩
  have hcoverBound : (layer.crossingEdges cut).length ≤
      2 * (wideForbiddenTagsZero layer cut lowerTerminal upperTerminal).length := by
    apply length_le_twice_of_cover (layer.crossingEdges cut)
      (wideForbiddenTagsZero layer cut lowerTerminal upperTerminal)
      (WideForbiddenTag.Matches layer cut lowerTerminal upperTerminal)
      (layer.crossingEdges_nodup cut) hrejected
    intro tag htag items hnodup hmem hmatches
    exact wideForbiddenTag_fiber_length_le_two layer cut lowerTerminal
      upperTerminal hdimension hcoordinate tag htag items hnodup hmem hmatches
  rw [wideForbiddenTagsZero_length layer cut lowerTerminal upperTerminal
      hcoordinate] at hcoverBound
  simp only [wideCutThreshold, wideCutBase] at hlength
  omega

private theorem wide_cut_witness_zero
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hwide : layer.IsWideProperCut cut lowerTerminal upperTerminal) :
    layer.SelectedCutWitness lowerTerminal upperTerminal := by
  rcases hwide with ⟨hseparates, ht0, ht1, hlength⟩
  have hwideAgain : layer.IsWideProperCut cut lowerTerminal upperTerminal :=
    ⟨hseparates, ht0, ht1, hlength⟩
  rcases exists_wide_good_crossing_edge_zero layer cut lowerTerminal
      upperTerminal hdimension hcoordinate hwideAgain with
    ⟨lowerInterface, upperInterface, hedge, hlowerNe, hlowerBad,
      hupperNe, hupperBad⟩
  have hlowerPositive := lowerLayer_positiveCapacities layer cut hpositive ht0
  have hlowerProper := lowerLayer_properRank layer cut hproper ht0
  have hupperPositive := upperLayer_positiveCapacities layer cut hpositive ht1
  have hupperProper := upperLayer_properRank layer cut hproper ht1
  have hlowerTerminalVertex : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1
  have hlowerInterfaceVertex : cut.lowerLayer.IsVertex lowerInterface :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
      ⟨hedge.1.1, by rw [hedge.2.1]⟩
  have hupperInterfaceVertex : cut.upperLayer.IsVertex
      (cut.translateUpper upperInterface) :=
    cut.upperLayer_isVertex_translateUpper upperInterface
      ⟨hedge.1.2.1, by rw [hedge.2.2]; omega⟩
  have hupperTerminalVertex : cut.upperLayer.IsVertex
      (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
  refine ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    Or.inl ⟨rfl, rfl⟩, hseparates, hedge, ?_, ?_⟩
  · exact da_of_proper_half cut.lowerLayer lowerTerminal lowerInterface
      hlowerTerminalVertex hlowerInterfaceVertex hlowerPositive hlowerProper
      (cut.lowerLayer_dimension.trans hdimension) hlowerNe hlowerBad
  · exact da_of_proper_half cut.upperLayer (cut.translateUpper upperInterface)
      (cut.translateUpper upperTerminal) hupperInterfaceVertex
      hupperTerminalVertex hupperPositive hupperProper
      (cut.upperLayer_dimension.trans hdimension) hupperNe hupperBad

/-- The proper/proper wide branch of planar selection. -/
theorem selection_wide
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (_hne : left ≠ right) (_hbad : ¬ layer.BadStar left right)
    (hwide : layer.WideSelectionCase left right) :
    layer.SelectedCutWitness left right := by
  rcases hwide with ⟨view, lowerTerminal, upperTerminal, cut, hcoordinate,
    horientation, hcutWide⟩
  have hdisplayed := wide_cut_witness_zero (layer.permute view) cut
    lowerTerminal upperTerminal
    (permute_positiveCapacities layer view hdimension hpositive)
    (permute_properRank layer view hdimension hproper) (by simp)
    hcoordinate hcutWide
  have hdisplayedPair : (layer.permute view).SelectedCutWitness
      (view.permuteWord left) (view.permuteWord right) := by
    rcases horientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisplayed
    · exact selectedCutWitness_swap (layer.permute view)
        (view.permuteWord right) (view.permuteWord left) hdisplayed
  exact selectedCutWitness_of_permute layer view left right hdimension
    hleft hright hdisplayedPair

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
