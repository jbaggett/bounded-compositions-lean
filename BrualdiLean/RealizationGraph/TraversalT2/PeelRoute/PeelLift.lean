/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Reroute
import BrualdiLean.RealizationGraph.TraversalT2.ShortRows
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import BrualdiLean.RealizationGraph.TraversalT2.LayerMoves

/-!
# Lemma 6.5(i): extending a path across two peeled rows

The top proof opens a Hamilton path of the retained half at an edge in its
last row.  `short_two_rows` supplies the path through the two omitted rows,
and the first lemma below performs the resulting list splice.  Coordinate
permutation handles the choice of row coordinate, and complementation handles
the bottom peel.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private theorem splice_forward
    (layer : BoundedCompositionLayer) (u v x y a b : Vertex)
    (before middle after : List Vertex)
    (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (horder : ShortPath layer.Adjacent u v (before ++ x :: y :: after))
    (hmiddle : ShortPath layer.Adjacent a b middle)
    (hdisjoint : List.Disjoint (before ++ x :: y :: after) middle)
    (hxa : layer.Adjacent x a) (hby : layer.Adjacent b y)
    (hcover : ∀ z, z ∈ layer.vertices ↔
      z ∈ before ++ x :: y :: after ∨ z ∈ middle) :
    layer.SpanningPathOrder u v
      (before ++ x :: middle ++ y :: after) := by
  rcases horder with ⟨hhead, hlast, hnodup, hchain⟩
  let left := before ++ [x]
  let right := y :: after
  have holdEq : before ++ x :: y :: after = left ++ right := by
    simp [left, right, List.append_assoc]
  have hnewEq : before ++ x :: middle ++ y :: after =
      (left ++ middle) ++ right := by
    simp [left, right, List.append_assoc]
  have hleftRightNodup : (left ++ right).Nodup := by
    simpa only [holdEq] using hnodup
  rcases List.nodup_append.mp hleftRightNodup with
    ⟨hleftNodup, hrightNodup, hleftRight⟩
  have hleftMiddle : ∀ p ∈ left, ∀ q ∈ middle, p ≠ q := by
    intro p hp q hq hpq
    apply hdisjoint
    · rw [holdEq]
      exact List.mem_append_left right hp
    · simpa [hpq] using hq
  have hmiddleRight : ∀ p ∈ middle, ∀ q ∈ right, p ≠ q := by
    intro p hp q hq hpq
    apply hdisjoint
    · rw [holdEq]
      exact List.mem_append_right left hq
    · simpa [hpq] using hp
  have hleftMiddleNodup : (left ++ middle).Nodup :=
    List.nodup_append.mpr
      ⟨hleftNodup, hmiddle.2.2.1, hleftMiddle⟩
  have hnewNodup : ((left ++ middle) ++ right).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hleftMiddleNodup, hrightNodup, ?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hleftRight p hp q hq
    · exact hmiddleRight p hp q hq
  have hleftRightChain : (left ++ right).IsChain layer.Adjacent := by
    simpa only [holdEq] using hchain
  rcases List.isChain_append.mp hleftRightChain with
    ⟨hleftChain, hrightChain, _⟩
  have hleftMiddleChain : (left ++ middle).IsChain layer.Adjacent := by
    apply hleftChain.append hmiddle.2.2.2
    intro p hp q hq
    have hpEq : p = x := by simpa [left] using hp.symm
    have hqEq : q = a := by simpa [hmiddle.1] using hq.symm
    simpa [hpEq, hqEq] using hxa
  have hnewChain : ((left ++ middle) ++ right).IsChain layer.Adjacent := by
    apply hleftMiddleChain.append hrightChain
    intro p hp q hq
    have hpEq : p = b := by simpa [hmiddle.2.1] using hp.symm
    have hqEq : q = y := by simpa [right] using hq.symm
    simpa [hpEq, hqEq] using hby
  have hnewHead : (before ++ x :: middle ++ y :: after).head? = some u := by
    cases before <;> simpa using hhead
  have hnewLast : (before ++ x :: middle ++ y :: after).getLast? = some v := by
    have hrightNonempty : right ≠ [] := by simp [right]
    have holdLast : (left ++ right).getLast? = some v := by
      simpa only [holdEq] using hlast
    rw [List.getLast?_append_of_ne_nil left hrightNonempty] at holdLast
    rw [hnewEq, List.getLast?_append_of_ne_nil (left ++ middle) hrightNonempty]
    exact holdLast
  refine ⟨hu, hv, hnewHead, hnewLast, ?_, ?_, ?_⟩
  · simpa only [hnewEq] using hnewNodup
  · rw [listConsecutive_iff_isChain_t2]
    simpa only [hnewEq] using hnewChain
  · intro z
    rw [hcover z]
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    tauto

private theorem splice_at_edge
    (layer : BoundedCompositionLayer) (u v x y a b : Vertex)
    (order middle : List Vertex)
    (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (horder : ShortPath layer.Adjacent u v order)
    (hedge : UsesEdge order x y)
    (hmiddle : ShortPath layer.Adjacent a b middle)
    (hdisjoint : List.Disjoint order middle)
    (hxa : layer.Adjacent x a) (hby : layer.Adjacent b y)
    (hcover : ∀ z, z ∈ layer.vertices ↔ z ∈ order ∨ z ∈ middle) :
    layer.HasSpanningPath u v := by
  rcases hedge with ⟨before, after, hforward | hbackward⟩
  · subst order
    exact ⟨_, splice_forward layer u v x y a b before middle after hu hv
      horder hmiddle hdisjoint hxa hby hcover⟩
  · subst order
    have hmiddleReverse := hmiddle.reverse
      (fun _ _ h => BoundedCompositionLayer.adjacent_symm_t2 h)
    exact ⟨_, splice_forward layer u v y x b a before middle.reverse after hu hv
      horder hmiddleReverse (by simpa using hdisjoint)
      (BoundedCompositionLayer.adjacent_symm_t2 hby)
      (BoundedCompositionLayer.adjacent_symm_t2 hxa)
      (by simpa using hcover)⟩

private theorem internal_columns_lt
    (layer : BoundedCompositionLayer) (row : Nat)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower .view012 < row)
    (hupper : row < layer.rowUpper .view012) :
    layer.columnLower .view012 row < layer.columnUpper .view012 row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [BoundedCompositionLayer.dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [BoundedCompositionLayer.dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [BoundedCompositionLayer.dimension, hcapacities]⟩
  simp [BoundedCompositionLayer.capacity, hcapacities] at ha hb hc
  simp [BoundedCompositionLayer.rowLower, BoundedCompositionLayer.rowUpper,
    BoundedCompositionLayer.columnLower, BoundedCompositionLayer.columnUpper,
    BoundedCompositionLayer.capacity, hcapacities,
    OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hlower hupper ⊢
  omega

private theorem t0_zero_eq_rowLower
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3) :
    layer.t0 0 = layer.rowLower .view012 := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  simp [BoundedCompositionLayer.t0, BoundedCompositionLayer.totalCapacity,
    BoundedCompositionLayer.rowLower, BoundedCompositionLayer.capacity,
    hcapacities, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

private theorem top_splice_oriented
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v x y : Vertex)
    (order : List Vertex) (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3) (hcoordinate : cut.coordinate = 0)
    (hcutTop : cut.cut + 2 = layer.t1 cut.coordinate)
    (hrowLower : layer.rowLower .view012 < cut.cut)
    (horder : cut.lowerLayer.SpanningPathOrder u v order)
    (hxRow : layer.coordinate x 0 = cut.cut)
    (hyRow : layer.coordinate y 0 = cut.cut)
    (hxy : layer.Adjacent x y)
    (hcolumn : layer.coordinate x 1 + 1 = layer.coordinate y 1)
    (hedge : UsesEdge order x y) :
    layer.HasSpanningPath u v := by
  let row := cut.cut + 1
  let top := cut.cut + 2
  let L := layer.columnLower .view012 row
  let U := layer.columnUpper .view012 row
  let A := layer.columnLower .view012 top
  let B := layer.columnUpper .view012 top
  let f := fun column => rowWord layer row column
  let g := fun column => rowWord layer top column
  let column := layer.coordinate x 1
  have htopEq : top = layer.rowUpper .view012 := by
    change cut.cut + 2 = min (layer.capacity 0) layer.rank
    change cut.cut + 2 = layer.t1 0
    simpa [hcoordinate] using hcutTop
  have hrowLowerRow : layer.rowLower .view012 < row := by
    dsimp [row]
    omega
  have hrowUpperRow : row < layer.rowUpper .view012 := by
    rw [← htopEq]
    dsimp [row, top]
    omega
  have hrowLowerTop : layer.rowLower .view012 ≤ top := by
    dsimp [top]
    omega
  have hrowUpperTop : top ≤ layer.rowUpper .view012 := le_of_eq htopEq
  have hLU : L < U := by
    exact internal_columns_lt layer row hpositive hdimension
      hrowLowerRow hrowUpperRow
  have hAB : A ≤ B := by
    exact columnLower_le_columnUpper_of_row_bounds layer .view012 top
      hdimension hrowLowerTop hrowUpperTop
  have hxbounds := isVertex_planar_bounds layer .view012 x hdimension hxy.1
  have hybounds := isVertex_planar_bounds layer .view012 y hdimension hxy.2.1
  have hcolumnL : L ≤ column := by
    have hstep := columnLower_step layer .view012 cut.cut
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, hxRow] at hxbounds
    dsimp [L, row, column]
    rcases hstep with hstep | hstep <;> omega
  have hcolumnU : column ≤ U := by
    have hstep := columnUpper_step layer .view012 cut.cut
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, hyRow] at hybounds
    dsimp [U, row, column]
    rcases hstep with hstep | hstep <;> omega
  have hfVertex : ∀ i, L ≤ i → i ≤ U → layer.IsVertex (f i) := by
    intro i hiL hiU
    apply rowWord_isVertex layer row i hdimension
      (le_of_lt hrowLowerRow) (le_of_lt hrowUpperRow) hiL hiU
  have hgVertex : ∀ i, A ≤ i → i ≤ B → layer.IsVertex (g i) := by
    intro i hiA hiB
    apply rowWord_isVertex layer top i hdimension hrowLowerTop hrowUpperTop
      hiA hiB
  have hfInjective : Function.Injective f := by
    intro i j hij
    have := congrArg (fun z => layer.coordinate z 1) hij
    simpa [f] using this
  have hgInjective : Function.Injective g := by
    intro i j hij
    have := congrArg (fun z => layer.coordinate z 1) hij
    simpa [g] using this
  have hfg : ∀ i j, f i ≠ g j := by
    intro i j hij
    have := congrArg (fun z => layer.coordinate z 0) hij
    simp [f, g, row, top] at this
  have hfstep : ∀ i, L ≤ i → i < U → layer.Adjacent (f i) (f (i + 1)) := by
    intro i hiL hiU
    apply adjacent_of_planar_delta layer (f i) (f (i + 1)) hdimension
      (hfVertex i hiL (by omega)) (hfVertex (i + 1) (by omega) (by omega))
    exact Or.inl ⟨by simp [f], Or.inl (by simp [f])⟩
  have hgstep : ∀ i, A ≤ i → i < B → layer.Adjacent (g i) (g (i + 1)) := by
    intro i hiA hiB
    apply adjacent_of_planar_delta layer (g i) (g (i + 1)) hdimension
      (hgVertex i hiA (by omega)) (hgVertex (i + 1) (by omega) (by omega))
    exact Or.inl ⟨by simp [g], Or.inl (by simp [g])⟩
  have hleft : layer.Adjacent (f L) (g A) := by
    have hstep := columnLower_step layer .view012 row
    apply adjacent_of_planar_delta layer (f L) (g A) hdimension
      (hfVertex L le_rfl (le_of_lt hLU)) (hgVertex A le_rfl hAB)
    apply Or.inr; apply Or.inl
    refine ⟨by simp [f, g, row, top], ?_⟩
    rcases hstep with hstep | hstep
    · exact Or.inl (by simpa [f, g, L, A, top] using hstep)
    · exact Or.inr (by simpa [f, g, L, A, top] using hstep)
  have hright : layer.Adjacent (f U) (g B) := by
    have hstep := columnUpper_step layer .view012 row
    apply adjacent_of_planar_delta layer (f U) (g B) hdimension
      (hfVertex U (le_of_lt hLU) le_rfl) (hgVertex B hAB le_rfl)
    apply Or.inr; apply Or.inl
    refine ⟨by simp [f, g, row, top], ?_⟩
    rcases hstep with hstep | hstep
    · exact Or.inl (by simpa [f, g, U, B, top] using hstep)
    · exact Or.inr (by simpa [f, g, U, B, top] using hstep)
  rcases short_two_rows
      (fun {p q} h => adjacent_symm_t2 (layer := layer)
        (first := p) (second := q) h)
      f g L U A B column
      hLU hAB hcolumnL hcolumnU hfInjective hgInjective hfg hfstep hgstep
      hleft hright with ⟨middle, hmiddle, hmiddleMem⟩
  have huParent := cut.parent_isVertex_of_lowerLayer_isVertex u horder.1
  have hvParent := cut.parent_isVertex_of_lowerLayer_isVertex v horder.2.1
  have horderParent : ShortPath layer.Adjacent u v order := by
    refine ⟨horder.2.2.1, horder.2.2.2.1, horder.2.2.2.2.1, ?_⟩
    rw [← listConsecutive_iff_isChain_t2]
    exact listConsecutive_imp_t2
      (fun h => parent_adjacent_of_lowerLayer_adjacent cut h)
      horder.2.2.2.2.2.1
  have hdisjoint : List.Disjoint order middle := by
    intro z hzOrder hzMiddle
    have hzLower : cut.lowerLayer.IsVertex z :=
      (horder.2.2.2.2.2.2 z).1 hzOrder
    have hzSide := (cut.lowerLayer_isVertex_iff z).1 hzLower
    rcases (hmiddleMem z).1 hzMiddle with
      ⟨i, _, _, hzi⟩ | ⟨i, _, _, hzi⟩
    · have hrowEq := congrArg (fun w => layer.coordinate w 0) hzi
      have hzBound : layer.coordinate z 0 ≤ cut.cut := by
        simpa [hcoordinate] using hzSide.2
      simp [f, row] at hrowEq
      omega
    · have hrowEq := congrArg (fun w => layer.coordinate w 0) hzi
      have hzBound : layer.coordinate z 0 ≤ cut.cut := by
        simpa [hcoordinate] using hzSide.2
      simp [g, top] at hrowEq
      omega
  have hcover : ∀ z, z ∈ layer.vertices ↔ z ∈ order ∨ z ∈ middle := by
    intro z
    constructor
    · intro hz
      have hbounds := isVertex_planar_bounds layer .view012 z hdimension hz
      simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hbounds
      by_cases hzLower : layer.coordinate z 0 ≤ cut.cut
      · left
        apply (horder.2.2.2.2.2.2 z).2
        exact cut.lowerLayer_isVertex_of_onLowerSide z ⟨hz, by
          simpa [hcoordinate] using hzLower⟩
      · right
        apply (hmiddleMem z).2
        have hzTop : layer.coordinate z 0 ≤ top := by
          simpa [htopEq] using hbounds.2.1
        have hzRow : layer.coordinate z 0 = row ∨
            layer.coordinate z 0 = top := by
          dsimp [row, top]
          omega
        rcases hzRow with hzRow | hzRow
        · left
          refine ⟨layer.coordinate z 1, ?_, ?_, ?_⟩
          · simpa [L, row, hzRow] using hbounds.2.2.1
          · simpa [U, row, hzRow] using hbounds.2.2.2
          · symm
            exact eq_rowWord_of_coordinates layer z row
              (layer.coordinate z 1) hdimension hz hzRow rfl
        · right
          refine ⟨layer.coordinate z 1, ?_, ?_, ?_⟩
          · simpa [A, top, hzRow] using hbounds.2.2.1
          · simpa [B, top, hzRow] using hbounds.2.2.2
          · symm
            exact eq_rowWord_of_coordinates layer z top
              (layer.coordinate z 1) hdimension hz hzRow rfl
    · rintro (hzOrder | hzMiddle)
      · have hzLower : cut.lowerLayer.IsVertex z :=
          (horder.2.2.2.2.2.2 z).1 hzOrder
        exact cut.parent_isVertex_of_lowerLayer_isVertex z hzLower
      · rcases (hmiddleMem z).1 hzMiddle with
          ⟨i, hiL, hiU, rfl⟩ | ⟨i, hiA, hiB, rfl⟩
        · exact hfVertex i hiL hiU
        · exact hgVertex i hiA hiB
  by_cases hLcolumn : L < column
  · have hxa : layer.Adjacent x (f (column - 1)) := by
      apply adjacent_of_planar_delta layer x (f (column - 1)) hdimension
        hxy.1 (hfVertex (column - 1) (by omega) (by omega))
      apply Or.inr; apply Or.inl
      exact ⟨by simp [f, row, hxRow], Or.inr (by simp [f, column]; omega)⟩
    have hby : layer.Adjacent (f column) y := by
      apply adjacent_symm_t2
      apply adjacent_of_planar_delta layer y (f column) hdimension
        hxy.2.1 (hfVertex column hcolumnL hcolumnU)
      apply Or.inr; apply Or.inl
      exact ⟨by simp [f, row, hyRow], Or.inr (by simp [f, column]; omega)⟩
    apply splice_at_edge layer u v x y (f (column - 1)) (f column)
      order middle.reverse huParent hvParent horderParent hedge
      (by simpa [hLcolumn] using
        hmiddle.reverse (fun _ _ h => adjacent_symm_t2 h))
      (by simpa using hdisjoint) hxa hby
    simpa using hcover
  · have hcolumnEq : column = L := by omega
    have hxa : layer.Adjacent x (f column) := by
      apply adjacent_of_planar_delta layer x (f column) hdimension
        hxy.1 (hfVertex column hcolumnL hcolumnU)
      apply Or.inr; apply Or.inl
      exact ⟨by simp [f, row, hxRow], Or.inl (by simp [f, column])⟩
    have hby : layer.Adjacent (f (column + 1)) y := by
      apply adjacent_symm_t2
      apply adjacent_of_planar_delta layer y (f (column + 1)) hdimension
        hxy.2.1 (hfVertex (column + 1) (by omega) (by omega))
      apply Or.inr; apply Or.inl
      exact ⟨by simp [f, row, hyRow], Or.inl (by simp [f, column]; omega)⟩
    apply splice_at_edge layer u v x y (f column) (f (column + 1))
      order middle huParent hvParent horderParent hedge
      (by simpa [hLcolumn] using hmiddle)
      hdisjoint hxa hby hcover

private theorem top_zero
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u)
    (hv : layer.IsVertex v) (hcoordinate : cut.coordinate = 0)
    (htop : TopPeel cut u v)
    (hpath : cut.lowerLayer.HasSpanningPath u v) :
    layer.HasSpanningPath u v := by
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  rcases htop with ⟨hcutTop, huTop, hvTop⟩
  have hcoordLt : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have huMinimum : layer.t0 cut.coordinate ≤
      layer.coordinate u cut.coordinate :=
    BoundedCompositionLayer.coordinateMinimum_le_coordinate_of_isVertex
      layer cut.coordinate u
      hdimension hcoordLt hu
  have ht0lt : layer.t0 cut.coordinate < cut.cut := by omega
  have hlowerData :=
    BoundedCompositionLayer.lowerLayer_positive_proper_effective_of_t0_lt_cut
      layer cut hpositive hproper hdimension ht0lt
  have hlowerThree : ProperThreeBin cut.lowerLayer :=
    ⟨hlowerData.1, hlowerData.2.1,
      cut.lowerLayer_dimension.trans hdimension⟩
  have hcutRank : cut.cut ≤ layer.rank := by
    have ht1Rank : layer.t1 cut.coordinate ≤ layer.rank := min_le_right _ _
    omega
  have hlowerT1 : cut.lowerLayer.t1 0 = cut.cut := by
    change min (cut.lowerLayer.capacity 0) cut.lowerLayer.rank = cut.cut
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact cut.lowerLayer_capacity_self
    rw [hcapacity]
    exact min_eq_left hcutRank
  have hrowLower : layer.rowLower .view012 < cut.cut := by
    rw [← t0_zero_eq_rowLower layer hdimension]
    simpa [hcoordinate] using ht0lt
  have hrowUpper : cut.cut < layer.rowUpper .view012 := by
    have : cut.cut < layer.t1 0 := by simpa [hcoordinate] using
      (show cut.cut < layer.t1 cut.coordinate by omega)
    change cut.cut < min (layer.capacity 0) layer.rank at this
    change cut.cut < min (layer.capacity 0) layer.rank
    exact this
  let lower := layer.columnLower .view012 cut.cut
  let p := rowWord layer cut.cut lower
  let q := rowWord layer cut.cut (lower + 1)
  have hlowerUpper : lower + 1 ≤ layer.columnUpper .view012 cut.cut := by
    have := internal_columns_lt layer cut.cut hpositive hdimension
      hrowLower hrowUpper
    simpa [lower] using this
  have hpParent : layer.IsVertex p := by
    apply rowWord_isVertex layer cut.cut lower hdimension
      (le_of_lt hrowLower) (le_of_lt hrowUpper)
    · simp [lower]
    · omega
  have hqParent : layer.IsVertex q := by
    apply rowWord_isVertex layer cut.cut (lower + 1) hdimension
      (le_of_lt hrowLower) (le_of_lt hrowUpper)
    · simp [lower]
    · exact hlowerUpper
  have hpLower : cut.lowerLayer.IsVertex p := by
    apply cut.lowerLayer_isVertex_of_onLowerSide
    exact ⟨hpParent, by simp [p, hcoordinate]⟩
  have hqLower : cut.lowerLayer.IsVertex q := by
    apply cut.lowerLayer_isVertex_of_onLowerSide
    exact ⟨hqParent, by simp [q, hcoordinate]⟩
  have hpqNe : p ≠ q := by
    intro heq
    have := congrArg (fun z => layer.coordinate z 1) heq
    simp [p, q] at this
  rcases hpath with ⟨order, horder⟩
  have huBelow : cut.lowerLayer.coordinate u 0 ≠ cut.lowerLayer.t1 0 := by
    rw [hlowerT1]
    change layer.coordinate u 0 ≠ cut.cut
    simpa [hcoordinate] using (show layer.coordinate u cut.coordinate ≠ cut.cut by omega)
  have hvBelow : cut.lowerLayer.coordinate v 0 ≠ cut.lowerLayer.t1 0 := by
    rw [hlowerT1]
    change layer.coordinate v 0 ≠ cut.cut
    simpa [hcoordinate] using (show layer.coordinate v cut.coordinate ≠ cut.cut by omega)
  have htwo : ∃ x y : Vertex,
      cut.lowerLayer.IsVertex x ∧ cut.lowerLayer.IsVertex y ∧ x ≠ y ∧
      cut.lowerLayer.coordinate x 0 = cut.lowerLayer.t1 0 ∧
      cut.lowerLayer.coordinate y 0 = cut.lowerLayer.t1 0 := by
    refine ⟨p, q, hpLower, hqLower, hpqNe, ?_, ?_⟩
    · rw [hlowerT1]
      change layer.coordinate p 0 = cut.cut
      simp [p]
    · rw [hlowerT1]
      change layer.coordinate q 0 = cut.cut
      simp [q]
  rcases rerouting cut.lowerLayer 0 u v order hlowerThree (by omega) htwo
      horder huBelow hvBelow with ⟨order', x, y, horder', hxRow, hyRow,
        hxy, hedge⟩
  have hxyParent := parent_adjacent_of_lowerLayer_adjacent cut hxy
  have hxRowParent : layer.coordinate x 0 = cut.cut := by
    change layer.coordinate x 0 = cut.lowerLayer.t1 0 at hxRow
    simpa [hlowerT1] using hxRow
  have hyRowParent : layer.coordinate y 0 = cut.cut := by
    change layer.coordinate y 0 = cut.lowerLayer.t1 0 at hyRow
    simpa [hlowerT1] using hyRow
  have hdelta := adjacent_planar_delta layer .view012 x y hdimension hxyParent
  simp only [OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate, hxRowParent, hyRowParent] at hdelta
  rcases hdelta with hsame | hup | hdown
  · rcases hsame.2 with hforward | hbackward
    · exact top_splice_oriented layer cut u v x y order' hpositive hdimension
        hcoordinate hcutTop hrowLower horder' hxRowParent hyRowParent
        hxyParent hforward hedge
    · exact top_splice_oriented layer cut u v y x order' hpositive hdimension
        hcoordinate hcutTop hrowLower horder' hyRowParent hxRowParent
        (adjacent_symm_t2 hxyParent) hbackward
        (by simpa [UsesEdge, or_comm] using hedge)
  · omega
  · omega

private def peelView : Nat → OrderedPlanarView
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem peelView_index (i : Nat) (hi : i < 3) :
    (peelView i).toDisplayedIndex 0 = i := by
  interval_cases i <;> rfl

private theorem peelView_from_index (i : Nat) (hi : i < 3) :
    (peelView i).fromDisplayedIndex i = 0 := by
  interval_cases i <;> rfl

private theorem t1_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).t1 index =
      layer.t1 (view.toDisplayedIndex index) := by
  simp [BoundedCompositionLayer.t1,
    capacity_permute_index layer view index hindex]

private theorem top_lift
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u)
    (hv : layer.IsVertex v) (htop : TopPeel cut u v)
    (hpath : cut.lowerLayer.HasSpanningPath u v) :
    layer.HasSpanningPath u v := by
  let view := peelView cut.coordinate
  let mapped := layer.permute view
  let mappedCut := cut.permute view hthree.2.2
  let iso := permuteGraphIso layer view hthree.2.2
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hthree.2.2]
    exact cut.coordinate_lt_dimension
  have hmappedCoordinate : mappedCut.coordinate = 0 := by
    change view.fromDisplayedIndex cut.coordinate = 0
    exact peelView_from_index cut.coordinate hcoordinate
  have hmappedThree : ProperThreeBin mapped :=
    ⟨permute_positiveCapacities layer view hthree.2.2 hthree.1,
      permute_properRank layer view hthree.2.2 hthree.2.1, by simp [mapped]⟩
  have huMapped : mapped.IsVertex (iso.map u) := iso.map_vertex u hu
  have hvMapped : mapped.IsVertex (iso.map v) := iso.map_vertex v hv
  have htopMapped : TopPeel mappedCut (iso.map u) (iso.map v) := by
    rcases htop with ⟨hcut, huTop, hvTop⟩
    refine ⟨?_, ?_, ?_⟩
    · change cut.cut + 2 = mapped.t1 mappedCut.coordinate
      rw [hmappedCoordinate, t1_permute layer view 0 (by omega),
        peelView_index cut.coordinate hcoordinate]
      exact hcut
    · change mapped.coordinate (view.permuteWord u) mappedCut.coordinate + 3 ≤
        mapped.t1 mappedCut.coordinate
      rw [hmappedCoordinate,
        coordinate_permuteWord layer view u 0 (by omega),
        t1_permute layer view 0 (by omega),
        peelView_index cut.coordinate hcoordinate]
      exact huTop
    · change mapped.coordinate (view.permuteWord v) mappedCut.coordinate + 3 ≤
        mapped.t1 mappedCut.coordinate
      rw [hmappedCoordinate,
        coordinate_permuteWord layer view v 0 (by omega),
        t1_permute layer view 0 (by omega),
        peelView_index cut.coordinate hcoordinate]
      exact hvTop
  let lowerIso := permuteGraphIso cut.lowerLayer view
    (cut.lowerLayer_dimension.trans hthree.2.2)
  have hpathMapped : mappedCut.lowerLayer.HasSpanningPath
      (iso.map u) (iso.map v) := by
    have hraw := lowerIso.hasSpanningPath u v hpath
    change mappedCut.lowerLayer.HasSpanningPath
      (view.permuteWord u) (view.permuteWord v)
    rw [← cut.permute_lowerLayer view hthree.2.2]
    change (cut.lowerLayer.permute view).HasSpanningPath
      (view.permuteWord u) (view.permuteWord v)
    exact hraw
  have hmappedPath := top_zero mapped mappedCut (iso.map u) (iso.map v)
    hmappedThree huMapped hvMapped hmappedCoordinate htopMapped hpathMapped
  have hpulled := iso.symm.hasSpanningPath (iso.map u) (iso.map v) hmappedPath
  simpa only [LayerGraphIso.symm, iso.left_inv u hu, iso.left_inv v hv] using hpulled

private def complementCut {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) : LayerCut layer.globalComplement where
  coordinate := cut.coordinate
  coordinate_lt_dimension := by simpa using cut.coordinate_lt_dimension
  cut := layer.capacity cut.coordinate - cut.cut - 1
  cut_lt_capacity := by
    change layer.capacity cut.coordinate - cut.cut - 1 <
      layer.capacity cut.coordinate
    have := cut.cut_lt_capacity
    omega

private theorem upperLayer_complement_eq_lowerLayer_complementCut
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (hdimension : layer.dimension = 3)
    (hrank : layer.rank ≤ layer.totalCapacity)
    (hcutRank : cut.cut + 1 ≤ layer.rank) :
    cut.upperLayer.globalComplement = (complementCut cut).lowerLayer := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 3 at hdimension
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcut⟩
  simp only [BoundedCompositionLayer.dimension, List.length_cons,
    List.length_nil, Nat.reduceAdd] at hcoordinate
  interval_cases coordinate
  all_goals
    simp [BoundedCompositionLayer.totalCapacity,
      BoundedCompositionLayer.capacity] at hrank hcutRank hcut
  all_goals
    simp [complementCut, LayerCut.upperLayer, LayerCut.lowerLayer,
      BoundedCompositionLayer.globalComplement,
      BoundedCompositionLayer.totalCapacity,
      BoundedCompositionLayer.capacity, replaceAt] <;> omega

private theorem complement_translateUpper
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hupper : cut.cut < layer.coordinate word cut.coordinate) :
    cut.upperLayer.complementWord (cut.translateUpper word) =
      layer.complementWord word := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcut⟩
  have hcoordinateThree : coordinate < 3 := by
    simpa [BoundedCompositionLayer.dimension, hcapacities] using hcoordinate
  interval_cases coordinate
  all_goals
    simp [BoundedCompositionLayer.capacity,
      BoundedCompositionLayer.coordinate] at hupper hcut
  all_goals
    simp [LayerCut.upperLayer, LayerCut.translateUpper, replaceAt,
      BoundedCompositionLayer.complementWord, BoundedCompositionLayer.capacity,
      BoundedCompositionLayer.coordinate, hcapacities] <;> omega

private theorem globalComplement_t1
    (layer : BoundedCompositionLayer) (i : Nat)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    layer.globalComplement.t1 i = layer.capacity i - layer.t0 i := by
  have hcapacity : layer.capacity i ≤ layer.totalCapacity :=
    BoundedCompositionLayer.getD_le_sum layer.capacities i
  change min (layer.capacity i) (layer.totalCapacity - layer.rank) =
    layer.capacity i -
      (layer.rank - (layer.totalCapacity - layer.capacity i))
  omega

private theorem bottom_lift
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u)
    (hv : layer.IsVertex v) (hbottom : BottomPeel cut u v)
    (hpath : cut.upperLayer.HasSpanningPath
      (cut.translateUpper u) (cut.translateUpper v)) :
    layer.HasSpanningPath u v := by
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  rcases hbottom with ⟨hcut, huBottom, hvBottom⟩
  let reflectedCut := complementCut cut
  let iso := complementGraphIso layer hproper.2.le
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have huRank := coordinate_le_rank_of_isVertex layer u cut.coordinate
    cut.coordinate_lt_dimension hu
  have hcutRank : cut.cut + 1 ≤ layer.rank := by omega
  have huMaximum := coordinate_le_coordinateMaximum_of_isVertex
    layer cut.coordinate u hdimension hcoordinate hu
  have hcutNextT1 : cut.cut + 1 < layer.t1 cut.coordinate := by
    rw [t1_eq_coordinateMaximum]
    omega
  have hupperData := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcutNextT1
  let upperIso := complementGraphIso cut.upperLayer hupperData.2.1.2.le
  have hlayerEq := upperLayer_complement_eq_lowerLayer_complementCut
    layer cut hdimension hproper.2.le hcutRank
  have huUpper : cut.cut < layer.coordinate u cut.coordinate := by omega
  have hvUpper : cut.cut < layer.coordinate v cut.coordinate := by omega
  have huEq := complement_translateUpper layer cut u hdimension hu huUpper
  have hvEq := complement_translateUpper layer cut v hdimension hv hvUpper
  have hpathReflected : reflectedCut.lowerLayer.HasSpanningPath
      (iso.map u) (iso.map v) := by
    have hraw := upperIso.hasSpanningPath
      (cut.translateUpper u) (cut.translateUpper v) hpath
    change reflectedCut.lowerLayer.HasSpanningPath
      (layer.complementWord u) (layer.complementWord v)
    rw [← huEq, ← hvEq, ← hlayerEq]
    exact hraw
  have hreflectedThree : ProperThreeBin layer.globalComplement :=
    ⟨globalComplement_positiveCapacities layer hpositive,
      globalComplement_properRank layer hproper, by simpa using hdimension⟩
  have huReflected : layer.globalComplement.IsVertex (iso.map u) :=
    iso.map_vertex u hu
  have hvReflected : layer.globalComplement.IsVertex (iso.map v) :=
    iso.map_vertex v hv
  have hcapacityU := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer u cut.coordinate hdimension hcoordinate hu
  have hcapacityV := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer v cut.coordinate hdimension hcoordinate hv
  have huCoordinate := coordinate_complementWord_anyDim layer u cut.coordinate
    (layer.isVertex_length u hu)
  have hvCoordinate := coordinate_complementWord_anyDim layer v cut.coordinate
    (layer.isVertex_length v hv)
  have hreflectedTop : TopPeel reflectedCut (iso.map u) (iso.map v) := by
    refine ⟨?_, ?_, ?_⟩
    · change layer.capacity cut.coordinate - cut.cut - 1 + 2 =
        layer.globalComplement.t1 cut.coordinate
      rw [globalComplement_t1 layer cut.coordinate hproper.2.le, hcut]
      omega
    · change layer.globalComplement.coordinate (layer.complementWord u)
          cut.coordinate + 3 ≤ layer.globalComplement.t1 cut.coordinate
      rw [huCoordinate,
        globalComplement_t1 layer cut.coordinate hproper.2.le]
      omega
    · change layer.globalComplement.coordinate (layer.complementWord v)
          cut.coordinate + 3 ≤ layer.globalComplement.t1 cut.coordinate
      rw [hvCoordinate,
        globalComplement_t1 layer cut.coordinate hproper.2.le]
      omega
  have hreflectedPath := top_lift layer.globalComplement reflectedCut
    (iso.map u) (iso.map v) hreflectedThree huReflected hvReflected
    hreflectedTop hpathReflected
  have hpulled := iso.symm.hasSpanningPath (iso.map u) (iso.map v)
    hreflectedPath
  simpa only [LayerGraphIso.symm, iso.left_inv u hu, iso.left_inv v hv] using hpulled

/-- Lemma 6.5(i): a path of either retained half extends across the peeled rows. -/
theorem peelLift : PeelLiftStatement := by
  intro layer cut u v hthree hu hv
  constructor
  · intro htop hpath
    exact top_lift layer cut u v hthree hu hv htop hpath
  · intro hbottom hpath
    exact bottom_lift layer cut u v hthree hu hv hbottom hpath

end PeelRoute

end BrualdiInterchange.TraversalT2
