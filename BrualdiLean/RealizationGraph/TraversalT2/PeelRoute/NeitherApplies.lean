/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.PeelBlocked

/-!
# Proposition 6.6 (irreducible pairs): when neither cutting nor peeling applies

The proof follows the four cases in the paper for the ordered coordinate gap: at least seven,
four through six, exactly three, and at most two. Every appeal to the negated step hypotheses
uses an explicit `LayerCut`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def coordinateView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem coordinateView_rowCoordinate (coordinate : Nat) (hcoordinate : coordinate < 3) :
    (coordinateView coordinate).rowCoordinate = coordinate := by
  interval_cases coordinate <;> rfl

private theorem coordinateView_rowLower
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    layer.rowLower (coordinateView coordinate) = layer.t0 coordinate := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  interval_cases coordinate <;>
    simp [coordinateView, rowLower, t0, totalCapacity, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

private theorem coordinateView_rowUpper
    (layer : BoundedCompositionLayer) (coordinate : Nat) (hcoordinate : coordinate < 3) :
    layer.rowUpper (coordinateView coordinate) = layer.t1 coordinate := by
  interval_cases coordinate <;>
    simp [coordinateView, rowUpper, t1, OrderedPlanarView.rowCoordinate]

private theorem internalRowLength_ge_two
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view < row) (hupper : row < layer.rowUpper view) :
    2 ≤ layer.rowLength view row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  simp [capacity, hcapacities] at ha hb hc
  cases view <;>
    simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
      capacity, hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hlower hupper ⊢ <;>
    split_ifs <;> omega

private def rowColumnWord
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) : Vertex :=
  let residual := layer.rank - row - column
  match view with
  | .view012 => [row, column, residual]
  | .view021 => [row, residual, column]
  | .view102 => [column, row, residual]
  | .view120 => [residual, row, column]
  | .view201 => [column, residual, row]
  | .view210 => [residual, column, row]

@[simp] private theorem coordinate_rowColumnWord_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (rowColumnWord layer view row column) view.rowCoordinate = row := by
  cases view <;> rfl

@[simp] private theorem coordinate_rowColumnWord_column
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (rowColumnWord layer view row column) view.columnCoordinate = column := by
  cases view <;> rfl

private theorem rowColumnWord_isVertex
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view)
    (hcolumnLower : layer.columnLower view row ≤ column)
    (hcolumnUpper : column ≤ layer.columnUpper view row) :
    layer.IsVertex (rowColumnWord layer view row column) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [rowColumnWord, IsVertex, vertices, boundedWords,
      rowLower, rowUpper, columnLower, columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
      at hrowLower hrowUpper hcolumnLower hcolumnUpper ⊢ <;>
    omega

private theorem exists_two_internal_coordinate_row
    (layer : BoundedCompositionLayer) (coordinate row : Nat)
    (hthree : ProperThreeBin layer) (hcoordinate : coordinate < 3)
    (hlower : layer.t0 coordinate < row) (hupper : row < layer.t1 coordinate) :
    ∃ first second : Vertex,
      layer.IsVertex first ∧ layer.IsVertex second ∧ first ≠ second ∧
      layer.coordinate first coordinate = row ∧
      layer.coordinate second coordinate = row := by
  let view := coordinateView coordinate
  have hview : view.rowCoordinate = coordinate :=
    coordinateView_rowCoordinate coordinate hcoordinate
  have hrowLower : layer.rowLower view < row := by
    rw [show layer.rowLower view = layer.t0 coordinate by
      exact coordinateView_rowLower layer coordinate hthree.2.2 hcoordinate]
    exact hlower
  have hrowUpper : row < layer.rowUpper view := by
    rw [show layer.rowUpper view = layer.t1 coordinate by
      exact coordinateView_rowUpper layer coordinate hcoordinate]
    exact hupper
  have hlength := internalRowLength_ge_two layer view row hthree.1 hthree.2.2
    hrowLower hrowUpper
  have hrowBounds : layer.rowLower view ≤ row ∧ row ≤ layer.rowUpper view :=
    ⟨le_of_lt hrowLower, le_of_lt hrowUpper⟩
  have hcolumn : layer.columnLower view row + 1 ≤ layer.columnUpper view row := by
    rw [rowLength, if_pos hrowBounds] at hlength
    omega
  let first := rowColumnWord layer view row (layer.columnLower view row)
  let second := rowColumnWord layer view row (layer.columnLower view row + 1)
  have hfirst : layer.IsVertex first := rowColumnWord_isVertex layer view row
    (layer.columnLower view row) hthree.2.2 (le_of_lt hrowLower)
    (le_of_lt hrowUpper) le_rfl (by omega)
  have hsecond : layer.IsVertex second := rowColumnWord_isVertex layer view row
    (layer.columnLower view row + 1) hthree.2.2 (le_of_lt hrowLower)
    (le_of_lt hrowUpper) (by omega) hcolumn
  have hne : first ≠ second := by
    intro hequal
    have := congrArg (fun word => layer.coordinate word view.columnCoordinate) hequal
    simp [first, second] at this
  refine ⟨first, second, hfirst, hsecond, hne, ?_, ?_⟩
  · rw [← hview]
    exact coordinate_rowColumnWord_row layer view row _
  · rw [← hview]
    exact coordinate_rowColumnWord_row layer view row _

private theorem upperExceptionalExtent
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (coordinate : Nat)
    (hthree : ProperThreeBin layer) (hcoordinate : coordinate < 3)
    (hcutCoordinate : cut.coordinate = coordinate) (hproperCut : ProperCut cut)
    (hhas : HasExceptionalPair cut.upperLayer) :
    layer.t1 coordinate ≤ cut.cut + 4 := by
  subst coordinate
  have hthreeUpper : ProperThreeBin cut.upperLayer :=
    ⟨upperLayer_positiveCapacities layer cut hthree.1 hproperCut.2,
      upperLayer_properRank layer cut hthree.2.1 hproperCut.2,
      cut.upperLayer_dimension.trans hthree.2.2⟩
  have hshape := exceptionalShape cut.upperLayer hthreeUpper hhas cut.coordinate hcoordinate
  have hcutLower := hproperCut.1
  have hcutUpper := hproperCut.2
  have hupperRank : cut.upperLayer.rank = layer.rank - cut.cut - 1 := rfl
  have ht0Upper : cut.upperLayer.t0 cut.coordinate = 0 := by
    rw [BoundedCompositionLayer.t0, cut.upperLayer_totalCapacity,
      cut.upperLayer_capacity_self, hupperRank]
    simp only [BoundedCompositionLayer.t0] at hcutLower
    omega
  have ht1Upper : cut.upperLayer.t1 cut.coordinate =
      layer.t1 cut.coordinate - cut.cut - 1 := by
    rw [BoundedCompositionLayer.t1, cut.upperLayer_capacity_self]
    change min (layer.capacity cut.coordinate - cut.cut - 1)
      (layer.rank - cut.cut - 1) = layer.t1 cut.coordinate - cut.cut - 1
    rw [BoundedCompositionLayer.t1]
    simp only [min_def]
    split_ifs <;> omega
  have hnotFour : cut.upperLayer.t1 cut.coordinate ≠
      cut.upperLayer.t0 cut.coordinate + 4 := by
    intro hfour
    obtain ⟨first, second, hfirst, hsecond, hne, hfirstRow, hsecondRow⟩ :=
      exists_two_internal_coordinate_row layer cut.coordinate (cut.cut + 1) hthree
        hcoordinate (by omega) hcutUpper
    have hfirstUpper : cut.upperLayer.IsVertex (cut.translateUpper first) :=
      cut.upperLayer_isVertex_translateUpper first ⟨hfirst, by omega⟩
    have hsecondUpper : cut.upperLayer.IsVertex (cut.translateUpper second) :=
      cut.upperLayer_isVertex_translateUpper second ⟨hsecond, by omega⟩
    have hfirstZero : cut.upperLayer.coordinate (cut.translateUpper first) cut.coordinate =
        cut.upperLayer.t0 cut.coordinate := by
      change layer.coordinate (cut.translateUpper first) cut.coordinate =
        cut.upperLayer.t0 cut.coordinate
      rw [cut.translateUpper_coordinate_self first
          (layer.isVertex_length first hfirst),
        hfirstRow, ht0Upper]
      omega
    have hsecondZero : cut.upperLayer.coordinate (cut.translateUpper second) cut.coordinate =
        cut.upperLayer.t0 cut.coordinate := by
      change layer.coordinate (cut.translateUpper second) cut.coordinate =
        cut.upperLayer.t0 cut.coordinate
      rw [cut.translateUpper_coordinate_self second
          (layer.isVertex_length second hsecond),
        hsecondRow, ht0Upper]
      omega
    have hequal := hshape.2 hfour (cut.translateUpper first)
      (cut.translateUpper second) hfirstUpper hsecondUpper
      (Or.inl ⟨hfirstZero, hsecondZero⟩)
    have hlifted := congrArg cut.liftUpper hequal
    rw [cut.liftUpper_translateUpper first (layer.isVertex_length first hfirst) (by omega),
      cut.liftUpper_translateUpper second (layer.isVertex_length second hsecond)
        (by omega)] at hlifted
    exact hne hlifted
  rw [ht0Upper] at hshape hnotFour
  omega

private theorem topRange_of_noPeel
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hne : u ≠ v) (hnotBad : ¬ layer.BadStar u v)
    (hnoPeel : ¬ PeelStepAvailable layer u v) (htop : TopPeel cut u v) :
    layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6 := by
  have hbadHalf : cut.lowerLayer.BadStar u v := by
    by_contra hnotHalf
    exact hnoPeel ⟨cut, Or.inl ⟨htop, hnotHalf⟩⟩
  exact ((peelBlocked layer cut u v hthree hu hv hne hnotBad).1 htop hbadHalf).2

private theorem bottomRange_of_noPeel
    (layer : BoundedCompositionLayer) (cut : LayerCut layer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hne : u ≠ v) (hnotBad : ¬ layer.BadStar u v)
    (hnoPeel : ¬ PeelStepAvailable layer u v) (hbottom : BottomPeel cut u v) :
    layer.t1 cut.coordinate ≤ layer.t0 cut.coordinate + 6 := by
  have hbadHalf :
      cut.upperLayer.BadStar (cut.translateUpper u) (cut.translateUpper v) := by
    by_contra hnotHalf
    exact hnoPeel ⟨cut, Or.inr ⟨hbottom, hnotHalf⟩⟩
  exact ((peelBlocked layer cut u v hthree hu hv hne hnotBad).2
    hbottom hbadHalf).2

private theorem orderedRange
    (layer : BoundedCompositionLayer) (u v : Vertex)
    (hthree : ProperThreeBin layer) (hu : layer.IsVertex u) (hv : layer.IsVertex v)
    (hne : u ≠ v) (hnotBad : ¬ layer.BadStar u v)
    (hnoCut : ¬ CutStepAvailable layer u v)
    (hnoPeel : ¬ PeelStepAvailable layer u v) (i : Nat) (hi : i < 3)
    (horder : layer.coordinate u i ≤ layer.coordinate v i) :
    layer.t1 i ≤ layer.t0 i + 6 := by
  let x := layer.coordinate u i
  let y := layer.coordinate v i
  have hdimension : layer.dimension = 3 := hthree.2.2
  have hiDimension : i < layer.dimension := by omega
  have hxLower : layer.t0 i ≤ x := by
    rw [t0_eq_coordinateMinimum]
    exact coordinateMinimum_le_coordinate_of_isVertex layer i u hdimension hi hu
  have hyUpper : y ≤ layer.t1 i := by
    rw [t1_eq_coordinateMaximum]
    exact coordinate_le_coordinateMaximum_of_isVertex layer i v hdimension hi hv
  have hyCapacity : y ≤ layer.capacity i :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer v i hdimension hi hv
  have ht1Capacity : layer.t1 i ≤ layer.capacity i := by
    simp [BoundedCompositionLayer.t1]
  have hxy : x ≤ y := horder
  -- Paper case Δ ≥ 7: use Lemma 6.3(i) at c = x + 3.
  by_cases hseven : x + 7 ≤ y
  · let cut : LayerCut layer :=
      { coordinate := i
        coordinate_lt_dimension := hiDimension
        cut := x + 3
        cut_lt_capacity := by omega }
    apply False.elim
    apply hnoCut
    refine ⟨cut, Or.inl ?_⟩
    simp [DistantCase, cut, x]
    omega
  -- Paper case 4 ≤ Δ ≤ 6: clauses (ii) and (iii) force both extrema nearby.
  by_cases hfour : x + 4 ≤ y
  · have hxAtBottom : x = layer.t0 i := by
      by_contra hxNe
      have hxInside : layer.t0 i < x := by omega
      let cut : LayerCut layer :=
        { coordinate := i
          coordinate_lt_dimension := hiDimension
          cut := x
          cut_lt_capacity := by omega }
      exfalso
      apply hnoCut
      refine ⟨cut, Or.inl ?_⟩
      simp [DistantCase, cut, x, hxInside]
      omega
    have hyAtTop : y = layer.t1 i := by
      by_contra hyNe
      have hyInside : y < layer.t1 i := by omega
      let cut : LayerCut layer :=
        { coordinate := i
          coordinate_lt_dimension := hiDimension
          cut := y - 1
          cut_lt_capacity := by omega }
      exfalso
      apply hnoCut
      refine ⟨cut, Or.inl ?_⟩
      simp [DistantCase, cut, y, hyInside]
      omega
    omega
  -- Paper case Δ = 3.
  by_cases hthreeGap : x + 3 ≤ y
  · have hgap : y = x + 3 := by omega
    by_cases hxAtBottom : x = layer.t0 i
    · by_cases htopGap : y + 3 ≤ layer.t1 i
      · let cut : LayerCut layer :=
          { coordinate := i
            coordinate_lt_dimension := hiDimension
            cut := layer.t1 i - 2
            cut_lt_capacity := by omega }
        have htop : TopPeel cut u v := by
          simp [TopPeel, cut]
          omega
        exact topRange_of_noPeel layer cut u v hthree hu hv hne hnotBad hnoPeel htop
      · omega
    · have hxInside : layer.t0 i < x := by omega
      let middle : LayerCut layer :=
        { coordinate := i
          coordinate_lt_dimension := hiDimension
          cut := x
          cut_lt_capacity := by omega }
      have hproperMiddle : ProperCut middle := by
        simp [ProperCut, middle, x]
        omega
      have hhas : HasExceptionalPair middle.upperLayer := by
        by_contra hnotHas
        apply hnoCut
        refine ⟨middle, Or.inl ?_⟩
        simp [DistantCase, middle, x, hxInside, hnotHas]
        omega
      have ht1Near : layer.t1 i ≤ x + 4 := by
        exact upperExceptionalExtent layer middle i hthree hi rfl hproperMiddle hhas
      by_cases hbottomGap : layer.t0 i + 3 ≤ x
      · let cut : LayerCut layer :=
          { coordinate := i
            coordinate_lt_dimension := hiDimension
            cut := layer.t0 i + 1
            cut_lt_capacity := by omega }
        have hbottom : BottomPeel cut u v := by
          simp [BottomPeel, cut]
          omega
        exact bottomRange_of_noPeel layer cut u v hthree hu hv hne hnotBad
          hnoPeel hbottom
      · omega
  -- Paper case Δ ≤ 2: if either terminal is far from an end, peel that end.
  · by_cases hbottomGap : layer.t0 i + 3 ≤ x
    · let cut : LayerCut layer :=
        { coordinate := i
          coordinate_lt_dimension := hiDimension
          cut := layer.t0 i + 1
          cut_lt_capacity := by omega }
      have hbottom : BottomPeel cut u v := by
        simp [BottomPeel, cut]
        omega
      exact bottomRange_of_noPeel layer cut u v hthree hu hv hne hnotBad
        hnoPeel hbottom
    · by_cases htopGap : y + 3 ≤ layer.t1 i
      · let cut : LayerCut layer :=
          { coordinate := i
            coordinate_lt_dimension := hiDimension
            cut := layer.t1 i - 2
            cut_lt_capacity := by omega }
        have htop : TopPeel cut u v := by
          simp [TopPeel, cut]
          omega
        exact topRange_of_noPeel layer cut u v hthree hu hv hne hnotBad hnoPeel htop
      · omega

private theorem cutStepAvailable_symm
    (layer : BoundedCompositionLayer) (u v : Vertex) :
    CutStepAvailable layer u v ↔ CutStepAvailable layer v u := by
  constructor <;>
    rintro ⟨cut, hcase⟩ <;>
    exact ⟨cut, hcase.elim Or.inr Or.inl⟩

private theorem peelStepAvailable_symm
    (layer : BoundedCompositionLayer) (u v : Vertex) :
    PeelStepAvailable layer u v ↔ PeelStepAvailable layer v u := by
  constructor
  · rintro ⟨cut, htop | hbottom⟩
    · refine ⟨cut, Or.inl ⟨⟨htop.1.1, htop.1.2.2, htop.1.2.1⟩, ?_⟩⟩
      intro hbad
      exact htop.2 (badStar_symm cut.lowerLayer v u hbad)
    · refine ⟨cut, Or.inr ⟨⟨hbottom.1.1, hbottom.1.2.2, hbottom.1.2.1⟩, ?_⟩⟩
      intro hbad
      exact hbottom.2 (badStar_symm cut.upperLayer
        (cut.translateUpper v) (cut.translateUpper u) hbad)
  · rintro ⟨cut, htop | hbottom⟩
    · refine ⟨cut, Or.inl ⟨⟨htop.1.1, htop.1.2.2, htop.1.2.1⟩, ?_⟩⟩
      intro hbad
      exact htop.2 (badStar_symm cut.lowerLayer u v hbad)
    · refine ⟨cut, Or.inr ⟨⟨hbottom.1.1, hbottom.1.2.2, hbottom.1.2.1⟩, ?_⟩⟩
      intro hbad
      exact hbottom.2 (badStar_symm cut.upperLayer
        (cut.translateUpper u) (cut.translateUpper v) hbad)

/-- Proposition 6.6: if neither a distant cut nor a peel applies, every coordinate range is at
most six. -/
theorem neitherApplies : NeitherAppliesStatement := by
  intro layer u v hthree hu hv hne hnotBad hnoCut hnoPeel i hi
  by_cases horder : layer.coordinate u i ≤ layer.coordinate v i
  · exact orderedRange layer u v hthree hu hv hne hnotBad hnoCut hnoPeel i hi horder
  · have hnotBadSwap : ¬ layer.BadStar v u := by
      intro hbad
      exact hnotBad (badStar_symm layer v u hbad)
    have hnoCutSwap : ¬ CutStepAvailable layer v u := by
      intro hcut
      exact hnoCut ((cutStepAvailable_symm layer u v).2 hcut)
    have hnoPeelSwap : ¬ PeelStepAvailable layer v u := by
      intro hpeel
      exact hnoPeel ((peelStepAvailable_symm layer u v).2 hpeel)
    exact orderedRange layer v u hthree hv hu hne.symm hnotBadSwap hnoCutSwap
      hnoPeelSwap i hi (by omega)

end PeelRoute

end BrualdiInterchange.TraversalT2
