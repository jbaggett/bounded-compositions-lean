/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarTrim
import Mathlib.Tactic

/-! # Traversal T2: planar obstruction transport

This module transports the two concrete constituents of `BadStar` across the
remaining planar symmetries: displayed-coordinate permutations and global
complement.  The coordinate-trimming transport is in `PlanarTrim`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace OrderedPlanarView

/-- The view on permuted coordinates which reads a prescribed original view. -/
private def rebase (outer original : OrderedPlanarView) : OrderedPlanarView :=
  match outer.fromDisplayedIndex original.rowCoordinate,
      outer.fromDisplayedIndex original.columnCoordinate with
  | 0, 1 => .view012
  | 0, 2 => .view021
  | 1, 0 => .view102
  | 1, 2 => .view120
  | 2, 0 => .view201
  | 2, 1 => .view210
  | _, _ => .view012

private theorem permuteWord_rebase (outer original : OrderedPlanarView)
    (word : List Nat) :
    (outer.rebase original).permuteWord (outer.permuteWord word) =
      original.permuteWord word := by
  cases outer <;> cases original <;> rfl

end OrderedPlanarView

namespace BoundedCompositionLayer

private theorem permute_rebase (layer : BoundedCompositionLayer)
    (outer original : OrderedPlanarView) :
    (layer.permute outer).permute (outer.rebase original) =
      layer.permute original := by
  cases outer <;> cases original <;> rfl

private theorem coordinate_permuteWord_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView)
    (word : Vertex) :
    (layer.permute outer).coordinate (outer.permuteWord word)
        (outer.rebase original).rowCoordinate =
      layer.coordinate word original.rowCoordinate := by
  cases outer <;> cases original <;> rfl

private theorem rowLower_permute_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView) :
    (layer.permute outer).rowLower (outer.rebase original) =
      layer.rowLower original := by
  rw [← permute_rowLower_view012 (layer.permute outer) (outer.rebase original),
    permute_rebase layer outer original,
    permute_rowLower_view012 layer original]

private theorem rowUpper_permute_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView) :
    (layer.permute outer).rowUpper (outer.rebase original) =
      layer.rowUpper original := by
  rw [← permute_rowUpper_view012 (layer.permute outer) (outer.rebase original),
    permute_rebase layer outer original,
    permute_rowUpper_view012 layer original]

private theorem rowLength_permute_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView)
    (row : Nat) :
    (layer.permute outer).rowLength (outer.rebase original) row =
      layer.rowLength original row := by
  rw [← permute_rowLength_view012 (layer.permute outer)
      (outer.rebase original) row,
    permute_rebase layer outer original,
    permute_rowLength_view012 layer original row]

private theorem rowProfile_permute_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView) :
    (layer.permute outer).rowProfile (outer.rebase original) =
      layer.rowProfile original := by
  rw [← permute_rowProfile_view012 (layer.permute outer) (outer.rebase original),
    permute_rebase layer outer original,
    permute_rowProfile_view012 layer original]

private theorem rowPosition_permuteWord_rebase
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView)
    (word : Vertex) :
    (layer.permute outer).rowPosition (outer.rebase original)
        (outer.permuteWord word) =
      layer.rowPosition original word := by
  rw [← permute_rowPosition_view012 (layer.permute outer)
      (outer.rebase original) (outer.permuteWord word),
    permute_rebase layer outer original,
    outer.permuteWord_rebase original word,
    permute_rowPosition_view012 layer original word]

private theorem permuteWord_ne_iff
    (layer : BoundedCompositionLayer) (outer : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    outer.permuteWord left ≠ outer.permuteWord right ↔ left ≠ right := by
  constructor
  · intro hne hequal
    exact hne (congrArg outer.permuteWord hequal)
  · intro hne hequal
    apply hne
    have := congrArg outer.restoreWord hequal
    simpa [outer.restoreWord_permuteWord left
        ((layer.isVertex_length left hleft).trans hdimension),
      outer.restoreWord_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] using this

private theorem matchesBadStarLiteralRow_permuteWord_rebase_iff
    (layer : BoundedCompositionLayer) (outer original : OrderedPlanarView)
    (left right : Vertex) (literal : BadStarLiteralRow) :
    (layer.permute outer).MatchesBadStarLiteralRow
        (outer.permuteWord left) (outer.permuteWord right)
        (outer.rebase original) literal ↔
      layer.MatchesBadStarLiteralRow left right original literal := by
  simp only [MatchesBadStarLiteralRow,
    rowProfile_permute_rebase layer outer original,
    rowPosition_permuteWord_rebase layer outer original left,
    rowPosition_permuteWord_rebase layer outer original right]

private theorem corridor_permuteWord
    (layer : BoundedCompositionLayer) (outer : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hcorridor : layer.Corridor left right) :
    (layer.permute outer).Corridor
      (outer.permuteWord left) (outer.permuteWord right) := by
  rcases hcorridor with
    ⟨_, hleft, hright, hne, original, _, hrow, hlower, hupper,
      hlength, hvertices⟩
  let targetView := outer.rebase original
  have hleftLength : left.length = 3 :=
    (layer.isVertex_length left hleft).trans hdimension
  have hrightLength : right.length = 3 :=
    (layer.isVertex_length right hright).trans hdimension
  refine ⟨permute_dimension layer outer,
    isVertex_permuteWord layer outer left hdimension hleft,
    isVertex_permuteWord layer outer right hdimension hright,
    (permuteWord_ne_iff layer outer left right hdimension hleft hright).2 hne,
    targetView, mem_orderedPlanarViews targetView, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [targetView, coordinate_permuteWord_rebase] using hrow
  · simpa [targetView, coordinate_permuteWord_rebase,
      rowLower_permute_rebase] using hlower
  · simpa [targetView, coordinate_permuteWord_rebase,
      rowUpper_permute_rebase] using hupper
  · simpa [targetView, coordinate_permuteWord_rebase,
      rowLength_permute_rebase] using hlength
  · intro vertex
    constructor
    · intro hmember
      have hmemberData := (mem_rowVertices_iff (layer.permute outer) targetView
        ((layer.permute outer).coordinate (outer.permuteWord left)
          targetView.rowCoordinate) vertex).mp hmember
      let source := outer.restoreWord vertex
      have hsource : layer.IsVertex source :=
        isVertex_restoreWord layer outer vertex hdimension hmemberData.1
      have hvertexLength : vertex.length = 3 := by
        simpa using (layer.permute outer).isVertex_length vertex hmemberData.1
      have hinverse : outer.permuteWord source = vertex := by
        exact outer.permuteWord_restoreWord vertex hvertexLength
      have hsourceRow :
          layer.coordinate source original.rowCoordinate =
            layer.coordinate left original.rowCoordinate := by
        rw [← coordinate_permuteWord_rebase layer outer original source,
          ← coordinate_permuteWord_rebase layer outer original left,
          hinverse]
        simpa [targetView] using hmemberData.2
      have hsourceMember : source ∈ layer.rowVertices original
          (layer.coordinate left original.rowCoordinate) := by
        exact (mem_rowVertices_iff layer original
          (layer.coordinate left original.rowCoordinate) source).2
          ⟨hsource, hsourceRow⟩
      rcases (hvertices source).mp hsourceMember with hsourceEq | hsourceEq
      · left
        rw [← hinverse, hsourceEq]
      · right
        rw [← hinverse, hsourceEq]
    · intro hequal
      rcases hequal with rfl | rfl
      · exact (mem_rowVertices_iff (layer.permute outer) targetView
          ((layer.permute outer).coordinate (outer.permuteWord left)
            targetView.rowCoordinate) (outer.permuteWord left)).2
          ⟨isVertex_permuteWord layer outer left hdimension hleft, rfl⟩
      · exact (mem_rowVertices_iff (layer.permute outer) targetView
          ((layer.permute outer).coordinate (outer.permuteWord left)
            targetView.rowCoordinate) (outer.permuteWord right)).2
          ⟨isVertex_permuteWord layer outer right hdimension hright, by
            simpa [targetView, coordinate_permuteWord_rebase] using hrow.symm⟩

/-- A displayed-coordinate permutation preserves the corridor obstruction. -/
theorem corridor_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).Corridor
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.Corridor left right := by
  constructor
  · intro hcorridor
    have hback := corridor_permuteWord (layer.permute view) view.inverse
      (view.permuteWord left) (view.permuteWord right) (by simp) hcorridor
    rw [permute_inverse layer view hdimension,
      view.permuteWord_inverse_permuteWord left
        ((layer.isVertex_length left hleft).trans hdimension),
      view.permuteWord_inverse_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] at hback
    exact hback
  · exact corridor_permuteWord layer view left right hdimension

private theorem smallFactorStar_permuteWord
    (layer : BoundedCompositionLayer) (outer : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hstar : layer.SmallFactorStar left right) :
    (layer.permute outer).SmallFactorStar
      (outer.permuteWord left) (outer.permuteWord right) := by
  rcases hstar with
    ⟨_, hleft, hright, hne, hadjacent, original, _, literal, hliteral, hmatch⟩
  let targetView := outer.rebase original
  refine ⟨permute_dimension layer outer,
    isVertex_permuteWord layer outer left hdimension hleft,
    isVertex_permuteWord layer outer right hdimension hright,
    (permuteWord_ne_iff layer outer left right hdimension hleft hright).2 hne,
    ?_, targetView, mem_orderedPlanarViews targetView, literal, hliteral, ?_⟩
  · exact fun htarget => hadjacent
      ((adjacent_permuteWord_iff layer outer left right hdimension
        ((layer.isVertex_length left hleft).trans hdimension)
        ((layer.isVertex_length right hright).trans hdimension)).1 htarget)
  · exact (matchesBadStarLiteralRow_permuteWord_rebase_iff layer outer original
      left right literal).2 hmatch

/-- A displayed-coordinate permutation preserves the small-factor obstruction. -/
theorem smallFactorStar_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).SmallFactorStar
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.SmallFactorStar left right := by
  constructor
  · intro hstar
    have hback := smallFactorStar_permuteWord (layer.permute view) view.inverse
      (view.permuteWord left) (view.permuteWord right) (by simp) hstar
    rw [permute_inverse layer view hdimension,
      view.permuteWord_inverse_permuteWord left
        ((layer.isVertex_length left hleft).trans hdimension),
      view.permuteWord_inverse_permuteWord right
        ((layer.isVertex_length right hright).trans hdimension)] at hback
    exact hback
  · exact smallFactorStar_permuteWord layer view left right hdimension

/-- `BadStar` is invariant under every displayed-coordinate permutation. -/
theorem badStar_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).BadStar
        (view.permuteWord left) (view.permuteWord right) ↔
      layer.BadStar left right := by
  simp only [BadStar,
    corridor_permuteWord_iff layer view left right hdimension hleft hright,
    smallFactorStar_permuteWord_iff layer view left right hdimension hleft hright]

private theorem rowLower_globalComplement
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    layer.globalComplement.rowLower view =
      layer.capacity view.rowCoordinate - layer.rowUpper view := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [globalComplement, rowLower, rowUpper, totalCapacity, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

private theorem rowUpper_globalComplement
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) :
    layer.globalComplement.rowUpper view =
      layer.capacity view.rowCoordinate - layer.rowLower view := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [globalComplement, rowLower, rowUpper, totalCapacity, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

private theorem rowLength_globalComplement
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view ≤ row)
    (hupper : row ≤ layer.rowUpper view) :
    layer.globalComplement.rowLength view
        (layer.capacity view.rowCoordinate - row) =
      layer.rowLength view row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [globalComplement, rowLength, rowLower, rowUpper, columnLower,
      columnUpper, totalCapacity, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hlower hupper ⊢ <;>
    split_ifs <;>
    omega

/-- Global complement reverses every row profile. -/
theorem rowProfile_globalComplement_reverse
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    layer.globalComplement.rowProfile view =
      (layer.rowProfile view).reverse := by
  have hlowerUpper : layer.rowLower view ≤ layer.rowUpper view := by
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
    cases view <;>
      simp [rowLower, rowUpper, totalCapacity, capacity, hcapacities,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hrank ⊢ <;>
      omega
  apply List.ext_getElem
  · simp only [rowProfile, rowValues, List.length_map, List.length_range,
      List.length_reverse, rowLower_globalComplement layer view hdimension,
      rowUpper_globalComplement layer view hdimension]
    have hrowUpperCapacity :
        layer.rowUpper view ≤ layer.capacity view.rowCoordinate := by
      simp [rowUpper]
    have hrowLowerCapacity :
        layer.rowLower view ≤ layer.capacity view.rowCoordinate :=
      hlowerUpper.trans hrowUpperCapacity
    omega
  · intro offset htarget hsource
    simp only [rowProfile, rowValues, List.length_map, List.length_range,
        rowLower_globalComplement layer view hdimension,
        rowUpper_globalComplement layer view hdimension] at htarget
    have hrowUpperCapacity :
        layer.rowUpper view ≤ layer.capacity view.rowCoordinate := by
      simp [rowUpper]
    have hoffset : offset ≤ layer.rowUpper view - layer.rowLower view := by
      omega
    have hrowBounds :
        layer.rowLower view ≤ layer.rowUpper view - offset ∧
          layer.rowUpper view - offset ≤ layer.rowUpper view := by
      omega
    rw [List.getElem_reverse]
    simp only [rowProfile, rowValues, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range]
    rw [rowLower_globalComplement layer view hdimension]
    have htargetRow :
        layer.capacity view.rowCoordinate - layer.rowUpper view + offset =
          layer.capacity view.rowCoordinate -
            (layer.rowUpper view - offset) := by
      omega
    have hsourceRow :
        layer.rowLower view +
            (layer.rowUpper view + 1 - layer.rowLower view - 1 - offset) =
          layer.rowUpper view - offset := by
      omega
    rw [htargetRow, hsourceRow,
      rowLength_globalComplement layer view (layer.rowUpper view - offset)
        hdimension hrowBounds.1 hrowBounds.2]

private theorem rowPosition_ext {first second : RowPosition}
    (hrow : first.row = second.row)
    (hcolumn : first.column = second.column) : first = second := by
  cases first
  cases second
  simp_all

private theorem rowPosition_complementWord_eq_complementPosition
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) :
    layer.globalComplement.rowPosition view (layer.complementWord word) =
      complementPosition (layer.rowProfile view) (layer.rowPosition view word) := by
  apply rowPosition_ext
  · obtain ⟨hrowLower, hrowUpper, _⟩ :=
      isVertex_planar_bounds layer view word hdimension hword
    simp only [rowPosition_complementWord_row layer view word hdimension hword,
      complementPosition, rowProfile, rowValues, List.length_map,
      List.length_range]
    omega
  · simp only [rowPosition_complementWord_column layer view word hdimension hword,
      complementPosition,
      rowProfile_getD_rowPosition layer view word hdimension hword]

private theorem complementWord_ne_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.complementWord left ≠ layer.complementWord right ↔ left ≠ right := by
  constructor
  · intro hne hequal
    exact hne (congrArg layer.complementWord hequal)
  · intro hne hequal
    apply hne
    have := congrArg layer.globalComplement.complementWord hequal
    simpa [complementWord_complementWord layer left hdimension hleft,
      complementWord_complementWord layer right hdimension hright] using this

private theorem rank_le_totalCapacity_of_isVertex_dimension_three
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.rank ≤ layer.totalCapacity := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [totalCapacity, hcapacities]
  omega

private theorem corridor_complementWord
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hcorridor : layer.Corridor left right) :
    layer.globalComplement.Corridor
      (layer.complementWord left) (layer.complementWord right) := by
  rcases hcorridor with
    ⟨_, hleft, hright, hne, view, hview, hrow, hlower, hupper,
      hlength, hvertices⟩
  have hleftLength : left.length = 3 :=
    (layer.isVertex_length left hleft).trans hdimension
  have hrightLength : right.length = 3 :=
    (layer.isVertex_length right hright).trans hdimension
  have hrank : layer.rank ≤ layer.totalCapacity :=
    rank_le_totalCapacity_of_isVertex_dimension_three layer left hdimension hleft
  have hleftCapacity :
      layer.coordinate left view.rowCoordinate ≤
        layer.capacity view.rowCoordinate :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer left
      view.rowCoordinate hdimension (by cases view <;> simp [OrderedPlanarView.rowCoordinate])
      hleft
  have hrightCapacity :
      layer.coordinate right view.rowCoordinate ≤
        layer.capacity view.rowCoordinate :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer right
      view.rowCoordinate hdimension (by cases view <;> simp [OrderedPlanarView.rowCoordinate])
      hright
  have hrowUpperCapacity :
      layer.rowUpper view ≤ layer.capacity view.rowCoordinate := by
    simp [rowUpper]
  refine ⟨by simpa using hdimension,
    isVertex_complementWord layer left hdimension hleft,
    isVertex_complementWord layer right hdimension hright,
    (complementWord_ne_iff layer left right hdimension hleft hright).2 hne,
    view, hview, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coordinate_complementWord layer left view.rowCoordinate hdimension
        hleftLength (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
      coordinate_complementWord layer right view.rowCoordinate hdimension
        hrightLength (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
      hrow]
  · rw [coordinate_complementWord layer left view.rowCoordinate hdimension
        hleftLength (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
      rowLower_globalComplement layer view hdimension]
    omega
  · rw [coordinate_complementWord layer left view.rowCoordinate hdimension
        hleftLength (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
      rowUpper_globalComplement layer view hdimension]
    omega
  · rw [coordinate_complementWord layer left view.rowCoordinate hdimension
        hleftLength (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
      rowLength_globalComplement layer view
        (layer.coordinate left view.rowCoordinate) hdimension
        (Nat.le_of_lt hlower) (Nat.le_of_lt hupper)]
    exact hlength
  · intro vertex
    constructor
    · intro hmember
      have hmemberData := (mem_rowVertices_iff layer.globalComplement view
        (layer.globalComplement.coordinate (layer.complementWord left)
          view.rowCoordinate) vertex).mp hmember
      let source := layer.globalComplement.complementWord vertex
      have hsource : layer.IsVertex source := by
        have hsourceTarget := isVertex_complementWord layer.globalComplement vertex
          (by simpa using hdimension) hmemberData.1
        rw [globalComplement_globalComplement layer hrank] at hsourceTarget
        exact hsourceTarget
      have hvertexLength : vertex.length = 3 := by
        calc
          vertex.length = layer.globalComplement.dimension :=
            layer.globalComplement.isVertex_length vertex hmemberData.1
          _ = layer.dimension := globalComplement_dimension layer
          _ = 3 := hdimension
      have hsourceLength : source.length = 3 :=
        (layer.isVertex_length source hsource).trans hdimension
      have hinverse : layer.complementWord source = vertex := by
        have hinverseTarget := complementWord_complementWord layer.globalComplement
          vertex (by simpa using hdimension) hmemberData.1
        change layer.complementWord (layer.complementWord vertex) = vertex at hinverseTarget
        exact hinverseTarget
      have hsourceCapacity :
          layer.coordinate source view.rowCoordinate ≤
            layer.capacity view.rowCoordinate :=
        coordinate_le_capacity_of_isVertex_of_dimension_three layer source
          view.rowCoordinate hdimension
          (by cases view <;> simp [OrderedPlanarView.rowCoordinate]) hsource
      have hvertexCoordinate := coordinate_complementWord layer source
        view.rowCoordinate hdimension hsourceLength
        (by cases view <;> simp [OrderedPlanarView.rowCoordinate])
      rw [hinverse] at hvertexCoordinate
      have hleftCoordinate := coordinate_complementWord layer left
        view.rowCoordinate hdimension hleftLength
        (by cases view <;> simp [OrderedPlanarView.rowCoordinate])
      have hsourceRow :
          layer.coordinate source view.rowCoordinate =
            layer.coordinate left view.rowCoordinate := by
        omega
      have hsourceMember : source ∈ layer.rowVertices view
          (layer.coordinate left view.rowCoordinate) :=
        (mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) source).2
          ⟨hsource, hsourceRow⟩
      rcases (hvertices source).mp hsourceMember with hsourceEq | hsourceEq
      · left
        rw [← hinverse, hsourceEq]
      · right
        rw [← hinverse, hsourceEq]
    · intro hequal
      rcases hequal with rfl | rfl
      · exact (mem_rowVertices_iff layer.globalComplement view
          (layer.globalComplement.coordinate (layer.complementWord left)
            view.rowCoordinate) (layer.complementWord left)).2
          ⟨isVertex_complementWord layer left hdimension hleft, rfl⟩
      · exact (mem_rowVertices_iff layer.globalComplement view
          (layer.globalComplement.coordinate (layer.complementWord left)
            view.rowCoordinate) (layer.complementWord right)).2
          ⟨isVertex_complementWord layer right hdimension hright, by
            rw [coordinate_complementWord layer left view.rowCoordinate hdimension
                hleftLength
                (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
              coordinate_complementWord layer right view.rowCoordinate hdimension
                hrightLength
                (by cases view <;> simp [OrderedPlanarView.rowCoordinate]),
              hrow]⟩

/-- Global complement preserves the corridor obstruction. -/
theorem corridor_complementWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.globalComplement.Corridor
        (layer.complementWord left) (layer.complementWord right) ↔
      layer.Corridor left right := by
  constructor
  · intro hcorridor
    have hrank : layer.rank ≤ layer.totalCapacity :=
      rank_le_totalCapacity_of_isVertex_dimension_three layer left hdimension hleft
    have hback := corridor_complementWord layer.globalComplement
      (layer.complementWord left) (layer.complementWord right)
      (by simpa using hdimension) hcorridor
    rw [globalComplement_globalComplement layer hrank,
      complementWord_complementWord layer left hdimension hleft,
      complementWord_complementWord layer right hdimension hright] at hback
    exact hback
  · exact corridor_complementWord layer left right hdimension

private theorem exists_matchesBadStarLiteralRow_complementWord
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (literal : BadStarLiteralRow)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hliteral : literal ∈ badStarLiteralRows)
    (hmatch : layer.MatchesBadStarLiteralRow left right view literal) :
    ∃ partner : BadStarLiteralRow,
      partner ∈ badStarLiteralRows ∧
      layer.globalComplement.MatchesBadStarLiteralRow
        (layer.complementWord left) (layer.complementWord right) view partner := by
  obtain ⟨partner, hpartnerMem, hpartner⟩ :=
    badStarLiteralRows_complement_closed literal hliteral
  rcases hpartner with
    ⟨_, _, hpartnerProfile, hpartnerPositions⟩
  rcases hmatch with ⟨hprofile, hpositions⟩
  have hrank : layer.rank ≤ layer.totalCapacity :=
    rank_le_totalCapacity_of_isVertex_dimension_three layer left hdimension hleft
  have hleftPosition := rowPosition_complementWord_eq_complementPosition
    layer view left hdimension hleft
  have hrightPosition := rowPosition_complementWord_eq_complementPosition
    layer view right hdimension hright
  rw [hprofile] at hleftPosition hrightPosition
  refine ⟨partner, hpartnerMem, ?_, ?_⟩
  · rw [rowProfile_globalComplement_reverse layer view hdimension hrank,
      hprofile]
    exact hpartnerProfile.symm
  · rcases hpositions with ⟨hleftFirst, hrightSecond⟩ |
      ⟨hleftSecond, hrightFirst⟩ <;>
      rcases hpartnerPositions with ⟨hpartnerFirst, hpartnerSecond⟩ |
        ⟨hpartnerFirst, hpartnerSecond⟩
    · rw [hleftFirst] at hleftPosition
      rw [hrightSecond] at hrightPosition
      exact Or.inl ⟨hleftPosition.trans hpartnerFirst.symm,
        hrightPosition.trans hpartnerSecond.symm⟩
    · rw [hleftFirst] at hleftPosition
      rw [hrightSecond] at hrightPosition
      exact Or.inr ⟨hleftPosition.trans hpartnerSecond.symm,
        hrightPosition.trans hpartnerFirst.symm⟩
    · rw [hleftSecond] at hleftPosition
      rw [hrightFirst] at hrightPosition
      exact Or.inr ⟨hleftPosition.trans hpartnerSecond.symm,
        hrightPosition.trans hpartnerFirst.symm⟩
    · rw [hleftSecond] at hleftPosition
      rw [hrightFirst] at hrightPosition
      exact Or.inl ⟨hleftPosition.trans hpartnerFirst.symm,
        hrightPosition.trans hpartnerSecond.symm⟩

private theorem smallFactorStar_complementWord
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hstar : layer.SmallFactorStar left right) :
    layer.globalComplement.SmallFactorStar
      (layer.complementWord left) (layer.complementWord right) := by
  rcases hstar with
    ⟨_, hleft, hright, hne, hadjacent, view, hview, literal, hliteral, hmatch⟩
  obtain ⟨partner, hpartner, hpartnerMatch⟩ :=
    exists_matchesBadStarLiteralRow_complementWord layer view left right literal
      hdimension hleft hright hliteral hmatch
  have hrank : layer.rank ≤ layer.totalCapacity :=
    rank_le_totalCapacity_of_isVertex_dimension_three layer left hdimension hleft
  refine ⟨by simpa using hdimension,
    isVertex_complementWord layer left hdimension hleft,
    isVertex_complementWord layer right hdimension hright,
    (complementWord_ne_iff layer left right hdimension hleft hright).2 hne,
    ?_, view, hview, partner, hpartner, hpartnerMatch⟩
  · intro htarget
    exact hadjacent ((adjacent_complementWord_iff layer left right hdimension
      hleft hright hrank).1 htarget)

/-- Global complement preserves the small-factor obstruction. -/
theorem smallFactorStar_complementWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.globalComplement.SmallFactorStar
        (layer.complementWord left) (layer.complementWord right) ↔
      layer.SmallFactorStar left right := by
  constructor
  · intro hstar
    have hrank : layer.rank ≤ layer.totalCapacity :=
      rank_le_totalCapacity_of_isVertex_dimension_three layer left hdimension hleft
    have hback := smallFactorStar_complementWord layer.globalComplement
      (layer.complementWord left) (layer.complementWord right)
      (by simpa using hdimension) hstar
    rw [globalComplement_globalComplement layer hrank,
      complementWord_complementWord layer left hdimension hleft,
      complementWord_complementWord layer right hdimension hright] at hback
    exact hback
  · exact smallFactorStar_complementWord layer left right hdimension

/-- `BadStar` is invariant under global complement. -/
theorem badStar_complementWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.globalComplement.BadStar
        (layer.complementWord left) (layer.complementWord right) ↔
      layer.BadStar left right := by
  simp only [BadStar,
    corridor_complementWord_iff layer left right hdimension hleft hright,
    smallFactorStar_complementWord_iff layer left right hdimension hleft hright]

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
