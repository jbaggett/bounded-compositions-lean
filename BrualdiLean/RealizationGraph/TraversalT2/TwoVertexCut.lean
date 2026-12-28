/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.DimensionThreeDecidable
import BrualdiLean.RealizationGraph.TraversalT2.ShortEndpointTheorem

/-! # Traversal T2: corridor pairs and two-vertex cuts -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- One step of a walk that never visits `left` or `right`. -/
def AvoidingStep (layer : BoundedCompositionLayer) (left right x y : Vertex) : Prop :=
  layer.IsVertex x ∧ layer.IsVertex y ∧ layer.Adjacent x y ∧
    x ≠ left ∧ x ≠ right ∧ y ≠ left ∧ y ≠ right

/-- Deleting `left` and `right` disconnects the layer. -/
def TwoVertexCut (layer : BoundedCompositionLayer) (left right : Vertex) : Prop :=
  ∃ x y : Vertex,
    layer.IsVertex x ∧ layer.IsVertex y ∧
    x ≠ left ∧ x ≠ right ∧ y ≠ left ∧ y ≠ right ∧
    ¬ Relation.ReflTransGen (layer.AvoidingStep left right) x y

private theorem corridor_implies_twoVertexCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hcorridor : layer.Corridor left right) :
    layer.TwoVertexCut left right := by
  rcases hcorridor with
    ⟨hcorridorDimension, _hleftVertex, _hrightVertex, _hcorridorDistinct,
      view, _hview, hsameRow, hinternalLower, hinternalUpper,
      _hrowLength, hcompleteRow⟩
  let cut := layer.coordinate left view.rowCoordinate
  have hrowIndex : view.rowCoordinate < layer.dimension := by
    rw [hcorridorDimension]
    cases view <;> decide
  obtain ⟨below, hbelowVertex, hbelowRow⟩ :=
    exists_vertex_at_planar_row layer view (cut - 1)
      hcorridorDimension
      (by simpa [cut] using (show layer.rowLower view ≤ cut - 1 by omega))
      (by simpa [cut] using (show cut - 1 ≤ layer.rowUpper view by omega))
  obtain ⟨above, haboveVertex, haboveRow⟩ :=
    exists_vertex_at_planar_row layer view (cut + 1)
      hcorridorDimension
      (by simpa [cut] using (show layer.rowLower view ≤ cut + 1 by omega))
      (by simpa [cut] using (show cut + 1 ≤ layer.rowUpper view by omega))
  have hbelow : layer.coordinate below view.rowCoordinate < cut := by
    rw [hbelowRow]
    dsimp [cut] at hinternalLower ⊢
    omega
  have habove : cut < layer.coordinate above view.rowCoordinate := by
    rw [haboveRow]
    omega
  have hbelowLeft : below ≠ left := by
    intro heq
    subst below
    simp [cut] at hbelow
  have hbelowRight : below ≠ right := by
    intro heq
    subst below
    rw [← hsameRow] at hbelow
    simp [cut] at hbelow
  have haboveLeft : above ≠ left := by
    intro heq
    subst above
    simp [cut] at habove
  have haboveRight : above ≠ right := by
    intro heq
    subst above
    rw [← hsameRow] at habove
    simp [cut] at habove
  refine ⟨below, above, hbelowVertex, haboveVertex,
    hbelowLeft, hbelowRight, haboveLeft, haboveRight, ?_⟩
  intro hwalk
  have hstaysBelow :
      ∀ {current : Vertex},
        Relation.ReflTransGen (layer.AvoidingStep left right) below current →
          layer.coordinate current view.rowCoordinate < cut := by
    intro current hreach
    induction hreach with
    | refl => exact hbelow
    | tail hreach hstep ih =>
        rename_i previous next
        rcases hstep with
          ⟨_currentVertex, hnextVertex, hadjacent,
            _hcurrentLeft, _hcurrentRight, hnextLeft, hnextRight⟩
        have hnextNotCut :
            layer.coordinate next view.rowCoordinate ≠ cut := by
          intro hnextCut
          have hnextRow :
              next ∈ layer.rowVertices view
                (layer.coordinate left view.rowCoordinate) := by
            simp only [rowVertices, List.mem_filter, decide_eq_true_eq]
            exact ⟨hnextVertex, by simpa [cut] using hnextCut⟩
          rcases (hcompleteRow next).mp hnextRow with hnextEq | hnextEq
          · exact hnextLeft hnextEq
          · exact hnextRight hnextEq
        have hbounds := adjacent_coordinate_bounds layer previous next hadjacent
          view.rowCoordinate hrowIndex
        omega
  exact (not_lt_of_ge (le_of_lt habove)) (hstaysBelow hwalk)

private theorem listConsecutive_iff_isChain {α : Type} (relation : α → α → Prop)
    (items : List α) :
    ListConsecutive relation items ↔ items.IsChain relation := by
  induction items with
  | nil => simp [ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [ListConsecutive]
      | cons second rest =>
          simp only [ListConsecutive, List.isChain_cons_cons, ih]

private theorem reflTransGen_of_mem_isChain
    {α : Type} {relation : α → α → Prop}
    (hsymmetric : ∀ {first second}, relation first second → relation second first) :
    ∀ (items : List α) {first second : α},
      items.IsChain relation → first ∈ items → second ∈ items →
        Relation.ReflTransGen relation first second := by
  intro items
  induction items with
  | nil =>
      intro first second _ hfirst
      simp at hfirst
  | cons head tail ih =>
      cases tail with
      | nil =>
          intro first second _ hfirst hsecond
          simp only [List.mem_singleton] at hfirst hsecond
          subst first
          subst second
          exact Relation.ReflTransGen.refl
      | cons next rest =>
          intro first second hchain hfirst hsecond
          have hheadNext : relation head next := hchain.rel_head
          have htailChain : (next :: rest).IsChain relation := hchain.tail
          rcases List.mem_cons.mp hfirst with rfl | hfirstTail
          · rcases List.mem_cons.mp hsecond with rfl | hsecondTail
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.head hheadNext
                (ih htailChain (by simp) hsecondTail)
          · rcases List.mem_cons.mp hsecond with rfl | hsecondTail
            · exact Relation.ReflTransGen.tail
                (ih htailChain hfirstTail (by simp)) (hsymmetric hheadNext)
            · exact ih htailChain hfirstTail hsecondTail

private theorem avoidingStep_symmetric
    (layer : BoundedCompositionLayer) (left right first second : Vertex)
    (hstep : layer.AvoidingStep left right first second) :
    layer.AvoidingStep left right second first := by
  rcases hstep with
    ⟨hfirstVertex, hsecondVertex, ⟨_, _, htransfer⟩,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight⟩
  exact ⟨hsecondVertex, hfirstVertex,
    ⟨hsecondVertex, hfirstVertex, htransfer.symm⟩,
    hsecondLeft, hsecondRight, hfirstLeft, hfirstRight⟩

private theorem spanningPath_avoiding_connected
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpath : layer.HasSpanningPath left right)
    (first second : Vertex)
    (hfirstVertex : layer.IsVertex first) (hsecondVertex : layer.IsVertex second)
    (hfirstLeft : first ≠ left) (hfirstRight : first ≠ right)
    (hsecondLeft : second ≠ left) (hsecondRight : second ≠ right) :
    Relation.ReflTransGen (layer.AvoidingStep left right) first second := by
  obtain ⟨order, _hleftVertex, _hrightVertex, hhead, hlast,
    hnodup, hconsecutive, hcover⟩ := hpath
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hhead
  have htailNonempty : tail ≠ [] := by
    intro htail
    subst tail
    simp at hlast
    exact hfirstLeft (by
      have hfirstMem : first ∈ [left] := (hcover first).mpr hfirstVertex
      simpa using hfirstMem)
  obtain ⟨tailHead, tailRest, htailShape⟩ :=
    List.exists_cons_of_ne_nil htailNonempty
  have hlastTail : tail.getLast? = some right := by
    simpa only [htailShape, List.getLast?_cons_cons] using hlast
  have hfirstOrder : first ∈ left :: tail := (hcover first).mpr hfirstVertex
  have hsecondOrder : second ∈ left :: tail := (hcover second).mpr hsecondVertex
  have hfirstTail : first ∈ tail :=
    (List.mem_cons.mp hfirstOrder).resolve_left hfirstLeft
  have hsecondTail : second ∈ tail :=
    (List.mem_cons.mp hsecondOrder).resolve_left hsecondLeft
  have hfirstInterior : first ∈ tail.dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast? hfirstTail (by
      rw [hlastTail]
      simpa using hfirstRight)
  have hsecondInterior : second ∈ tail.dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast? hsecondTail (by
      rw [hlastTail]
      simpa using hsecondRight)
  have hlastValue : tail.getLast htailNonempty = right := by
    have hlastSome := List.getLast?_eq_getLast_of_ne_nil htailNonempty
    rw [hlastTail] at hlastSome
    exact Option.some.inj hlastSome.symm
  have htailDecomposition : tail.dropLast ++ [right] = tail := by
    rw [← hlastValue]
    exact List.dropLast_append_getLast htailNonempty
  have hrightNotInterior : right ∉ tail.dropLast := by
    intro hrightInterior
    have hdecompositionNodup : (tail.dropLast ++ [right]).Nodup := by
      rw [htailDecomposition]
      exact hnodup.tail
    exact (List.nodup_append.mp hdecompositionNodup).2.2
      right hrightInterior right (by simp) rfl
  have hleftNotTail : left ∉ tail := (List.nodup_cons.mp hnodup).1
  have hadjacentChain : tail.dropLast |>.IsChain layer.Adjacent :=
    ((listConsecutive_iff_isChain layer.Adjacent (left :: tail)).mp
      hconsecutive).tail.dropLast
  have havoidingChain :
      tail.dropLast |>.IsChain (layer.AvoidingStep left right) :=
    hadjacentChain.imp_of_mem_imp (by
      intro current next hcurrentInterior hnextInterior hadjacent
      have hcurrentTail : current ∈ tail :=
        List.mem_of_mem_dropLast hcurrentInterior
      have hnextTail : next ∈ tail :=
        List.mem_of_mem_dropLast hnextInterior
      have hcurrentVertex : layer.IsVertex current :=
        (hcover current).mp (List.mem_cons_of_mem left hcurrentTail)
      have hnextVertex : layer.IsVertex next :=
        (hcover next).mp (List.mem_cons_of_mem left hnextTail)
      exact ⟨hcurrentVertex, hnextVertex, hadjacent,
        fun h => hleftNotTail (h ▸ hcurrentTail),
        fun h => hrightNotInterior (h ▸ hcurrentInterior),
        fun h => hleftNotTail (h ▸ hnextTail),
        fun h => hrightNotInterior (h ▸ hnextInterior)⟩)
  exact reflTransGen_of_mem_isChain
    (fun {first second} => avoidingStep_symmetric layer left right first second)
    tail.dropLast havoidingChain hfirstInterior hsecondInterior

private theorem unitTransfer_of_coordinate_data
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (gain loss : Nat)
    (hgain : gain < layer.dimension) (hloss : loss < layer.dimension)
    (hne : gain ≠ loss)
    (hgainCoordinate :
      layer.coordinate target gain = layer.coordinate source gain + 1)
    (hlossCoordinate :
      layer.coordinate source loss = layer.coordinate target loss + 1)
    (hother : ∀ current, current < layer.dimension →
      current = gain ∨ current = loss ∨
        layer.coordinate source current = layer.coordinate target current) :
    layer.UnitTransfer source target := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨gain, List.mem_range.mpr hgain, loss, List.mem_range.mpr hloss,
    ⟨⟨hne, hgainCoordinate⟩, hlossCoordinate⟩,
    fun current hcurrent => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      simpa only [or_assoc] using
        hother current (List.mem_range.mp hcurrent)⟩

private theorem adjacent_of_planar_delta
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hdelta :
      (layer.coordinate source view.rowCoordinate =
          layer.coordinate target view.rowCoordinate ∧
        (layer.coordinate source view.columnCoordinate + 1 =
            layer.coordinate target view.columnCoordinate ∨
          layer.coordinate target view.columnCoordinate + 1 =
            layer.coordinate source view.columnCoordinate)) ∨
      (layer.coordinate source view.rowCoordinate + 1 =
          layer.coordinate target view.rowCoordinate ∧
        (layer.coordinate target view.columnCoordinate =
            layer.coordinate source view.columnCoordinate ∨
          layer.coordinate target view.columnCoordinate + 1 =
            layer.coordinate source view.columnCoordinate)) ∨
      (layer.coordinate target view.rowCoordinate + 1 =
          layer.coordinate source view.rowCoordinate ∧
        (layer.coordinate source view.columnCoordinate =
            layer.coordinate target view.columnCoordinate ∨
          layer.coordinate source view.columnCoordinate + 1 =
            layer.coordinate target view.columnCoordinate))) :
    layer.Adjacent source target := by
  refine ⟨hsource, htarget, ?_⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer source a b c hcapacities).mp
      hsource with ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, rfl, hsum₁⟩
  rcases (isVertex_iff_of_three_capacities layer target a b c hcapacities).mp
      htarget with ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, rfl, hsum₂⟩
  rcases hdelta with hsame | hup | hdown
  · rcases hsame with ⟨hrow, hcolumn | hcolumn⟩
    · left
      refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] view.columnCoordinate view.residualCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hcolumn.symm
      · cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow ⊢ <;>
          omega
    · right
      refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] view.columnCoordinate view.residualCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hcolumn.symm
      · cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow ⊢ <;>
          omega
  · left
    rcases hup with ⟨hrow, hcolumn | hcolumn⟩
    · refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] view.rowCoordinate view.residualCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hrow.symm
      · cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hcolumn ⊢ <;>
          omega
    · refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] view.rowCoordinate view.columnCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hrow.symm
      · exact hcolumn.symm
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega
  · right
    rcases hdown with ⟨hrow, hcolumn | hcolumn⟩
    · refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] view.rowCoordinate view.residualCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hrow.symm
      · cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hcolumn ⊢ <;>
          omega
    · refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] view.rowCoordinate view.columnCoordinate
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hdimension]; cases view <;> decide
      · rw [hdimension]; cases view <;> decide
      · cases view <;> decide
      · exact hrow.symm
      · exact hcolumn.symm
      · intro current hcurrent
        rw [hdimension] at hcurrent
        interval_cases current <;> cases view <;>
          simp [coordinate, OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate] at hrow hcolumn hsum₁ hsum₂ ⊢ <;>
          omega

private theorem planar_delta_of_positionAdjacent
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hshear : HasPositionShear layer view shear)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hposition : PositionAdjacent shear (layer.rowPosition view source)
      (layer.rowPosition view target)) :
    (layer.coordinate source view.rowCoordinate =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate source view.rowCoordinate + 1 =
        layer.coordinate target view.rowCoordinate ∧
      (layer.coordinate target view.columnCoordinate =
          layer.coordinate source view.columnCoordinate ∨
        layer.coordinate target view.columnCoordinate + 1 =
          layer.coordinate source view.columnCoordinate)) ∨
    (layer.coordinate target view.rowCoordinate + 1 =
        layer.coordinate source view.rowCoordinate ∧
      (layer.coordinate source view.columnCoordinate =
          layer.coordinate target view.columnCoordinate ∨
        layer.coordinate source view.columnCoordinate + 1 =
          layer.coordinate target view.columnCoordinate)) := by
  obtain ⟨hsourceRowLower, hsourceRowUpper,
      hsourceColumnLower, _hsourceColumnUpper⟩ :=
    isVertex_planar_bounds layer view source hdimension hsource
  obtain ⟨htargetRowLower, htargetRowUpper,
      htargetColumnLower, _htargetColumnUpper⟩ :=
    isVertex_planar_bounds layer view target hdimension htarget
  have hsourceRowRestore :
      layer.rowLower view +
          (layer.coordinate source view.rowCoordinate - layer.rowLower view) =
        layer.coordinate source view.rowCoordinate :=
    Nat.add_sub_of_le hsourceRowLower
  have htargetRowRestore :
      layer.rowLower view +
          (layer.coordinate target view.rowCoordinate - layer.rowLower view) =
        layer.coordinate target view.rowCoordinate :=
    Nat.add_sub_of_le htargetRowLower
  have hsourceColumnRestore :
      layer.columnLower view (layer.coordinate source view.rowCoordinate) +
          (layer.coordinate source view.columnCoordinate -
            layer.columnLower view (layer.coordinate source view.rowCoordinate)) =
        layer.coordinate source view.columnCoordinate :=
    Nat.add_sub_of_le hsourceColumnLower
  have htargetColumnRestore :
      layer.columnLower view (layer.coordinate target view.rowCoordinate) +
          (layer.coordinate target view.columnCoordinate -
            layer.columnLower view (layer.coordinate target view.rowCoordinate)) =
        layer.coordinate target view.columnCoordinate :=
    Nat.add_sub_of_le htargetColumnLower
  cases shear with
  | stable =>
      simp only [HasPositionShear] at hshear
      rcases hposition with hsame | hup | hdown
      · left
        simp only [rowPosition] at hsame
        have hrow : layer.coordinate source view.rowCoordinate =
            layer.coordinate target view.rowCoordinate := by omega
        rw [hrow] at hsame hsourceColumnRestore
        exact ⟨hrow, by omega⟩
      · right; left
        simp only [rowPosition] at hup
        have hrow : layer.coordinate source view.rowCoordinate + 1 =
            layer.coordinate target view.rowCoordinate := by omega
        have hstep := hshear (layer.coordinate source view.rowCoordinate)
          hsourceRowLower (by omega)
        rw [hrow] at hstep
        exact ⟨hrow, by omega⟩
      · right; right
        simp only [rowPosition] at hdown
        have hrow : layer.coordinate target view.rowCoordinate + 1 =
            layer.coordinate source view.rowCoordinate := by omega
        have hstep := hshear (layer.coordinate target view.rowCoordinate)
          htargetRowLower (by omega)
        rw [hrow] at hstep
        exact ⟨hrow, by omega⟩
  | descending =>
      simp only [HasPositionShear] at hshear
      rcases hposition with hsame | hup | hdown
      · left
        simp only [rowPosition] at hsame
        have hrow : layer.coordinate source view.rowCoordinate =
            layer.coordinate target view.rowCoordinate := by omega
        rw [hrow] at hsame hsourceColumnRestore
        exact ⟨hrow, by omega⟩
      · right; left
        simp only [rowPosition] at hup
        have hrow : layer.coordinate source view.rowCoordinate + 1 =
            layer.coordinate target view.rowCoordinate := by omega
        have hstep := hshear (layer.coordinate source view.rowCoordinate)
          hsourceRowLower (by omega)
        rw [hrow] at hstep
        exact ⟨hrow, by omega⟩
      · right; right
        simp only [rowPosition] at hdown
        have hrow : layer.coordinate target view.rowCoordinate + 1 =
            layer.coordinate source view.rowCoordinate := by omega
        have hstep := hshear (layer.coordinate target view.rowCoordinate)
          htargetRowLower (by omega)
        rw [hrow] at hstep
        exact ⟨hrow, by omega⟩

private theorem adjacent_of_positionAdjacent
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (shear : PositionShear) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hshear : HasPositionShear layer view shear)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hposition : PositionAdjacent shear (layer.rowPosition view source)
      (layer.rowPosition view target)) :
    layer.Adjacent source target :=
  adjacent_of_planar_delta layer view source target hdimension hsource htarget
    (planar_delta_of_positionAdjacent layer view shear source target hdimension
      hshear hsource htarget hposition)

private def LiteralAllowsShear
    (orientation : LiteralOrientation) (shear : PositionShear) : Prop :=
  match orientation, shear with
  | .original, .stable => True
  | .reversed, .descending => True
  | .palindromic, _ => True
  | _, _ => False

/-- A closed walk covering every normalized vertex other than the rooted pair.
The four palindromic rows use the only shear in which their rooted pair is
nonadjacent. -/
private def smallFactorConnector
    (literal : BadStarLiteralRow) (shear : PositionShear) : List RowPosition :=
  match badStarLiteralRows.idxOf literal, shear with
  | 0, .stable => [⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩]
  | 1, .stable => [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩]
  | 2, .stable => [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩]
  | 3, .descending => [⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩]
  | 4, .descending => [⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩]
  | 5, .descending => [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩]
  | 6, .descending =>
      [⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨2, 1⟩,
        ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨0, 0⟩]
  | 7, .stable =>
      [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩,
        ⟨2, 2⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 8, .stable =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨1, 2⟩,
        ⟨1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 9, .descending =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩,
        ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 10, .stable =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩,
        ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 11, .descending =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩,
        ⟨2, 3⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 12, .stable =>
      [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 2⟩, ⟨0, 3⟩,
        ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 13, .stable =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 3⟩, ⟨1, 2⟩,
        ⟨2, 1⟩, ⟨3, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 14, .stable =>
      [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩,
        ⟨2, 1⟩, ⟨3, 0⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩]
  | 15, .descending =>
      [⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 0⟩,
        ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨3, 3⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩]
  | 16, .descending =>
      [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩,
        ⟨3, 2⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 17, .descending =>
      [⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨3, 0⟩, ⟨3, 1⟩,
        ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 2⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | _, _ => []

set_option maxHeartbeats 800000 in
-- The finite normalization below checks all 18 literal rows in both shears.
private theorem smallFactorConnector_spec
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (shear : PositionShear)
    (hallowed : LiteralAllowsShear literal.orientation shear)
    (hnotAdjacent : ¬ PositionAdjacent shear literal.first literal.second) :
    ListConsecutive (PositionAdjacent shear)
        (smallFactorConnector literal shear) ∧
      (∀ position : RowPosition,
        position ∈ smallFactorConnector literal shear →
          position ∈ profileVertices literal.profile ∧
          position ≠ literal.first ∧ position ≠ literal.second) ∧
      ∀ position : RowPosition,
        position ∈ profileVertices literal.profile →
        position ≠ literal.first → position ≠ literal.second →
        position ∈ smallFactorConnector literal shear := by
  fin_cases hliteral <;> cases shear <;>
    simp_all [LiteralAllowsShear, smallFactorConnector, badStarLiteralRows,
      profileVertices, PositionAdjacent, ListConsecutive] <;>
    rintro position row hrow column hcolumn rfl <;>
    interval_cases row <;> simp at hcolumn <;>
    (try interval_cases column) <;> simp_all [RowPosition.mk.injEq]

private theorem smallFactorStar_not_twoVertexCut_of_shear
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hnotAdjacent : ¬ layer.Adjacent left right)
    (view : OrderedPlanarView) (literal : BadStarLiteralRow)
    (hliteral : literal ∈ badStarLiteralRows)
    (hprofile : layer.rowProfile view = literal.profile)
    (hpositions :
      (layer.rowPosition view left = literal.first ∧
        layer.rowPosition view right = literal.second) ∨
      (layer.rowPosition view left = literal.second ∧
        layer.rowPosition view right = literal.first))
    (shear : PositionShear) (hshear : HasPositionShear layer view shear)
    (hallowed : LiteralAllowsShear literal.orientation shear) :
    ¬ layer.TwoVertexCut left right := by
  classical
  have hnotPositionAdjacent :
      ¬ PositionAdjacent shear literal.first literal.second := by
    intro hadjacent
    apply hnotAdjacent
    rcases hpositions with hpositions | hpositions
    · apply adjacent_of_positionAdjacent layer view shear left right
        hdimension hshear hleft hright
      simpa only [hpositions.1, hpositions.2] using hadjacent
    · apply adjacent_symm_t2
      apply adjacent_of_positionAdjacent layer view shear right left
        hdimension hshear hright hleft
      simpa only [hpositions.1, hpositions.2] using hadjacent
  obtain ⟨hconnectorChain, hconnectorInside, hconnectorCovers⟩ :=
    smallFactorConnector_spec literal hliteral shear hallowed
      hnotPositionAdjacent
  let lift : RowPosition → Vertex := fun position ↦
    if hposition : position ∈ profileVertices (layer.rowProfile view) then
      Classical.choose
        (layer.exists_vertex_at_rowPosition view position hdimension hposition)
    else
      left
  have lift_spec (position : RowPosition)
      (hposition : position ∈ profileVertices (layer.rowProfile view)) :
      layer.IsVertex (lift position) ∧
        layer.rowPosition view (lift position) = position := by
    simp only [lift, dif_pos hposition]
    exact Classical.choose_spec
      (layer.exists_vertex_at_rowPosition view position hdimension hposition)
  have connector_inside_layer (position : RowPosition)
      (hposition : position ∈ smallFactorConnector literal shear) :
      position ∈ profileVertices (layer.rowProfile view) := by
    rw [hprofile]
    exact (hconnectorInside position hposition).1
  have lift_avoids_endpoints (position : RowPosition)
      (hposition : position ∈ smallFactorConnector literal shear) :
      lift position ≠ left ∧ lift position ≠ right := by
    have hlift := lift_spec position (connector_inside_layer position hposition)
    have hpositionAvoids := (hconnectorInside position hposition).2
    constructor
    · intro hequal
      have hequalPosition : position = layer.rowPosition view left :=
        hlift.2.symm.trans (congrArg (layer.rowPosition view) hequal)
      rcases hpositions with hpositions | hpositions
      · exact hpositionAvoids.1 (hequalPosition.trans hpositions.1)
      · exact hpositionAvoids.2 (hequalPosition.trans hpositions.1)
    · intro hequal
      have hequalPosition : position = layer.rowPosition view right :=
        hlift.2.symm.trans (congrArg (layer.rowPosition view) hequal)
      rcases hpositions with hpositions | hpositions
      · exact hpositionAvoids.2 (hequalPosition.trans hpositions.2)
      · exact hpositionAvoids.1 (hequalPosition.trans hpositions.2)
  have connector_chain :
      (smallFactorConnector literal shear).IsChain
        (fun first second ↦
          layer.AvoidingStep left right (lift first) (lift second)) := by
    apply ((listConsecutive_iff_isChain (PositionAdjacent shear)
      (smallFactorConnector literal shear)).mp hconnectorChain).imp_of_mem_imp
    intro first second hfirst hsecond hadjacent
    have hfirstSpec := lift_spec first (connector_inside_layer first hfirst)
    have hsecondSpec := lift_spec second (connector_inside_layer second hsecond)
    have hfirstAvoids := lift_avoids_endpoints first hfirst
    have hsecondAvoids := lift_avoids_endpoints second hsecond
    exact ⟨hfirstSpec.1, hsecondSpec.1,
      adjacent_of_positionAdjacent layer view shear (lift first) (lift second)
        hdimension hshear hfirstSpec.1 hsecondSpec.1
        (by simpa only [hfirstSpec.2, hsecondSpec.2] using hadjacent),
      hfirstAvoids.1, hfirstAvoids.2,
      hsecondAvoids.1, hsecondAvoids.2⟩
  have lifted_connector_chain :
      (smallFactorConnector literal shear |>.map lift).IsChain
        (layer.AvoidingStep left right) :=
    (List.isChain_map lift).2 connector_chain
  intro hcut
  rcases hcut with
    ⟨first, second, hfirst, hsecond,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
  have position_avoids (word : Vertex) (hword : layer.IsVertex word)
      (hwordLeft : word ≠ left) (hwordRight : word ≠ right) :
      layer.rowPosition view word ≠ literal.first ∧
        layer.rowPosition view word ≠ literal.second := by
    rcases hpositions with hpositions | hpositions
    · constructor
      · intro hequal
        exact hwordLeft (layer.rowPosition_injective_on_vertices view word left
          hdimension hword hleft (hequal.trans hpositions.1.symm))
      · intro hequal
        exact hwordRight (layer.rowPosition_injective_on_vertices view word right
          hdimension hword hright (hequal.trans hpositions.2.symm))
    · constructor
      · intro hequal
        exact hwordRight (layer.rowPosition_injective_on_vertices view word right
          hdimension hword hright (hequal.trans hpositions.2.symm))
      · intro hequal
        exact hwordLeft (layer.rowPosition_injective_on_vertices view word left
          hdimension hword hleft (hequal.trans hpositions.1.symm))
  have hfirstProfile :
      layer.rowPosition view first ∈ profileVertices literal.profile := by
    rw [← hprofile]
    exact layer.rowPosition_mem_profileVertices view first hdimension hfirst
  have hsecondProfile :
      layer.rowPosition view second ∈ profileVertices literal.profile := by
    rw [← hprofile]
    exact layer.rowPosition_mem_profileVertices view second hdimension hsecond
  have hfirstAvoids := position_avoids first hfirst hfirstLeft hfirstRight
  have hsecondAvoids := position_avoids second hsecond hsecondLeft hsecondRight
  have hfirstConnector :
      layer.rowPosition view first ∈ smallFactorConnector literal shear :=
    hconnectorCovers _ hfirstProfile hfirstAvoids.1 hfirstAvoids.2
  have hsecondConnector :
      layer.rowPosition view second ∈ smallFactorConnector literal shear :=
    hconnectorCovers _ hsecondProfile hsecondAvoids.1 hsecondAvoids.2
  have hfirstLiftSpec := lift_spec (layer.rowPosition view first)
    (layer.rowPosition_mem_profileVertices view first hdimension hfirst)
  have hsecondLiftSpec := lift_spec (layer.rowPosition view second)
    (layer.rowPosition_mem_profileVertices view second hdimension hsecond)
  have hfirstLift : lift (layer.rowPosition view first) = first :=
    layer.rowPosition_injective_on_vertices view _ _ hdimension
      hfirstLiftSpec.1 hfirst hfirstLiftSpec.2
  have hsecondLift : lift (layer.rowPosition view second) = second :=
    layer.rowPosition_injective_on_vertices view _ _ hdimension
      hsecondLiftSpec.1 hsecond hsecondLiftSpec.2
  apply hnotReachable
  exact reflTransGen_of_mem_isChain
    (fun {first second} ↦ avoidingStep_symmetric layer left right first second)
    (smallFactorConnector literal shear |>.map lift)
    lifted_connector_chain
    (List.mem_map.mpr ⟨layer.rowPosition view first,
      hfirstConnector, hfirstLift⟩)
    (List.mem_map.mpr ⟨layer.rowPosition view second,
      hsecondConnector, hsecondLift⟩)

private theorem smallFactorStar_not_twoVertexCut
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsmall : layer.SmallFactorStar left right) :
    ¬ layer.TwoVertexCut left right := by
  rcases hsmall with
    ⟨hdimension, hleft, hright, _hne, hnotAdjacent,
      view, _hview, literal, hliteral, hprofile, hpositions⟩
  have hshearSupport := literalShearSupport_of_mem
    layer view literal hliteral hprofile
  cases horientation : literal.orientation with
  | original =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      exact smallFactorStar_not_twoVertexCut_of_shear
        layer left right hdimension hleft hright hnotAdjacent view literal
        hliteral hprofile hpositions .stable hshearSupport
        (by simp [LiteralAllowsShear, horientation])
  | reversed =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      exact smallFactorStar_not_twoVertexCut_of_shear
        layer left right hdimension hleft hright hnotAdjacent view literal
        hliteral hprofile hpositions .descending hshearSupport
        (by simp [LiteralAllowsShear, horientation])
  | palindromic =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      rcases hshearSupport with hshear | hshear
      · exact smallFactorStar_not_twoVertexCut_of_shear
          layer left right hdimension hleft hright hnotAdjacent view literal
          hliteral hprofile hpositions .stable hshear
          (by simp [LiteralAllowsShear, horientation])
      · exact smallFactorStar_not_twoVertexCut_of_shear
          layer left right hdimension hleft hright hnotAdjacent view literal
          hliteral hprofile hpositions .descending hshear
          (by simp [LiteralAllowsShear, horientation])

/-! ## A direct row-connectivity proof of Proposition 5.3 -/

/-- The vertex in a displayed row and column, with the residual coordinate
forced by the rank. -/
private def directRowColumnVertex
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

@[simp] private theorem coordinate_directRowColumnVertex_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (directRowColumnVertex layer view row column)
      view.rowCoordinate = row := by
  cases view <;> rfl

@[simp] private theorem coordinate_directRowColumnVertex_column
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) :
    layer.coordinate (directRowColumnVertex layer view row column)
      view.columnCoordinate = column := by
  cases view <;> rfl

private theorem directRowColumnVertex_isVertex
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column : Nat) (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view)
    (hcolumnLower : layer.columnLower view row ≤ column)
    (hcolumnUpper : column ≤ layer.columnUpper view row) :
    layer.IsVertex (directRowColumnVertex layer view row column) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [directRowColumnVertex, IsVertex, vertices, boundedWords,
      rowLower, rowUpper, columnLower, columnUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
      at hrowLower hrowUpper hcolumnLower hcolumnUpper ⊢ <;>
    omega

private theorem eq_directRowColumnVertex_of_coordinates
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (word : Vertex) (row column : Nat)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hrow : layer.coordinate word view.rowCoordinate = row)
    (hcolumn : layer.coordinate word view.columnCoordinate = column) :
    word = directRowColumnVertex layer view row column := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).mp
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view <;>
    simp [coordinate, directRowColumnVertex,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at hrow hcolumn ⊢ <;>
    omega

private theorem avoidingReachable_symmetric
    (layer : BoundedCompositionLayer) (left right first second : Vertex)
    (hreach : Relation.ReflTransGen
      (layer.AvoidingStep left right) first second) :
    Relation.ReflTransGen (layer.AvoidingStep left right) second first := by
  exact hreach.swap.mono (fun source target hstep =>
    avoidingStep_symmetric layer left right target source hstep)

/-- A whole row avoiding the deleted pair is connected by horizontal unit
transfers. -/
private theorem same_row_avoiding_connected
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row : Nat) (left right source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hsourceRow : layer.coordinate source view.rowCoordinate = row)
    (htargetRow : layer.coordinate target view.rowCoordinate = row)
    (havoid : ∀ word : Vertex, layer.IsVertex word →
      layer.coordinate word view.rowCoordinate = row →
        word ≠ left ∧ word ≠ right) :
    Relation.ReflTransGen (layer.AvoidingStep left right) source target := by
  let lower := layer.columnLower view row
  let upper := layer.columnUpper view row
  let atColumn := fun column => directRowColumnVertex layer view row column
  have hcolumns := columnLower_le_columnUpper_of_row_bounds
    layer view row hdimension hrowLower hrowUpper
  have hsourceBounds :=
    isVertex_planar_bounds layer view source hdimension hsource
  have htargetBounds :=
    isVertex_planar_bounds layer view target hdimension htarget
  have hsourceColumnLower :
      lower ≤ layer.coordinate source view.columnCoordinate := by
    simpa [lower, hsourceRow] using hsourceBounds.2.2.1
  have hsourceColumnUpper :
      layer.coordinate source view.columnCoordinate ≤ upper := by
    simpa [upper, hsourceRow] using hsourceBounds.2.2.2
  have htargetColumnLower :
      lower ≤ layer.coordinate target view.columnCoordinate := by
    simpa [lower, htargetRow] using htargetBounds.2.2.1
  have htargetColumnUpper :
      layer.coordinate target view.columnCoordinate ≤ upper := by
    simpa [upper, htargetRow] using htargetBounds.2.2.2
  have hwalk : ∀ column, lower ≤ column → column ≤ upper →
      Relation.ReflTransGen (layer.AvoidingStep left right)
        (atColumn lower) (atColumn column) := by
    intro column hlowerColumn
    induction column, hlowerColumn using Nat.le_induction with
    | base =>
        intro _
        exact Relation.ReflTransGen.refl
    | succ column hlowerColumn ih =>
        intro hsuccUpper
        have hcolumnUpper : column ≤ upper := by omega
        have hcurrentVertex : layer.IsVertex (atColumn column) := by
          apply directRowColumnVertex_isVertex layer view row column hdimension
            hrowLower hrowUpper
          · simpa [lower] using hlowerColumn
          · simpa [upper] using hcolumnUpper
        have hnextVertex : layer.IsVertex (atColumn (column + 1)) := by
          apply directRowColumnVertex_isVertex layer view row (column + 1)
            hdimension hrowLower hrowUpper
          · omega
          · simpa [upper] using hsuccUpper
        have hadjacent : layer.Adjacent (atColumn column)
            (atColumn (column + 1)) := by
          apply adjacent_of_planar_delta layer view _ _ hdimension
            hcurrentVertex hnextVertex
          exact Or.inl ⟨by simp [atColumn], Or.inl (by simp [atColumn])⟩
        have hcurrentAvoids := havoid (atColumn column) hcurrentVertex
          (by simp [atColumn])
        have hnextAvoids := havoid (atColumn (column + 1)) hnextVertex
          (by simp [atColumn])
        exact (ih hcolumnUpper).tail
          ⟨hcurrentVertex, hnextVertex, hadjacent,
            hcurrentAvoids.1, hcurrentAvoids.2,
            hnextAvoids.1, hnextAvoids.2⟩
  have hsourceEq : source =
      atColumn (layer.coordinate source view.columnCoordinate) := by
    exact eq_directRowColumnVertex_of_coordinates layer view source row
      (layer.coordinate source view.columnCoordinate) hdimension hsource
      hsourceRow rfl
  have htargetEq : target =
      atColumn (layer.coordinate target view.columnCoordinate) := by
    exact eq_directRowColumnVertex_of_coordinates layer view target row
      (layer.coordinate target view.columnCoordinate) hdimension htarget
      htargetRow rfl
  have htoSource := hwalk (layer.coordinate source view.columnCoordinate)
    hsourceColumnLower hsourceColumnUpper
  have htoTarget := hwalk (layer.coordinate target view.columnCoordinate)
    htargetColumnLower htargetColumnUpper
  rw [hsourceEq, htargetEq]
  exact (avoidingReachable_symmetric layer left right _ _ htoSource).trans
    htoTarget

/-- Fact 1, upward form: every non-top row vertex has a neighbor in the next
row. -/
private theorem exists_avoiding_neighbor_next_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word)
    (hwordLeft : word ≠ left) (hwordRight : word ≠ right)
    (hbelowTop : layer.coordinate word view.rowCoordinate < layer.rowUpper view)
    (hnextAvoids : ∀ next : Vertex, layer.IsVertex next →
      layer.coordinate next view.rowCoordinate =
          layer.coordinate word view.rowCoordinate + 1 →
        next ≠ left ∧ next ≠ right) :
    ∃ next : Vertex,
      layer.IsVertex next ∧
      layer.coordinate next view.rowCoordinate =
        layer.coordinate word view.rowCoordinate + 1 ∧
      layer.AvoidingStep left right word next := by
  let row := layer.coordinate word view.rowCoordinate
  let column := layer.coordinate word view.columnCoordinate
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  have hcolumnLowerCurrent : layer.columnLower view row ≤ column := by
    simpa [row, column] using hbounds.2.2.1
  have hcolumnUpperCurrent : column ≤ layer.columnUpper view row := by
    simpa [row, column] using hbounds.2.2.2
  have hnextRowLower : layer.rowLower view ≤ row + 1 := by
    dsimp [row]
    omega
  have hnextRowUpper : row + 1 ≤ layer.rowUpper view := by
    dsimp [row]
    omega
  have hnextColumns := columnLower_le_columnUpper_of_row_bounds
    layer view (row + 1) hdimension hnextRowLower hnextRowUpper
  rcases columnLower_step layer view row with hlower | hlower <;>
    rcases columnUpper_step layer view row with hupper | hupper
  all_goals
    by_cases hcolumn : column ≤ layer.columnUpper view (row + 1)
    · let next := directRowColumnVertex layer view (row + 1) column
      have hnextVertex : layer.IsVertex next := by
        apply directRowColumnVertex_isVertex layer view (row + 1) column
          hdimension hnextRowLower hnextRowUpper
        · omega
        · exact hcolumn
      have hadjacent : layer.Adjacent word next := by
        apply adjacent_of_planar_delta layer view word next hdimension
          hword hnextVertex
        right; left
        exact ⟨by simp [next, row], Or.inl (by simp [next, column])⟩
      have hnextAvoid := hnextAvoids next hnextVertex (by simp [next, row])
      exact ⟨next, hnextVertex, by simp [next, row],
        hword, hnextVertex, hadjacent,
        hwordLeft, hwordRight, hnextAvoid.1, hnextAvoid.2⟩
    · let next := directRowColumnVertex layer view (row + 1) (column - 1)
      have hcolumnEq : column = layer.columnUpper view (row + 1) + 1 := by
        omega
      have hnextVertex : layer.IsVertex next := by
        apply directRowColumnVertex_isVertex layer view (row + 1) (column - 1)
          hdimension hnextRowLower hnextRowUpper
        · omega
        · omega
      have hadjacent : layer.Adjacent word next := by
        apply adjacent_of_planar_delta layer view word next hdimension
          hword hnextVertex
        right; left
        exact ⟨by simp [next, row], Or.inr (by simp [next, column]; omega)⟩
      have hnextAvoid := hnextAvoids next hnextVertex (by simp [next, row])
      exact ⟨next, hnextVertex, by simp [next, row],
        hword, hnextVertex, hadjacent,
        hwordLeft, hwordRight, hnextAvoid.1, hnextAvoid.2⟩

/-- Fact 1, downward form: every non-bottom row vertex has a neighbor in the
previous row. -/
private theorem exists_avoiding_neighbor_previous_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word)
    (hwordLeft : word ≠ left) (hwordRight : word ≠ right)
    (haboveBottom : layer.rowLower view <
      layer.coordinate word view.rowCoordinate)
    (hpreviousAvoids : ∀ previous : Vertex, layer.IsVertex previous →
      layer.coordinate previous view.rowCoordinate + 1 =
          layer.coordinate word view.rowCoordinate →
        previous ≠ left ∧ previous ≠ right) :
    ∃ previous : Vertex,
      layer.IsVertex previous ∧
      layer.coordinate previous view.rowCoordinate + 1 =
        layer.coordinate word view.rowCoordinate ∧
      layer.AvoidingStep left right previous word := by
  let row := layer.coordinate word view.rowCoordinate - 1
  let column := layer.coordinate word view.columnCoordinate
  have hbounds := isVertex_planar_bounds layer view word hdimension hword
  have hrowSucc : row + 1 = layer.coordinate word view.rowCoordinate := by
    dsimp [row]
    omega
  have hcolumnLowerCurrent :
      layer.columnLower view (row + 1) ≤ column := by
    simpa [column, hrowSucc] using hbounds.2.2.1
  have hcolumnUpperCurrent :
      column ≤ layer.columnUpper view (row + 1) := by
    simpa [column, hrowSucc] using hbounds.2.2.2
  have hpreviousRowLower : layer.rowLower view ≤ row := by
    dsimp [row]
    omega
  have hpreviousRowUpper : row ≤ layer.rowUpper view := by
    dsimp [row]
    omega
  have hpreviousColumns := columnLower_le_columnUpper_of_row_bounds
    layer view row hdimension hpreviousRowLower hpreviousRowUpper
  rcases columnLower_step layer view row with hlower | hlower <;>
    rcases columnUpper_step layer view row with hupper | hupper
  all_goals
    by_cases hcolumn : layer.columnLower view row ≤ column
    · let previous := directRowColumnVertex layer view row column
      have hpreviousVertex : layer.IsVertex previous := by
        apply directRowColumnVertex_isVertex layer view row column hdimension
          hpreviousRowLower hpreviousRowUpper hcolumn
        omega
      have hadjacent : layer.Adjacent previous word := by
        apply adjacent_of_planar_delta layer view previous word hdimension
          hpreviousVertex hword
        right; left
        exact ⟨by simp [previous, hrowSucc], Or.inl (by simp [previous, column])⟩
      have hpreviousAvoid := hpreviousAvoids previous hpreviousVertex
        (by simp [previous, hrowSucc])
      exact ⟨previous, hpreviousVertex, by simp [previous, hrowSucc],
        hpreviousVertex, hword, hadjacent,
        hpreviousAvoid.1, hpreviousAvoid.2,
        hwordLeft, hwordRight⟩
    · let previous := directRowColumnVertex layer view row (column + 1)
      have hcolumnEq : layer.columnLower view row = column + 1 := by
        omega
      have hpreviousVertex : layer.IsVertex previous := by
        apply directRowColumnVertex_isVertex layer view row (column + 1)
          hdimension hpreviousRowLower hpreviousRowUpper
        · omega
        · omega
      have hadjacent : layer.Adjacent previous word := by
        apply adjacent_of_planar_delta layer view previous word hdimension
          hpreviousVertex hword
        right; left
        exact ⟨by simp [previous, hrowSucc], Or.inr (by simp [previous, column])⟩
      have hpreviousAvoid := hpreviousAvoids previous hpreviousVertex
        (by simp [previous, hrowSucc])
      exact ⟨previous, hpreviousVertex, by simp [previous, hrowSucc],
        hpreviousVertex, hword, hadjacent,
        hpreviousAvoid.1, hpreviousAvoid.2,
        hwordLeft, hwordRight⟩

/-- Fact 2: every internal row of a positive three-dimensional layer has at
least two vertices. -/
private theorem internal_row_length_ge_two
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view < row)
    (hupper : row < layer.rowUpper view) :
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

/-- A positive proper three-dimensional layer has at least two nonempty rows
in every view. -/
private theorem rowLower_lt_rowUpper
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.rowLower view < layer.rowUpper view := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have ha := hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb := hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc := hpositive ⟨2, by simp [dimension, hcapacities]⟩
  rcases hproper with ⟨hrankPositive, hrankProper⟩
  simp [capacity, totalCapacity, hcapacities] at ha hb hc hrankProper
  cases view <;>
    simp [rowLower, rowUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

/-- Any two surviving vertices in a run of consecutive rows are connected. -/
private theorem row_interval_avoiding_connected
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (lower upper : Nat) (left right source target : Vertex)
    (hdimension : layer.dimension = 3)
    (_hlowerUpper : lower ≤ upper)
    (hrowLower : layer.rowLower view ≤ lower)
    (hrowUpper : upper ≤ layer.rowUpper view)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hsourceLower : lower ≤ layer.coordinate source view.rowCoordinate)
    (hsourceUpper : layer.coordinate source view.rowCoordinate ≤ upper)
    (htargetLower : lower ≤ layer.coordinate target view.rowCoordinate)
    (htargetUpper : layer.coordinate target view.rowCoordinate ≤ upper)
    (havoid : ∀ word : Vertex, layer.IsVertex word →
      lower ≤ layer.coordinate word view.rowCoordinate →
      layer.coordinate word view.rowCoordinate ≤ upper →
        word ≠ left ∧ word ≠ right) :
    Relation.ReflTransGen (layer.AvoidingStep left right) source target := by
  have oriented : ∀ first second : Vertex,
      layer.IsVertex first → layer.IsVertex second →
      lower ≤ layer.coordinate first view.rowCoordinate →
      layer.coordinate first view.rowCoordinate ≤ upper →
      lower ≤ layer.coordinate second view.rowCoordinate →
      layer.coordinate second view.rowCoordinate ≤ upper →
      layer.coordinate first view.rowCoordinate ≤
        layer.coordinate second view.rowCoordinate →
      Relation.ReflTransGen (layer.AvoidingStep left right) first second := by
    intro first second hfirst hsecond hfirstLower hfirstUpper
      hsecondLower hsecondUpper hrows
    let firstRow := layer.coordinate first view.rowCoordinate
    have hwalk : ∀ row, firstRow ≤ row → row ≤ upper →
        ∀ word : Vertex, layer.IsVertex word →
          layer.coordinate word view.rowCoordinate = row →
          Relation.ReflTransGen (layer.AvoidingStep left right) first word := by
      intro row hfirstRow
      induction row, hfirstRow using Nat.le_induction with
      | base =>
          intro _ word hword hwordRow
          apply same_row_avoiding_connected layer view firstRow left right
            first word hdimension
          · omega
          · omega
          · exact hfirst
          · exact hword
          · rfl
          · exact hwordRow
          · intro current hcurrent hcurrentRow
            exact havoid current hcurrent (by omega) (by omega)
      | succ row hfirstRow ih =>
          intro hsuccUpper word hword hwordRow
          have haboveBottom : layer.rowLower view <
              layer.coordinate word view.rowCoordinate := by omega
          obtain ⟨previous, hprevious, hpreviousRow, hstep⟩ :=
            exists_avoiding_neighbor_previous_row layer view left right word
              hdimension hword
              (havoid word hword (by omega) (by omega)).1
              (havoid word hword (by omega) (by omega)).2
              haboveBottom (by
                intro previous hprevious hpreviousRow
                exact havoid previous hprevious (by omega) (by omega))
          have hreach := ih (by omega) previous hprevious (by omega)
          exact hreach.tail hstep
    exact hwalk (layer.coordinate second view.rowCoordinate) (by
      simpa [firstRow] using hrows) hsecondUpper second hsecond rfl
  by_cases hrows : layer.coordinate source view.rowCoordinate ≤
      layer.coordinate target view.rowCoordinate
  · exact oriented source target hsource htarget hsourceLower hsourceUpper
      htargetLower htargetUpper hrows
  · apply avoidingReachable_symmetric layer left right
    exact oriented target source htarget hsource htargetLower htargetUpper
      hsourceLower hsourceUpper (by omega)

private theorem exists_other_vertex_in_internal_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row : Nat) (forbidden : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hlower : layer.rowLower view < row)
    (hupper : row < layer.rowUpper view) :
    ∃ other : Vertex,
      layer.IsVertex other ∧
      layer.coordinate other view.rowCoordinate = row ∧
      other ≠ forbidden := by
  let lower := layer.columnLower view row
  let upper := layer.columnUpper view row
  let lowerVertex := directRowColumnVertex layer view row lower
  let upperVertex := directRowColumnVertex layer view row upper
  have hlength := internal_row_length_ge_two layer view row hpositive
    hdimension hlower hupper
  have hcolumns : lower < upper := by
    simp [rowLength, show layer.rowLower view ≤ row by omega,
      show row ≤ layer.rowUpper view by omega] at hlength
    omega
  have hlowerVertex : layer.IsVertex lowerVertex := by
    apply directRowColumnVertex_isVertex layer view row lower hdimension
      (by omega) (by omega) (by simp [lower])
    simpa [lower, upper] using Nat.le_of_lt hcolumns
  have hupperVertex : layer.IsVertex upperVertex := by
    apply directRowColumnVertex_isVertex layer view row upper hdimension
      (by omega) (by omega)
    · simpa [lower, upper] using Nat.le_of_lt hcolumns
    · simp [upper]
  have hendpointsNe : lowerVertex ≠ upperVertex := by
    intro hequal
    have := congrArg (fun word => layer.coordinate word view.columnCoordinate)
      hequal
    simp [lowerVertex, upperVertex] at this
    omega
  by_cases hlowerForbidden : lowerVertex = forbidden
  · refine ⟨upperVertex, hupperVertex, by simp [upperVertex], ?_⟩
    intro hupperForbidden
    exact hendpointsNe (hlowerForbidden.trans hupperForbidden.symm)
  · exact ⟨lowerVertex, hlowerVertex, by simp [lowerVertex],
      hlowerForbidden⟩

/-- Lemma X: vertices in rows separated by an untouched row cannot form a
two-vertex cut. -/
private theorem not_twoVertexCut_of_separated_rows
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hseparated :
      layer.coordinate left view.rowCoordinate + 2 ≤
        layer.coordinate right view.rowCoordinate) :
    ¬ layer.TwoVertexCut left right := by
  let alpha := layer.coordinate left view.rowCoordinate
  let beta := layer.coordinate right view.rowCoordinate
  have hleftRow : layer.coordinate left view.rowCoordinate = alpha := rfl
  have hrightRow : layer.coordinate right view.rowCoordinate = beta := rfl
  have hsep : alpha + 2 ≤ beta := by
    simpa [alpha, beta] using hseparated
  have hleftBounds := isVertex_planar_bounds layer view left hdimension hleft
  have hrightBounds := isVertex_planar_bounds layer view right hdimension hright
  have hmiddleLower : layer.rowLower view ≤ alpha + 1 := by
    omega
  have hmiddleUpper : alpha + 1 ≤ layer.rowUpper view := by
    omega
  obtain ⟨anchor, hanchor, hanchorRow⟩ :=
    exists_vertex_at_planar_row layer view (alpha + 1) hdimension
      hmiddleLower hmiddleUpper
  have hanchorAvoids : anchor ≠ left ∧ anchor ≠ right := by
    constructor <;> intro hequal <;> subst anchor <;>
      omega
  have hmiddleTop : beta - 1 ≤ layer.rowUpper view := by
    omega
  have hmiddleOrder : alpha + 1 ≤ beta - 1 := by
    omega
  have hmiddleAvoids : ∀ word : Vertex, layer.IsVertex word →
      alpha + 1 ≤ layer.coordinate word view.rowCoordinate →
      layer.coordinate word view.rowCoordinate ≤ beta - 1 →
        word ≠ left ∧ word ≠ right := by
    intro word _ hwordLower hwordUpper
    constructor <;> intro hequal <;> subst word <;>
      omega
  have connect : ∀ word : Vertex, layer.IsVertex word →
      word ≠ left → word ≠ right →
      Relation.ReflTransGen (layer.AvoidingStep left right) word anchor := by
    intro word hword hwordLeft hwordRight
    have hwordBounds := isVertex_planar_bounds layer view word hdimension hword
    let row := layer.coordinate word view.rowCoordinate
    have hwordRow : layer.coordinate word view.rowCoordinate = row := rfl
    by_cases hbelow : row ≤ alpha
    · by_cases hatAlpha : row = alpha
      · obtain ⟨next, hnext, hnextRow, hstep⟩ :=
          exists_avoiding_neighbor_next_row layer view left right word
            hdimension hword hwordLeft hwordRight (by
              omega) (by
                intro next hnext hnextRow
                exact hmiddleAvoids next hnext (by omega) (by omega))
        exact (Relation.ReflTransGen.single hstep).trans
          (row_interval_avoiding_connected layer view (alpha + 1)
            (beta - 1) left right next anchor hdimension hmiddleOrder
            hmiddleLower hmiddleTop hnext hanchor
            (by omega) (by omega) (by omega) (by omega) hmiddleAvoids)
      · have hrowBelow : row < alpha := by omega
        have halphaInternalLower : layer.rowLower view < alpha := by
          omega
        have halphaInternalUpper : alpha < layer.rowUpper view := by
          omega
        obtain ⟨other, hother, hotherRow, hotherLeft⟩ :=
          exists_other_vertex_in_internal_row layer view alpha left hpositive
            hdimension halphaInternalLower halphaInternalUpper
        have hotherRight : other ≠ right := by
          intro hequal
          subst other
          omega
        obtain ⟨previous, hprevious, hpreviousRow, hpreviousStep⟩ :=
          exists_avoiding_neighbor_previous_row layer view left right other
            hdimension hother hotherLeft hotherRight (by
              simpa only [hotherRow] using halphaInternalLower) (by
              intro previous hprevious hpreviousRow
              constructor <;> intro hequal <;> subst previous <;>
                omega)
        obtain ⟨next, hnext, hnextRow, hnextStep⟩ :=
          exists_avoiding_neighbor_next_row layer view left right other
            hdimension hother hotherLeft hotherRight (by
              simpa only [hotherRow] using halphaInternalUpper) (by
              intro next hnext hnextRow
              exact hmiddleAvoids next hnext (by omega) (by omega))
        have hbelowRun := row_interval_avoiding_connected layer view
          (layer.rowLower view) (alpha - 1) left right word previous
          hdimension (by omega) (by omega) (by omega) hword hprevious
          (by omega) (by omega) (by omega) (by omega) (by
            intro current hcurrent hcurrentLower hcurrentUpper
            constructor <;> intro hequal <;> subst current <;>
              omega)
        have hmiddleRun := row_interval_avoiding_connected layer view
          (alpha + 1) (beta - 1) left right next anchor hdimension
          hmiddleOrder hmiddleLower hmiddleTop hnext hanchor
          (by omega) (by omega) (by omega) (by omega) hmiddleAvoids
        exact (((hbelowRun.tail hpreviousStep).tail hnextStep).trans hmiddleRun)
    · have haboveAlpha : alpha < row := by omega
      by_cases hmiddle : row ≤ beta - 1
      · exact row_interval_avoiding_connected layer view (alpha + 1)
          (beta - 1) left right word anchor hdimension hmiddleOrder
          hmiddleLower hmiddleTop hword hanchor
          (by omega) hmiddle (by omega) (by omega) hmiddleAvoids
      · by_cases hatBeta : row = beta
        · obtain ⟨previous, hprevious, hpreviousRow, hstep⟩ :=
            exists_avoiding_neighbor_previous_row layer view left right word
              hdimension hword hwordLeft hwordRight (by
                omega) (by
                  intro previous hprevious hpreviousRow
                  exact hmiddleAvoids previous hprevious (by omega) (by omega))
          have hmiddleRun := row_interval_avoiding_connected layer view
            (alpha + 1) (beta - 1) left right previous anchor hdimension
            hmiddleOrder hmiddleLower hmiddleTop hprevious hanchor
            (by omega) (by omega) (by omega) (by omega) hmiddleAvoids
          exact (avoidingReachable_symmetric layer left right _ _
            (Relation.ReflTransGen.single hstep)).trans hmiddleRun
        · have hrowAbove : beta < row := by omega
          have hbetaInternalLower : layer.rowLower view < beta := by
            omega
          have hbetaInternalUpper : beta < layer.rowUpper view := by
            omega
          obtain ⟨other, hother, hotherRow, hotherRight⟩ :=
            exists_other_vertex_in_internal_row layer view beta right hpositive
              hdimension hbetaInternalLower hbetaInternalUpper
          have hotherLeft : other ≠ left := by
            intro hequal
            subst other
            omega
          obtain ⟨previous, hprevious, hpreviousRow, hpreviousStep⟩ :=
            exists_avoiding_neighbor_previous_row layer view left right other
              hdimension hother hotherLeft hotherRight (by
                simpa only [hotherRow] using hbetaInternalLower) (by
                intro previous hprevious hpreviousRow
                exact hmiddleAvoids previous hprevious (by omega) (by omega))
          obtain ⟨next, hnext, hnextRow, hnextStep⟩ :=
            exists_avoiding_neighbor_next_row layer view left right other
              hdimension hother hotherLeft hotherRight (by
                simpa only [hotherRow] using hbetaInternalUpper) (by
                intro next hnext hnextRow
                constructor <;> intro hequal <;> subst next <;> omega)
          have haboveRun := row_interval_avoiding_connected layer view
            (beta + 1) (layer.rowUpper view) left right word next hdimension
            (by omega) (by omega) (by omega) hword hnext
            (by omega) (by omega) (by omega) (by omega) (by
              intro current hcurrent hcurrentLower hcurrentUpper
              constructor <;> intro hequal <;> subst current <;> omega)
          have hmiddleRun := row_interval_avoiding_connected layer view
            (alpha + 1) (beta - 1) left right previous anchor hdimension
            hmiddleOrder hmiddleLower hmiddleTop hprevious hanchor
            (by omega) (by omega) (by omega) (by omega) hmiddleAvoids
          exact (((haboveRun.trans
            (avoidingReachable_symmetric layer left right _ _
              (Relation.ReflTransGen.single hnextStep))).trans
            (avoidingReachable_symmetric layer left right _ _
              (Relation.ReflTransGen.single hpreviousStep))).trans hmiddleRun)
  rintro ⟨first, second, hfirst, hsecond,
    hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
  apply hnotReachable
  exact (connect first hfirst hfirstLeft hfirstRight).trans
    (avoidingReachable_symmetric layer left right _ _
      (connect second hsecond hsecondLeft hsecondRight))

private theorem not_twoVertexCut_of_same_row_with_third
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right third : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (_hright : layer.IsVertex right)
    (hthird : layer.IsVertex third)
    (hsame : layer.coordinate right view.rowCoordinate =
      layer.coordinate left view.rowCoordinate)
    (hthirdRow : layer.coordinate third view.rowCoordinate =
      layer.coordinate left view.rowCoordinate)
    (hthirdLeft : third ≠ left) (hthirdRight : third ≠ right) :
    ¬ layer.TwoVertexCut left right := by
  let row := layer.coordinate left view.rowCoordinate
  have hleftRow : layer.coordinate left view.rowCoordinate = row := rfl
  have hrightRow : layer.coordinate right view.rowCoordinate = row := by
    exact hsame
  have hthirdRow' : layer.coordinate third view.rowCoordinate = row := by
    exact hthirdRow
  have hleftBounds := isVertex_planar_bounds layer view left hdimension hleft
  have hspan := rowLower_lt_rowUpper layer view hpositive hproper hdimension
  have connect : ∀ word : Vertex, layer.IsVertex word →
      word ≠ left → word ≠ right →
      Relation.ReflTransGen (layer.AvoidingStep left right) word third := by
    intro word hword hwordLeft hwordRight
    have hwordBounds := isVertex_planar_bounds layer view word hdimension hword
    let wordRow := layer.coordinate word view.rowCoordinate
    have hwordRow : layer.coordinate word view.rowCoordinate = wordRow := rfl
    by_cases hbelow : wordRow < row
    · obtain ⟨previous, hprevious, hpreviousRow, hstep⟩ :=
        exists_avoiding_neighbor_previous_row layer view left right third
          hdimension hthird hthirdLeft hthirdRight (by omega) (by
            intro previous hprevious hpreviousRow
            constructor <;> intro hequal <;> subst previous <;> omega)
      exact (row_interval_avoiding_connected layer view
        (layer.rowLower view) (row - 1) left right word previous
        hdimension (by omega) (by omega) (by omega) hword hprevious
        (by omega) (by omega) (by omega) (by omega) (by
          intro current hcurrent hcurrentLower hcurrentUpper
          constructor <;> intro hequal <;> subst current <;> omega)).tail hstep
    · by_cases habove : row < wordRow
      · obtain ⟨next, hnext, hnextRow, hstep⟩ :=
          exists_avoiding_neighbor_next_row layer view left right third
            hdimension hthird hthirdLeft hthirdRight (by omega) (by
              intro next hnext hnextRow
              constructor <;> intro hequal <;> subst next <;> omega)
        have haboveRun := row_interval_avoiding_connected layer view
          (row + 1) (layer.rowUpper view) left right word next hdimension
          (by omega) (by omega) (by omega) hword hnext
          (by omega) (by omega) (by omega) (by omega) (by
            intro current hcurrent hcurrentLower hcurrentUpper
            constructor <;> intro hequal <;> subst current <;> omega)
        exact haboveRun.trans
          (avoidingReachable_symmetric layer left right _ _
            (Relation.ReflTransGen.single hstep))
      · have hwordSame : wordRow = row := by omega
        by_cases haboveBottom : layer.rowLower view < row
        · obtain ⟨wordPrevious, hwordPrevious, hwordPreviousRow,
              hwordStep⟩ :=
            exists_avoiding_neighbor_previous_row layer view left right word
              hdimension hword hwordLeft hwordRight (by omega) (by
                intro previous hprevious hpreviousRow
                constructor <;> intro hequal <;> subst previous <;> omega)
          obtain ⟨thirdPrevious, hthirdPrevious, hthirdPreviousRow,
              hthirdStep⟩ :=
            exists_avoiding_neighbor_previous_row layer view left right third
              hdimension hthird hthirdLeft hthirdRight (by omega) (by
                intro previous hprevious hpreviousRow
                constructor <;> intro hequal <;> subst previous <;> omega)
          have hbelowRun := row_interval_avoiding_connected layer view
            (layer.rowLower view) (row - 1) left right wordPrevious
            thirdPrevious hdimension (by omega) (by omega) (by omega)
            hwordPrevious hthirdPrevious
            (by omega) (by omega) (by omega) (by omega) (by
              intro current hcurrent hcurrentLower hcurrentUpper
              constructor <;> intro hequal <;> subst current <;> omega)
          exact ((avoidingReachable_symmetric layer left right _ _
            (Relation.ReflTransGen.single hwordStep)).trans hbelowRun).tail
              hthirdStep
        · have hbelowTop : row < layer.rowUpper view := by omega
          obtain ⟨wordNext, hwordNext, hwordNextRow, hwordStep⟩ :=
            exists_avoiding_neighbor_next_row layer view left right word
              hdimension hword hwordLeft hwordRight (by omega) (by
                intro next hnext hnextRow
                constructor <;> intro hequal <;> subst next <;> omega)
          obtain ⟨thirdNext, hthirdNext, hthirdNextRow, hthirdStep⟩ :=
            exists_avoiding_neighbor_next_row layer view left right third
              hdimension hthird hthirdLeft hthirdRight (by
                simpa only [hthirdRow'] using hbelowTop) (by
                intro next hnext hnextRow
                constructor <;> intro hequal <;> subst next <;> omega)
          have haboveRun := row_interval_avoiding_connected layer view
            (row + 1) (layer.rowUpper view) left right wordNext thirdNext
            hdimension (by omega) (by omega) (by omega) hwordNext hthirdNext
            (by omega) (by omega) (by omega) (by omega) (by
              intro current hcurrent hcurrentLower hcurrentUpper
              constructor <;> intro hequal <;> subst current <;> omega)
          exact ((Relation.ReflTransGen.single hwordStep).trans
            haboveRun).trans
              (avoidingReachable_symmetric layer left right _ _
                (Relation.ReflTransGen.single hthirdStep))
  rintro ⟨first, second, hfirst, hsecond,
    hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
  apply hnotReachable
  exact (connect first hfirst hfirstLeft hfirstRight).trans
    (avoidingReachable_symmetric layer left right _ _
      (connect second hsecond hsecondLeft hsecondRight))

/-- Lemma Y: a same-row two-vertex cut is exactly a complete internal row of
length two. -/
private theorem corridor_of_twoVertexCut_same_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right)
    (hsame : layer.coordinate right view.rowCoordinate =
      layer.coordinate left view.rowCoordinate)
    (hcut : layer.TwoVertexCut left right) :
    layer.Corridor left right := by
  let row := layer.coordinate left view.rowCoordinate
  have hleftRow : layer.coordinate left view.rowCoordinate = row := rfl
  have hrightRow : layer.coordinate right view.rowCoordinate = row := hsame
  have hleftBounds := isVertex_planar_bounds layer view left hdimension hleft
  have hrightBounds := isVertex_planar_bounds layer view right hdimension hright
  have hcomplete : ∀ vertex : Vertex,
      vertex ∈ layer.rowVertices view row ↔
        vertex = left ∨ vertex = right := by
    intro vertex
    constructor
    · intro hmember
      have hdata := (mem_rowVertices_iff layer view row vertex).mp hmember
      by_cases hvertexLeft : vertex = left
      · exact Or.inl hvertexLeft
      by_cases hvertexRight : vertex = right
      · exact Or.inr hvertexRight
      exact False.elim
        ((not_twoVertexCut_of_same_row_with_third layer view left right vertex
          hpositive hproper hdimension hleft hright hdata.1 hsame
          (by simpa only [hleftRow] using hdata.2)
          hvertexLeft hvertexRight) hcut)
    · intro hchoice
      rcases hchoice with hchoice | hchoice
      · rw [hchoice]
        exact (mem_rowVertices_iff layer view row left).2 ⟨hleft, hleftRow⟩
      · rw [hchoice]
        exact (mem_rowVertices_iff layer view row right).2 ⟨hright, hrightRow⟩
  have hspan := rowLower_lt_rowUpper layer view hpositive hproper hdimension
  have hrowLower : layer.rowLower view < row := by
    by_contra hnot
    have heq : layer.rowLower view = row := by omega
    rcases hcut with ⟨first, second, hfirst, hsecond,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
    have hfirstBounds := isVertex_planar_bounds layer view first hdimension hfirst
    have hsecondBounds := isVertex_planar_bounds layer view second hdimension hsecond
    have hfirstNotRow : layer.coordinate first view.rowCoordinate ≠ row := by
      intro hfirstRow
      have hmember := (mem_rowVertices_iff layer view row first).2
        ⟨hfirst, hfirstRow⟩
      rcases (hcomplete first).mp hmember with h | h
      · exact hfirstLeft h
      · exact hfirstRight h
    have hsecondNotRow : layer.coordinate second view.rowCoordinate ≠ row := by
      intro hsecondRow
      have hmember := (mem_rowVertices_iff layer view row second).2
        ⟨hsecond, hsecondRow⟩
      rcases (hcomplete second).mp hmember with h | h
      · exact hsecondLeft h
      · exact hsecondRight h
    apply hnotReachable
    apply row_interval_avoiding_connected layer view (row + 1)
      (layer.rowUpper view) left right first second hdimension
    · omega
    · omega
    · omega
    · exact hfirst
    · exact hsecond
    · omega
    · exact hfirstBounds.2.1
    · omega
    · exact hsecondBounds.2.1
    · intro current hcurrent hcurrentLower hcurrentUpper
      constructor <;> intro h <;> subst current <;> omega
  have hrowUpper : row < layer.rowUpper view := by
    by_contra hnot
    have heq : row = layer.rowUpper view := by omega
    rcases hcut with ⟨first, second, hfirst, hsecond,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
    have hfirstBounds := isVertex_planar_bounds layer view first hdimension hfirst
    have hsecondBounds := isVertex_planar_bounds layer view second hdimension hsecond
    have hfirstNotRow : layer.coordinate first view.rowCoordinate ≠ row := by
      intro hfirstRow
      have hmember := (mem_rowVertices_iff layer view row first).2
        ⟨hfirst, hfirstRow⟩
      rcases (hcomplete first).mp hmember with h | h
      · exact hfirstLeft h
      · exact hfirstRight h
    have hsecondNotRow : layer.coordinate second view.rowCoordinate ≠ row := by
      intro hsecondRow
      have hmember := (mem_rowVertices_iff layer view row second).2
        ⟨hsecond, hsecondRow⟩
      rcases (hcomplete second).mp hmember with h | h
      · exact hsecondLeft h
      · exact hsecondRight h
    apply hnotReachable
    apply row_interval_avoiding_connected layer view (layer.rowLower view)
      (row - 1) left right first second hdimension
    · omega
    · omega
    · omega
    · exact hfirst
    · exact hsecond
    · exact hfirstBounds.1
    · omega
    · exact hsecondBounds.1
    · omega
    · intro current hcurrent hcurrentLower hcurrentUpper
      constructor <;> intro h <;> subst current <;> omega
  let lower := layer.columnLower view row
  let upper := layer.columnUpper view row
  have hleftColumnLower :
      lower ≤ layer.coordinate left view.columnCoordinate := by
    simpa [lower, hleftRow] using hleftBounds.2.2.1
  have hleftColumnUpper :
      layer.coordinate left view.columnCoordinate ≤ upper := by
    simpa [upper, hleftRow] using hleftBounds.2.2.2
  have hrightColumnLower :
      lower ≤ layer.coordinate right view.columnCoordinate := by
    simpa [lower, hrightRow] using hrightBounds.2.2.1
  have hrightColumnUpper :
      layer.coordinate right view.columnCoordinate ≤ upper := by
    simpa [upper, hrightRow] using hrightBounds.2.2.2
  have hcolumnsNe : layer.coordinate left view.columnCoordinate ≠
      layer.coordinate right view.columnCoordinate := by
    intro hcolumns
    apply hne
    have hleftEq := eq_directRowColumnVertex_of_coordinates layer view left row
      (layer.coordinate left view.columnCoordinate) hdimension hleft
      hleftRow rfl
    have hrightEq := eq_directRowColumnVertex_of_coordinates layer view right row
      (layer.coordinate right view.columnCoordinate) hdimension hright
      hrightRow rfl
    rw [hcolumns] at hleftEq
    exact hleftEq.trans hrightEq.symm
  have hcolumnsWide : lower < upper := by omega
  have hnotThree : ¬ lower + 2 ≤ upper := by
    intro hwide
    let lowerVertex := directRowColumnVertex layer view row lower
    let middleVertex := directRowColumnVertex layer view row (lower + 1)
    let upperVertex := directRowColumnVertex layer view row upper
    have hlowerVertex : layer.IsVertex lowerVertex := by
      apply directRowColumnVertex_isVertex layer view row lower hdimension
        (by omega) (by omega) (by simp [lower])
      simpa [lower, upper] using Nat.le_of_lt hcolumnsWide
    have hmiddleVertex : layer.IsVertex middleVertex := by
      apply directRowColumnVertex_isVertex layer view row (lower + 1)
        hdimension (by omega) (by omega)
      · simp [lower]
      · omega
    have hupperVertex : layer.IsVertex upperVertex := by
      apply directRowColumnVertex_isVertex layer view row upper hdimension
        (by omega) (by omega)
      · simpa [lower, upper] using Nat.le_of_lt hcolumnsWide
      · simp [upper]
    have hlowerChoice := (hcomplete lowerVertex).mp
      ((mem_rowVertices_iff layer view row lowerVertex).2
        ⟨hlowerVertex, by simp [lowerVertex]⟩)
    have hmiddleChoice := (hcomplete middleVertex).mp
      ((mem_rowVertices_iff layer view row middleVertex).2
        ⟨hmiddleVertex, by simp [middleVertex]⟩)
    have hupperChoice := (hcomplete upperVertex).mp
      ((mem_rowVertices_iff layer view row upperVertex).2
        ⟨hupperVertex, by simp [upperVertex]⟩)
    have hlowerColumn : lower = layer.coordinate left view.columnCoordinate ∨
        lower = layer.coordinate right view.columnCoordinate := by
      rcases hlowerChoice with h | h
      · left
        simpa [lowerVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
      · right
        simpa [lowerVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
    have hmiddleColumn : lower + 1 =
          layer.coordinate left view.columnCoordinate ∨
        lower + 1 = layer.coordinate right view.columnCoordinate := by
      rcases hmiddleChoice with h | h
      · left
        simpa [middleVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
      · right
        simpa [middleVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
    have hupperColumn : upper = layer.coordinate left view.columnCoordinate ∨
        upper = layer.coordinate right view.columnCoordinate := by
      rcases hupperChoice with h | h
      · left
        simpa [upperVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
      · right
        simpa [upperVertex] using congrArg
          (fun word => layer.coordinate word view.columnCoordinate) h
    rcases hlowerColumn with hlowerColumn | hlowerColumn <;>
      rcases hmiddleColumn with hmiddleColumn | hmiddleColumn <;>
      rcases hupperColumn with hupperColumn | hupperColumn <;> omega
  have hwidth : upper = lower + 1 := by omega
  have hlength : layer.rowLength view row = 2 := by
    simp [rowLength, show layer.rowLower view ≤ row by omega,
      show row ≤ layer.rowUpper view by omega]
    omega
  refine ⟨hdimension, hleft, hright, hne, view, by cases view <;> decide,
    hsame.symm, ?_, ?_, ?_, ?_⟩
  · simpa only [hleftRow] using hrowLower
  · simpa only [hleftRow] using hrowUpper
  · simpa only [hleftRow] using hlength
  · intro vertex
    simpa only [hleftRow] using hcomplete vertex

private theorem twoVertexCut_swap
    (layer : BoundedCompositionLayer) (left right : Vertex) :
    layer.TwoVertexCut left right ↔ layer.TwoVertexCut right left := by
  have hstep : ∀ first second : Vertex,
      layer.AvoidingStep left right first second ↔
        layer.AvoidingStep right left first second := by
    intro first second
    constructor
    · rintro ⟨hfirst, hsecond, hadjacent,
        hfirstLeft, hfirstRight, hsecondLeft, hsecondRight⟩
      exact ⟨hfirst, hsecond, hadjacent,
        hfirstRight, hfirstLeft, hsecondRight, hsecondLeft⟩
    · rintro ⟨hfirst, hsecond, hadjacent,
        hfirstRight, hfirstLeft, hsecondRight, hsecondLeft⟩
      exact ⟨hfirst, hsecond, hadjacent,
        hfirstLeft, hfirstRight, hsecondLeft, hsecondRight⟩
  constructor
  · rintro ⟨first, second, hfirst, hsecond,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
    refine ⟨first, second, hfirst, hsecond,
      hfirstRight, hfirstLeft, hsecondRight, hsecondLeft, ?_⟩
    intro hreach
    exact hnotReachable (hreach.mono fun source target h => (hstep source target).2 h)
  · rintro ⟨first, second, hfirst, hsecond,
      hfirstRight, hfirstLeft, hsecondRight, hsecondLeft, hnotReachable⟩
    refine ⟨first, second, hfirst, hsecond,
      hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, ?_⟩
    intro hreach
    exact hnotReachable (hreach.mono fun source target h => (hstep source target).1 h)

/-- **Proposition 5.3.** In dimension three a pair is a corridor pair iff it is a 2-vertex cut. -/
theorem proposition_4_3_via_theorem_1_2 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (left right : Vertex) (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    layer.Corridor left right ↔ layer.TwoVertexCut left right := by
  constructor
  · exact corridor_implies_twoVertexCut layer left right
  · intro hcut
    have hnotPath : ¬ layer.HasSpanningPath left right := by
      intro hpath
      rcases hcut with
        ⟨first, second, hfirst, hsecond,
          hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
      exact hnotReachable
        (spanningPath_avoiding_connected layer left right hpath first second
          hfirst hsecond hfirstLeft hfirstRight hsecondLeft hsecondRight)
    have hbadStar : layer.BadStar left right :=
      (PeelRoute.theorem_6_8 layer left right hpositive hproper
        hdimension hleft hright hne).mp hnotPath
    rcases hbadStar with hcorridor | hsmall
    · exact hcorridor
    · exact False.elim (smallFactorStar_not_twoVertexCut layer left right hsmall hcut)

/-- **Proposition 5.3.** In dimension three a pair is a corridor pair iff it is a 2-vertex cut.
This proof is the direct row argument and is independent of Theorem 1.3. -/
theorem proposition_4_3 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (left right : Vertex) (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) :
    layer.Corridor left right ↔ layer.TwoVertexCut left right := by
  constructor
  · exact corridor_implies_twoVertexCut layer left right
  · intro hcut
    obtain ⟨a, b, c, x, y, z, u, v, w, hcapacities,
      ha, hb, hc, hleftEq, hx, hy, hz, hleftSum,
      hrightEq, hu, hv, hw, hrightSum⟩ :=
      planarChart layer left right hdimension hpositive hleft hright
    subst left
    subst right
    by_cases hzero : x = u
    · apply corridor_of_twoVertexCut_same_row layer .view012 [x, y, z]
        [u, v, w] hpositive hproper hdimension hleft hright hne
      · change u = x
        exact hzero.symm
      · exact hcut
    by_cases hone : y = v
    · apply corridor_of_twoVertexCut_same_row layer .view102 [x, y, z]
        [u, v, w] hpositive hproper hdimension hleft hright hne
      · change v = y
        exact hone.symm
      · exact hcut
    by_cases htwo : z = w
    · apply corridor_of_twoVertexCut_same_row layer .view201 [x, y, z]
        [u, v, w] hpositive hproper hdimension hleft hright hne
      · change w = z
        exact htwo.symm
      · exact hcut
    have hgap :
        x + 2 ≤ u ∨ u + 2 ≤ x ∨
        y + 2 ≤ v ∨ v + 2 ≤ y ∨
        z + 2 ≤ w ∨ w + 2 ≤ z := by
      omega
    rcases hgap with hgap | hgap | hgap | hgap | hgap | hgap
    · exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view012 [x, y, z]
          [u, v, w] hpositive hdimension hleft hright
          (by change x + 2 ≤ u; exact hgap)) hcut)
    · have hcut' : layer.TwoVertexCut [u, v, w] [x, y, z] :=
        (twoVertexCut_swap layer [x, y, z] [u, v, w]).mp hcut
      exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view012 [u, v, w]
          [x, y, z] hpositive hdimension hright hleft
          (by change u + 2 ≤ x; exact hgap)) hcut')
    · exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view102 [x, y, z]
          [u, v, w] hpositive hdimension hleft hright
          (by change y + 2 ≤ v; exact hgap)) hcut)
    · have hcut' : layer.TwoVertexCut [u, v, w] [x, y, z] :=
        (twoVertexCut_swap layer [x, y, z] [u, v, w]).mp hcut
      exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view102 [u, v, w]
          [x, y, z] hpositive hdimension hright hleft
          (by change v + 2 ≤ y; exact hgap)) hcut')
    · exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view201 [x, y, z]
          [u, v, w] hpositive hdimension hleft hright
          (by change z + 2 ≤ w; exact hgap)) hcut)
    · have hcut' : layer.TwoVertexCut [u, v, w] [x, y, z] :=
        (twoVertexCut_swap layer [x, y, z] [u, v, w]).mp hcut
      exact False.elim
        ((not_twoVertexCut_of_separated_rows layer .view201 [u, v, w]
          [x, y, z] hpositive hdimension hright hleft
          (by change w + 2 ≤ z; exact hgap)) hcut')

private theorem diamond_corridor :
    ({ capacities := [1, 1, 2], rank := 2 } : BoundedCompositionLayer).Corridor
      [0, 1, 1] [1, 0, 1] := by
  refine ⟨by decide, ?_, ?_, by decide,
    .view201, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · norm_num [IsVertex, vertices, boundedWords]
  · norm_num [IsVertex, vertices, boundedWords]
  intro vertex
  simp only [rowVertices, List.mem_filter, decide_eq_true_eq]
  rw [show ({ capacities := [1, 1, 2], rank := 2 } : BoundedCompositionLayer).vertices =
      [[0, 0, 2], [0, 1, 1], [1, 0, 1], [1, 1, 0]] by decide]
  constructor
  · rintro ⟨hvertex, hcoordinate⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvertex
    rcases hvertex with rfl | rfl | rfl | rfl <;>
      simp_all [coordinate, OrderedPlanarView.rowCoordinate]
  · rintro (rfl | rfl) <;> simp [coordinate, OrderedPlanarView.rowCoordinate]

example :
    ({ capacities := [1, 1, 2], rank := 2 } : BoundedCompositionLayer).Corridor
      [0, 1, 1] [1, 0, 1] :=
  diamond_corridor

example :
    ({ capacities := [1, 1, 2], rank := 2 } : BoundedCompositionLayer).TwoVertexCut
      [0, 1, 1] [1, 0, 1] :=
  corridor_implies_twoVertexCut _ _ _ diamond_corridor

/-- Theorem 7.3 from the row criterion of Corollary 7.1 and the endpoint
characterization in Theorems 1.2 and 1.3. -/
theorem corollary_4_4_of (h : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    layer.HamiltonConnected ↔
      ∀ left right : Vertex, layer.IsVertex left → layer.IsVertex right → left ≠ right →
        ¬ layer.TwoVertexCut left right := by
  constructor
  · intro hconnected left right hleft hright hne hcut
    rcases hcut with
      ⟨first, second, hfirst, hsecond,
        hfirstLeft, hfirstRight, hsecondLeft, hsecondRight, hnotReachable⟩
    exact hnotReachable
      (spanningPath_avoiding_connected layer left right
        (hconnected left right hleft hright hne) first second
        hfirst hsecond hfirstLeft hfirstRight hsecondLeft hsecondRight)
  · intro hnoCut
    by_cases hthree : layer.dimension = 3
    · apply (corollary_2_3_sharp_of h layer hpositive hproper hthree).2
      apply (noInternalTwoRow_iff_no_corridor layer hthree).2
      rintro ⟨left, right, hcorridor⟩
      exact hnoCut left right hcorridor.2.1 hcorridor.2.2.1 hcorridor.2.2.2.1
        ((proposition_4_3 layer hpositive hproper hthree left right
          hcorridor.2.1 hcorridor.2.2.1 hcorridor.2.2.2.1).mp hcorridor)
    · intro left right hleft hright hne
      by_contra hnotPath
      exact hthree
        ((theorem_1_2_short_of h layer left right hpositive hproper hdimension
          hleft hright hne).mp hnotPath).1

/-- **Theorem 7.3.** With at least three bins and a proper sum, a bounded-composition graph is
Hamilton-connected iff no two vertices disconnect it. -/
theorem corollary_4_4 (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    layer.HamiltonConnected ↔
      ∀ left right : Vertex, layer.IsVertex left → layer.IsVertex right → left ≠ right →
        ¬ layer.TwoVertexCut left right :=
  corollary_4_4_of PeelRoute.theorem_6_8 layer hpositive hproper hdimension

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
