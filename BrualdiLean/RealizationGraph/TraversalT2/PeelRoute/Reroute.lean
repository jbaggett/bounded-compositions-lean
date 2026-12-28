/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Statements
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelectedCutTransport
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly

/-!
# Rerouting a spanning path through an edge of an extreme row

This is Lemma 6.4.  The list surgery is separated from the planar geometry:
the first two vertices of the last row force a five-vertex zigzag, and an
adjacent transposition changes its middle into a row edge.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace PeelRoute

open BoundedCompositionLayer

private def PairOn (items : List Vertex) (x y : Vertex) : Prop :=
  ∃ before after : List Vertex,
    items = before ++ x :: y :: after ∨
      items = before ++ y :: x :: after

private theorem pairOn_symm {items : List Vertex} {x y : Vertex}
    (h : PairOn items x y) : PairOn items y x := by
  rcases h with ⟨before, after, hforward | hbackward⟩
  · exact ⟨before, after, Or.inr hforward⟩
  · exact ⟨before, after, Or.inl hbackward⟩

private theorem pairOn_reverse {items : List Vertex} {x y : Vertex}
    (h : PairOn items x y) : PairOn items.reverse x y := by
  rcases h with ⟨before, after, hforward | hbackward⟩
  · refine ⟨after.reverse, before.reverse, Or.inr ?_⟩
    simpa using congrArg List.reverse hforward
  · refine ⟨after.reverse, before.reverse, Or.inl ?_⟩
    simpa using congrArg List.reverse hbackward

private theorem pairOn_map (map : Vertex → Vertex)
    {items : List Vertex} {x y : Vertex} (h : PairOn items x y) :
    PairOn (items.map map) (map x) (map y) := by
  rcases h with ⟨before, after, hforward | hbackward⟩
  · refine ⟨before.map map, after.map map, Or.inl ?_⟩
    simpa using congrArg (List.map map) hforward
  · refine ⟨before.map map, after.map map, Or.inr ?_⟩
    simpa using congrArg (List.map map) hbackward

private theorem pairOn_indices {items : List Vertex} {x y : Vertex}
    (hnodup : items.Nodup) (hpair : PairOn items x y) :
    List.idxOf x items + 1 = List.idxOf y items ∨
      List.idxOf y items + 1 = List.idxOf x items := by
  rcases hpair with ⟨before, after, hforward | hbackward⟩
  · left
    rw [hforward] at hnodup ⊢
    simp only [List.nodup_append, List.nodup_cons] at hnodup
    have hxnot : x ∉ before := by
      intro hx
      exact hnodup.2.2 x hx x (by simp) rfl
    have hynot : y ∉ before := by
      intro hy
      exact hnodup.2.2 y hy y (by simp) rfl
    have hxy : x ≠ y := by
      intro h
      exact hnodup.2.1.1 (by simp [h])
    simp [List.idxOf_append, hxnot, hynot, hxy]
    omega

  · right
    rw [hbackward] at hnodup ⊢
    simp only [List.nodup_append, List.nodup_cons] at hnodup
    have hxnot : x ∉ before := by
      intro hx
      exact hnodup.2.2 x hx x (by simp) rfl
    have hynot : y ∉ before := by
      intro hy
      exact hnodup.2.2 y hy y (by simp) rfl
    have hyx : y ≠ x := by
      intro h
      exact hnodup.2.1.1 (by simp [h])
    simp [List.idxOf_append, hxnot, hynot, hyx]
    omega

private theorem not_head_of_two_pairs
    {items : List Vertex} {x a b : Vertex} (hnodup : items.Nodup)
    (hab : a ≠ b) (hxa : PairOn items x a) (hxb : PairOn items x b) :
    items.head? ≠ some x := by
  intro hhead
  obtain ⟨tail, hitems⟩ := List.head?_eq_some_iff.mp hhead
  have hia := pairOn_indices hnodup hxa
  have hib := pairOn_indices hnodup hxb
  have hamem : a ∈ items := by
    rcases hxa with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hiab : List.idxOf a items ≠ List.idxOf b items := by
    intro heq
    exact hab ((List.idxOf_inj hamem).mp heq)
  rw [hitems] at hia hib hiab
  simp only [List.idxOf_cons_self] at hia hib
  rcases hia with hia | hia <;> rcases hib with hib | hib <;> omega

private theorem not_last_of_two_pairs
    {items : List Vertex} {x a b : Vertex} (hnodup : items.Nodup)
    (hab : a ≠ b) (hxa : PairOn items x a) (hxb : PairOn items x b) :
    items.getLast? ≠ some x := by
  intro hlast
  have hhead : items.reverse.head? = some x := by simpa using hlast
  exact not_head_of_two_pairs (List.nodup_reverse.mpr hnodup) hab
    (pairOn_reverse hxa) (pairOn_reverse hxb) hhead

private theorem pairOn_of_step {items : List Vertex} {x y : Vertex}
    (hxy : ∃ i, ∃ hi : i + 1 < items.length,
      items[i] = x ∧ items[i + 1] = y) :
    PairOn items x y := by
  obtain ⟨i, hi, hix, hiy⟩ := hxy
  refine ⟨items.take i, items.drop (i + 2), Or.inl ?_⟩
  calc
    items = items.take i ++ items.drop i :=
      (List.take_append_drop i items).symm
    _ = items.take i ++ items[i] :: items.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    _ = items.take i ++ items[i] :: items[i + 1] ::
        items.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    _ = items.take i ++ x :: y :: items.drop (i + 2) := by
      rw [hix, hiy]

private theorem pairOn_relation {relation : Vertex → Vertex → Prop}
    (hsymm : Symmetric relation) {items : List Vertex} {x y : Vertex}
    (hchain : items.IsChain relation) (hpair : PairOn items x y) :
    relation x y := by
  rcases hpair with ⟨before, after, hforward | hbackward⟩
  · rw [hforward, List.isChain_append] at hchain
    exact hchain.2.1.rel_head
  · rw [hbackward, List.isChain_append] at hchain
    exact hsymm hchain.2.1.rel_head

private theorem used_neighbor_of_two
    (items : List Vertex) (x a b z : Vertex)
    (hnodup : items.Nodup) (hxmem : x ∈ items)
    (hhead : items.head? ≠ some x) (hlast : items.getLast? ≠ some x)
    (hab : a ≠ b) (hxa : PairOn items x a) (hxb : PairOn items x b)
    (hxz : PairOn items x z) : z = a ∨ z = b := by
  have hxi : List.idxOf x items < items.length :=
    List.idxOf_lt_length_iff.mpr hxmem
  have hpos : 0 < List.idxOf x items := by
    by_contra hzero
    have heq : List.idxOf x items = 0 := by omega
    have hxget := List.getElem_idxOf hxi
    have hdrop := List.drop_eq_getElem_cons hxi
    have hxget0 : items[0] = x := by simpa [heq] using hxget
    have hheadEq : items.head? = some x := by
      simpa [heq, hxget0] using congrArg List.head? hdrop
    exact hhead hheadEq
  have hnotLast : List.idxOf x items + 1 < items.length := by
    by_contra hbound
    have heq : List.idxOf x items + 1 = items.length := by omega
    have hxget := List.getElem_idxOf hxi
    have hidx : items.length - 1 = List.idxOf x items := by omega
    have hlastEq : items.getLast? = some x := by
      rw [List.getLast?_eq_getElem?, hidx]
      exact List.getElem?_eq_some_iff.mpr ⟨hxi, hxget⟩
    exact hlast hlastEq
  have hia := pairOn_indices hnodup hxa
  have hib := pairOn_indices hnodup hxb
  have hiz := pairOn_indices hnodup hxz
  have hamem : a ∈ items := by
    rcases hxa with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hbmem : b ∈ items := by
    rcases hxb with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hzmem : z ∈ items := by
    rcases hxz with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hiab : List.idxOf a items ≠ List.idxOf b items := by
    intro heq
    exact hab ((List.idxOf_inj hamem).mp heq)
  rcases hia with hia | hia <;>
    rcases hib with hib | hib <;>
      rcases hiz with hiz | hiz
  all_goals first
    | exact Or.inl ((List.idxOf_inj hzmem).mp (by omega))
    | exact Or.inr ((List.idxOf_inj hzmem).mp (by omega))
    | omega

private theorem internal_pairs
    (items : List Vertex) (x a b : Vertex)
    (hmem : x ∈ items) (hhead : items.head? ≠ some x)
    (hlast : items.getLast? ≠ some x) (hnodup : items.Nodup)
    (hne : a ≠ b)
    (hneighbors : ∀ z, PairOn items x z → z = a ∨ z = b) :
    PairOn items x a ∧ PairOn items x b := by
  obtain ⟨before, after, hitems⟩ := List.append_of_mem hmem
  have hbefore : before ≠ [] := by
    intro heq
    subst before
    rw [hitems] at hhead
    exact hhead rfl
  have hafter : after ≠ [] := by
    intro heq
    subst after
    rw [hitems] at hlast
    simp at hlast
  let left := before.getLast hbefore
  let before' := before.dropLast
  have hbeforeEq : before = before' ++ [left] :=
    (List.dropLast_append_getLast hbefore).symm
  cases after with
  | nil => exact (hafter rfl).elim
  | cons right after' =>
      rw [hbeforeEq] at hitems
      simp only [List.append_assoc, List.singleton_append] at hitems
      have hleftPair : PairOn items x left := by
        exact ⟨before', right :: after', Or.inr hitems⟩
      have hrightPair : PairOn items x right := by
        refine ⟨before' ++ [left], after', Or.inl ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using hitems
      have hleft := hneighbors left hleftPair
      have hright := hneighbors right hrightPair
      have hlr : left ≠ right := by
        rw [hitems] at hnodup
        simp only [List.nodup_append, List.nodup_cons] at hnodup
        intro heq
        subst right
        exact hnodup.2.1.1 (by simp)
      rcases hleft with hla | hlb <;> rcases hright with hra | hrb
      · exact (hlr (hla.trans hra.symm)).elim
      · exact ⟨hla ▸ hleftPair, hrb ▸ hrightPair⟩
      · exact ⟨hra ▸ hrightPair, hlb ▸ hleftPair⟩
      · exact (hlr (hlb.trans hrb.symm)).elim

private theorem swap_chain {relation : Vertex → Vertex → Prop}
    (items : List Vertex) (x y a b : Vertex)
    (hnodup : items.Nodup) (hchain : items.IsChain relation)
    (hxmem : x ∈ items) (hymem : y ∈ items)
    (hxhead : items.head? ≠ some x) (hxlast : items.getLast? ≠ some x)
    (hyhead : items.head? ≠ some y) (hylast : items.getLast? ≠ some y)
    (hay : a ≠ y) (hxb : x ≠ b) (hax : a ≠ x) (hby : b ≠ y)
    (hxa : PairOn items x a) (hxy : PairOn items x y)
    (hyb : PairOn items y b) (hsymm : Symmetric relation)
    (hnewLeft : relation a y) (hnewMiddle : relation y x)
    (hnewRight : relation x b) :
    (items.map (Equiv.swap x y)).IsChain relation := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i + 1 < items.length := by simpa using hi
  have horiginal := hchain.getElem i hi'
  generalize hfirst : items[i] = first
  generalize hsecond : items[i + 1] = second
  have hpair : PairOn items first second := by
    apply pairOn_of_step
    exact ⟨i, hi', hfirst, hsecond⟩
  have horiginal' : relation first second := by
    simpa only [hfirst, hsecond] using horiginal
  simp only [List.getElem_map]
  rw [hfirst, hsecond]
  by_cases hfirstX : first = x
  · have hpairX : PairOn items x second := hfirstX ▸ hpair
    by_cases hsecondY : second = y
    · rw [hfirstX, hsecondY, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
      exact hnewMiddle
    · have hsecond : second = a ∨ second = y :=
        used_neighbor_of_two items x a y second hnodup hxmem hxhead hxlast
          hay hxa hxy hpairX
      rcases hsecond with hsecondA | hsecondY'
      · rw [hfirstX, hsecondA, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hax hay]
        exact hsymm hnewLeft
      · exact (hsecondY hsecondY').elim
  · by_cases hfirstY : first = y
    · have hpairY : PairOn items y second := hfirstY ▸ hpair
      by_cases hsecondX : second = x
      · rw [hfirstY, hsecondX, Equiv.swap_apply_right,
          Equiv.swap_apply_left]
        exact hsymm hnewMiddle
      · have hsecond : second = x ∨ second = b :=
          used_neighbor_of_two items y x b second hnodup hymem hyhead hylast
            hxb (pairOn_symm hxy) hyb hpairY
        rcases hsecond with hsecondX' | hsecondB
        · exact (hsecondX hsecondX').elim
        · rw [hfirstY, hsecondB, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hxb.symm hby]
          exact hnewRight
    · by_cases hsecondX : second = x
      · have hpairX : PairOn items x first :=
          pairOn_symm (hsecondX ▸ hpair)
        have hfirst : first = a ∨ first = y :=
          used_neighbor_of_two items x a y first hnodup hxmem hxhead hxlast
            hay hxa hxy hpairX
        rcases hfirst with hfirstA | hfirstY'
        · rw [hfirstA, hsecondX,
            Equiv.swap_apply_of_ne_of_ne hax hay,
            Equiv.swap_apply_left]
          exact hnewLeft
        · exact (hfirstY hfirstY').elim
      · by_cases hsecondY : second = y
        · have hpairY : PairOn items y first :=
            pairOn_symm (hsecondY ▸ hpair)
          have hfirst : first = x ∨ first = b :=
            used_neighbor_of_two items y x b first hnodup hymem hyhead hylast
              hxb (pairOn_symm hxy) hyb hpairY
          rcases hfirst with hfirstX' | hfirstB
          · exact (hfirstX hfirstX').elim
          · rw [hfirstB, hsecondY,
              Equiv.swap_apply_of_ne_of_ne hxb.symm hby,
              Equiv.swap_apply_right]
            exact hsymm hnewRight
        · rw [Equiv.swap_apply_of_ne_of_ne hfirstX hfirstY,
            Equiv.swap_apply_of_ne_of_ne hsecondX hsecondY]
          exact horiginal'

def rowWord (layer : BoundedCompositionLayer)
    (row column : Nat) : Vertex :=
  [row, column, layer.rank - row - column]

@[simp] theorem coordinate_rowWord_zero
    (layer : BoundedCompositionLayer) (row column : Nat) :
    layer.coordinate (rowWord layer row column) 0 = row := by
  simp [rowWord, coordinate]

@[simp] theorem coordinate_rowWord_one
    (layer : BoundedCompositionLayer) (row column : Nat) :
    layer.coordinate (rowWord layer row column) 1 = column := by
  simp [rowWord, coordinate]

theorem rowWord_isVertex
    (layer : BoundedCompositionLayer) (row column : Nat)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row ≤ layer.rowUpper .view012)
    (hcolumnLower : layer.columnLower .view012 row ≤ column)
    (hcolumnUpper : column ≤ layer.columnUpper .view012 row) :
    layer.IsVertex (rowWord layer row column) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  apply (isVertex_iff_of_three_capacities layer
    (rowWord layer row column) a b c hcapacities).2
  simp [rowLower, rowUpper, columnLower, columnUpper, capacity,
    hcapacities, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hrowLower hrowUpper
  simp [columnLower, columnUpper, capacity, hcapacities,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hcolumnLower hcolumnUpper
  refine ⟨row, hrowUpper.1, column, ?_,
    layer.rank - row - column, ?_, rfl, ?_⟩
  · exact hcolumnUpper.1
  · omega
  · omega

theorem eq_rowWord_of_coordinates
    (layer : BoundedCompositionLayer) (word : Vertex) (row column : Nat)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hrow : layer.coordinate word 0 = row)
    (hcolumn : layer.coordinate word 1 = column) :
    word = rowWord layer row column := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [coordinate] at hrow hcolumn
  simp [rowWord, hrow, hcolumn]
  omega

private theorem unitTransfer_of_coordinate_data
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (gain loss : Nat) (hgain : gain < layer.dimension)
    (hloss : loss < layer.dimension) (hne : gain ≠ loss)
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

theorem adjacent_of_planar_delta
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hdelta :
      (layer.coordinate source 0 = layer.coordinate target 0 ∧
        (layer.coordinate source 1 + 1 = layer.coordinate target 1 ∨
          layer.coordinate target 1 + 1 = layer.coordinate source 1)) ∨
      (layer.coordinate source 0 + 1 = layer.coordinate target 0 ∧
        (layer.coordinate target 1 = layer.coordinate source 1 ∨
          layer.coordinate target 1 + 1 = layer.coordinate source 1)) ∨
      (layer.coordinate target 0 + 1 = layer.coordinate source 0 ∧
        (layer.coordinate source 1 = layer.coordinate target 1 ∨
          layer.coordinate source 1 + 1 = layer.coordinate target 1))) :
    layer.Adjacent source target := by
  refine ⟨hsource, htarget, ?_⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer source a b c hcapacities).1
      hsource with ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, rfl, hsum₁⟩
  rcases (isVertex_iff_of_three_capacities layer target a b c hcapacities).1
      htarget with ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, rfl, hsum₂⟩
  simp [coordinate] at hdelta
  rcases hdelta with hsame | hup | hdown
  · rcases hsame with ⟨hrow, hcolumn | hcolumn⟩
    · left
      refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] 1 2 (by omega) (by omega) (by omega)
        hcolumn.symm (by simp [coordinate]; omega) ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega
    · right
      refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] 1 2 (by omega) (by omega) (by omega)
        hcolumn.symm (by simp [coordinate]; omega) ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega
  · left
    rcases hup with ⟨hrow, hcolumn | hcolumn⟩
    · refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] 0 2 (by omega) (by omega) (by omega)
        hrow.symm (by simp [coordinate]; omega) ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega
    · refine unitTransfer_of_coordinate_data layer [x₁, y₁, z₁]
        [x₂, y₂, z₂] 0 1 (by omega) (by omega) (by omega)
        hrow.symm hcolumn.symm ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega
  · right
    rcases hdown with ⟨hrow, hcolumn | hcolumn⟩
    · refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] 0 2 (by omega) (by omega) (by omega)
        hrow.symm (by simp [coordinate]; omega) ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega
    · refine unitTransfer_of_coordinate_data layer [x₂, y₂, z₂]
        [x₁, y₁, z₁] 0 1 (by omega) (by omega) (by omega)
        hrow.symm hcolumn.symm ?_
      intro current hcurrent
      rw [hdimension] at hcurrent
      interval_cases current <;> simp [coordinate] <;> omega

private theorem rerouting_zero
    (layer : BoundedCompositionLayer) (u v : Vertex) (order : List Vertex)
    (hthree : ProperThreeBin layer)
    (htwo : ∃ x y : Vertex, layer.IsVertex x ∧ layer.IsVertex y ∧ x ≠ y ∧
      layer.coordinate x 0 = layer.t1 0 ∧
      layer.coordinate y 0 = layer.t1 0)
    (horder : layer.SpanningPathOrder u v order)
    (hu : layer.coordinate u 0 ≠ layer.t1 0)
    (hv : layer.coordinate v 0 ≠ layer.t1 0) :
    ∃ (order' : List Vertex) (x y : Vertex),
      layer.SpanningPathOrder u v order' ∧
      layer.coordinate x 0 = layer.t1 0 ∧
      layer.coordinate y 0 = layer.t1 0 ∧
      layer.Adjacent x y ∧ UsesEdge order' x y := by
  rcases hthree with ⟨hpositive, hproper, hdimension⟩
  rcases htwo with ⟨w₀, w₁, hw₀, hw₁, hwne, hw₀row, hw₁row⟩
  let top := layer.t1 0
  let lower := layer.columnLower .view012 top
  let upper := layer.columnUpper .view012 top
  have hw₀bounds := isVertex_planar_bounds layer .view012 w₀ hdimension hw₀
  have hw₁bounds := isVertex_planar_bounds layer .view012 w₁ hdimension hw₁
  have hwcolumns : layer.coordinate w₀ 1 ≠ layer.coordinate w₁ 1 := by
    intro hequal
    apply hwne
    have hw₀eq := eq_rowWord_of_coordinates layer w₀ (layer.t1 0)
      (layer.coordinate w₀ 1) hdimension hw₀ hw₀row rfl
    have hw₁eq := eq_rowWord_of_coordinates layer w₁ (layer.t1 0)
      (layer.coordinate w₁ 1) hdimension hw₁ hw₁row rfl
    rw [hw₀eq, hw₁eq, hequal]
  have hlowerUpper : lower < upper := by
    dsimp [lower, upper, top]
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, hw₀row, hw₁row] at hw₀bounds hw₁bounds
    omega
  let p₀ := rowWord layer top lower
  let p₁ := rowWord layer top (lower + 1)
  let q₀ := rowWord layer (top - 1) lower
  let q₁ := rowWord layer (top - 1) (lower + 1)
  let q₂ := rowWord layer (top - 1) (lower + 2)
  have htopBounds : layer.rowLower .view012 ≤ top ∧
      top ≤ layer.rowUpper .view012 := by
    constructor
    · simpa only [top, hw₀row, OrderedPlanarView.rowCoordinate] using
        hw₀bounds.1
    · simpa only [top, hw₀row, OrderedPlanarView.rowCoordinate] using
        hw₀bounds.2.1
  have hp₀ : layer.IsVertex p₀ := by
    apply rowWord_isVertex layer top lower hdimension htopBounds.1 htopBounds.2
    · exact le_rfl
    · exact le_of_lt hlowerUpper
  have hp₁ : layer.IsVertex p₁ := by
    apply rowWord_isVertex layer top (lower + 1) hdimension
      htopBounds.1 htopBounds.2
    · omega
    · exact hlowerUpper
  have hpne : p₀ ≠ p₁ := by
    intro h
    have := congrArg (fun word => layer.coordinate word 1) h
    simp [p₀, p₁] at this
  have hpedge : layer.Adjacent p₀ p₁ := by
    apply adjacent_of_planar_delta layer p₀ p₁ hdimension hp₀ hp₁
    left
    simp [p₀, p₁]
  by_cases halready : ∃ x y : Vertex,
      layer.IsVertex x ∧ layer.IsVertex y ∧ x ≠ y ∧
      layer.coordinate x 0 = layer.t1 0 ∧
      layer.coordinate y 0 = layer.t1 0 ∧
      layer.Adjacent x y ∧ PairOn order x y
  · rcases halready with ⟨x, y, hx, hy, hxy, hxrow, hyrow, hadj, hedge⟩
    exact ⟨order, x, y, horder, hxrow, hyrow, hadj,
      by simpa [PairOn, UsesEdge] using hedge⟩
  have hp₀mem : p₀ ∈ order := (horder.2.2.2.2.2.2 p₀).2 hp₀
  have hp₁mem : p₁ ∈ order := (horder.2.2.2.2.2.2 p₁).2 hp₁
  have hp₀head : order.head? ≠ some p₀ := by
    intro h
    rw [horder.2.2.1] at h
    have heq : u = p₀ := Option.some.inj h
    exact hu (by simpa [top, p₀, heq])
  have hp₁head : order.head? ≠ some p₁ := by
    intro h
    rw [horder.2.2.1] at h
    have heq : u = p₁ := Option.some.inj h
    exact hu (by simpa [top, p₁, heq])
  have hp₀last : order.getLast? ≠ some p₀ := by
    intro h
    rw [horder.2.2.2.1] at h
    have heq : v = p₀ := Option.some.inj h
    exact hv (by simpa [top, p₀, heq])
  have hp₁last : order.getLast? ≠ some p₁ := by
    intro h
    rw [horder.2.2.2.1] at h
    have heq : v = p₁ := Option.some.inj h
    exact hv (by simpa [top, p₁, heq])
  have htopPositive : 0 < top := by
    have hcap : 0 < layer.capacity 0 := hpositive ⟨0, by omega⟩
    simp [top, t1, hcap, hproper.1]
  have neighbor_at (p : Vertex) (column : Nat)
      (hp : layer.IsVertex p)
      (hprow : layer.coordinate p 0 = top)
      (hpcolumn : layer.coordinate p 1 = column)
      (z : Vertex) (hzpair : PairOn order p z) :
      z = rowWord layer (top - 1) column ∨
        z = rowWord layer (top - 1) (column + 1) := by
    have hadj := pairOn_relation (fun _ _ h => adjacent_symm_t2 h)
      ((listConsecutive_iff_isChain_t2 _ _).1 horder.2.2.2.2.2.1) hzpair
    have hz := hadj.2.1
    have hzrowUpper :=
      (isVertex_planar_bounds layer .view012 z hdimension hz).2.1
    have hdelta := adjacent_planar_delta layer .view012 p z hdimension hadj
    rcases hdelta with hsame | hup | hdown
    · simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hsame
      have hzrow : layer.coordinate z 0 = layer.t1 0 := by
        simpa [top] using hsame.1.symm.trans hprow
      have hpTop : layer.coordinate p 0 = layer.t1 0 := by simpa [top] using hprow
      have hpz : p ≠ z := by
        intro heq
        subst z
        rcases pairOn_indices horder.2.2.2.2.1 hzpair with h | h <;> omega
      exact (halready ⟨p, z, hp, hz, hpz, hpTop, hzrow, hadj, hzpair⟩).elim
    · simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hup
      have : layer.coordinate z 0 ≤ top := by
        simp only [OrderedPlanarView.rowCoordinate] at hzrowUpper
        have htopUpper : top = layer.rowUpper .view012 := by
          dsimp [top]
          rw [t1_eq_coordinateMaximum,
            coordinateMaximum_eq_rowUpper layer 0 (by omega)]
          rfl
        simpa [htopUpper] using hzrowUpper
      omega
    · simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate] at hdown
      have hzrow : layer.coordinate z 0 = top - 1 := by omega
      rcases hdown.2 with hcolumn | hcolumn
      · left
        apply eq_rowWord_of_coordinates layer z (top - 1) column hdimension hz hzrow
        omega
      · right
        apply eq_rowWord_of_coordinates layer z (top - 1) (column + 1)
          hdimension hz hzrow
        omega
  have hp₀pairs := internal_pairs order p₀ q₀ q₁ hp₀mem hp₀head hp₀last
    horder.2.2.2.2.1 (by
      intro h
      have := congrArg (fun word => layer.coordinate word 1) h
      simp [q₀, q₁] at this) (by
        intro z hz
        simpa [p₀, q₀, q₁] using
          neighbor_at p₀ lower hp₀ rfl rfl z hz)
  have hp₁pairs := internal_pairs order p₁ q₁ q₂ hp₁mem hp₁head hp₁last
    horder.2.2.2.2.1 (by
      intro h
      have := congrArg (fun word => layer.coordinate word 1) h
      simp [q₁, q₂] at this) (by
        intro z hz
        simpa [p₁, q₁, q₂, Nat.add_assoc] using
          neighbor_at p₁ (lower + 1) hp₁ rfl rfl z hz)
  have hq₀mem : q₀ ∈ order := by
    rcases hp₀pairs.1 with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hq₁mem : q₁ ∈ order := by
    rcases hp₀pairs.2 with ⟨pre, post, h | h⟩ <;> rw [h] <;> simp
  have hq₀ : layer.IsVertex q₀ := (horder.2.2.2.2.2.2 q₀).1 hq₀mem
  have hq₁ : layer.IsVertex q₁ := (horder.2.2.2.2.2.2 q₁).1 hq₁mem
  have hq₀q₁ : layer.Adjacent q₀ q₁ := by
    apply adjacent_of_planar_delta layer q₀ q₁ hdimension hq₀ hq₁
    left
    simp [q₀, q₁]
  have hp₀q₁ : layer.Adjacent p₀ q₁ :=
    pairOn_relation (fun _ _ h => adjacent_symm_t2 h)
      ((listConsecutive_iff_isChain_t2 _ _).1 horder.2.2.2.2.2.1)
      hp₀pairs.2
  have hq₀p₀ : q₀ ≠ p₀ := by
    intro h
    have := congrArg (fun word => layer.coordinate word 0) h
    simp [q₀, p₀] at this
    omega
  have hp₀q₁ne : p₀ ≠ q₁ := by
    intro h
    have := congrArg (fun word => layer.coordinate word 0) h
    simp [q₁, p₀] at this
    omega
  have hp₀p₁ne := hpne
  have hq₀q₁ne : q₀ ≠ q₁ := by
    intro h
    have := congrArg (fun word => layer.coordinate word 1) h
    simp [q₀, q₁] at this
  have hp₁q₁ne : p₁ ≠ q₁ := by
    intro h
    have := congrArg (fun word => layer.coordinate word 0) h
    simp [q₁, p₁] at this
    omega
  let order' := order.map (Equiv.swap p₀ q₁)
  have hq₁head : order.head? ≠ some q₁ :=
    not_head_of_two_pairs horder.2.2.2.2.1 hpne
      (pairOn_symm hp₀pairs.2) (pairOn_symm hp₁pairs.1)
  have hq₁last : order.getLast? ≠ some q₁ :=
    not_last_of_two_pairs horder.2.2.2.2.1 hpne
      (pairOn_symm hp₀pairs.2) (pairOn_symm hp₁pairs.1)
  have hchain' : ListConsecutive layer.Adjacent order' := by
    apply (listConsecutive_iff_isChain_t2 _ _).2
    apply swap_chain order p₀ q₁ q₀ p₁ horder.2.2.2.2.1
      ((listConsecutive_iff_isChain_t2 _ _).1 horder.2.2.2.2.2.1)
      hp₀mem hq₁mem hp₀head hp₀last
    · exact hq₁head
    · exact hq₁last
    · exact hq₀q₁ne
    · exact hp₀p₁ne
    · exact hq₀p₀
    · exact hp₁q₁ne
    · exact hp₀pairs.1
    · exact hp₀pairs.2
    · exact pairOn_symm hp₁pairs.1
    · exact fun _ _ h => adjacent_symm_t2 h
    · exact hq₀q₁
    · exact adjacent_symm_t2 hp₀q₁
    · exact hpedge
  have horder' : layer.SpanningPathOrder u v order' := by
    refine ⟨horder.1, horder.2.1, ?_, ?_, ?_, hchain', ?_⟩
    · have hup : u ≠ p₀ := by
        intro h
        exact hu (by simpa [top, p₀, h])
      have huq : u ≠ q₁ := by
        intro h
        apply hq₁head
        simpa [h] using horder.2.2.1
      simp [order', List.head?_map, horder.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hup huq]
    · have hvp : v ≠ p₀ := by
        intro h
        exact hv (by simpa [top, p₀, h])
      have hvq : v ≠ q₁ := by
        intro h
        apply hq₁last
        simpa [h] using horder.2.2.2.1
      simp [order', List.getLast?_map, horder.2.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hvp hvq]
    · exact horder.2.2.2.2.1.map (Equiv.swap p₀ q₁).injective
    · intro z
      constructor
      · intro hz
        rcases List.mem_map.mp hz with ⟨original, horiginal, rfl⟩
        by_cases hop : original = p₀
        · simpa only [hop, Equiv.swap_apply_left, IsVertex] using hq₁
        by_cases hoq : original = q₁
        · simpa only [hoq, Equiv.swap_apply_right, IsVertex] using hp₀
        · simpa [Equiv.swap_apply_of_ne_of_ne hop hoq] using
            (horder.2.2.2.2.2.2 original).1 horiginal
      · intro hz
        have hzmem := (horder.2.2.2.2.2.2 ((Equiv.swap p₀ q₁) z)).2 (by
          by_cases hzp : z = p₀
          · simpa only [hzp, Equiv.swap_apply_left, IsVertex] using hq₁
          by_cases hzq : z = q₁
          · simpa only [hzq, Equiv.swap_apply_right, IsVertex] using hp₀
          · simpa [Equiv.swap_apply_of_ne_of_ne hzp hzq] using hz)
        exact List.mem_map.mpr ⟨(Equiv.swap p₀ q₁) z, hzmem, by simp⟩
  have hedge' : PairOn order' p₀ p₁ := by
    have hmapped := pairOn_map (Equiv.swap p₀ q₁) hp₁pairs.1
    apply pairOn_symm
    simpa [order', Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hp₀p₁ne.symm hp₁q₁ne] using hmapped
  exact ⟨order', p₀, p₁, horder', by simp [p₀, top], by simp [p₁, top],
    hpedge, by simpa [PairOn, UsesEdge] using hedge'⟩

private def rowView : Nat → OrderedPlanarView
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem rowView_index (i : Nat) (hi : i < 3) :
    (rowView i).toDisplayedIndex 0 = i := by
  interval_cases i <;> rfl

private theorem t1_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).t1 index =
      layer.t1 (view.toDisplayedIndex index) := by
  simp [t1, capacity_permute_index layer view index hindex]

/-- Lemma 6.4: an extreme-row edge can be put onto the spanning path. -/
theorem rerouting : ReroutingStatement := by
  intro layer i u v order hthree hi htwo horder hu hv
  let view := rowView i
  let iso := permuteGraphIso layer view hthree.2.2
  have hmapTwo : ∃ x y : Vertex,
      (layer.permute view).IsVertex x ∧
      (layer.permute view).IsVertex y ∧ x ≠ y ∧
      (layer.permute view).coordinate x 0 = (layer.permute view).t1 0 ∧
      (layer.permute view).coordinate y 0 = (layer.permute view).t1 0 := by
    rcases htwo with ⟨x, y, hx, hy, hne, hxrow, hyrow⟩
    refine ⟨iso.map x, iso.map y, iso.map_vertex x hx, iso.map_vertex y hy, ?_, ?_, ?_⟩
    · intro heq
      have := congrArg iso.inv heq
      exact hne (by
        simpa [iso.left_inv x hx, iso.left_inv y hy] using this)
    · change (layer.permute view).coordinate (view.permuteWord x) 0 = _
      rw [coordinate_permuteWord layer view x 0 (by omega),
        t1_permute_index layer view 0 (by omega), rowView_index i hi]
      exact hxrow
    · change (layer.permute view).coordinate (view.permuteWord y) 0 = _
      rw [coordinate_permuteWord layer view y 0 (by omega),
        t1_permute_index layer view 0 (by omega), rowView_index i hi]
      exact hyrow
  have hmapThree : ProperThreeBin (layer.permute view) :=
    ⟨permute_positiveCapacities layer view hthree.2.2 hthree.1,
      permute_properRank layer view hthree.2.2 hthree.2.1, by simp⟩
  have hmapOrder := LayerGraphIso.spanningPathOrder iso u v order horder
  have hmapU : (layer.permute view).coordinate (iso.map u) 0 ≠
      (layer.permute view).t1 0 := by
    change (layer.permute view).coordinate (view.permuteWord u) 0 ≠ _
    rw [coordinate_permuteWord layer view u 0 (by omega),
      t1_permute_index layer view 0 (by omega), rowView_index i hi]
    exact hu
  have hmapV : (layer.permute view).coordinate (iso.map v) 0 ≠
      (layer.permute view).t1 0 := by
    change (layer.permute view).coordinate (view.permuteWord v) 0 ≠ _
    rw [coordinate_permuteWord layer view v 0 (by omega),
      t1_permute_index layer view 0 (by omega), rowView_index i hi]
    exact hv
  rcases rerouting_zero (layer.permute view) (iso.map u) (iso.map v)
      (order.map iso.map) hmapThree hmapTwo hmapOrder hmapU hmapV with
    ⟨mappedOrder, x, y, hmapped, hxrow, hyrow, hxy, hedge⟩
  let pulledOrder := mappedOrder.map iso.symm.map
  let pulledX := iso.symm.map x
  let pulledY := iso.symm.map y
  have hx := hxy.1
  have hy := hxy.2.1
  have hpulled := LayerGraphIso.spanningPathOrder iso.symm
    (iso.map u) (iso.map v) mappedOrder hmapped
  have hleft : iso.inv (iso.map u) = u := iso.left_inv u horder.1
  have hright : iso.inv (iso.map v) = v := iso.left_inv v horder.2.1
  change iso.symm.map (iso.map u) = u at hleft
  change iso.symm.map (iso.map v) = v at hright
  refine ⟨pulledOrder, pulledX, pulledY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hleft, hright] at hpulled
    exact hpulled
  · have hrestore := view.permuteWord_restoreWord x
      ((layer.permute view).isVertex_length x hx)
    have hcoord := coordinate_permuteWord layer view (iso.inv x) 0 (by omega)
    simp only [iso, permuteGraphIso] at hrestore hcoord
    rw [hrestore, hxrow, t1_permute_index layer view 0 (by omega),
      rowView_index i hi] at hcoord
    exact hcoord.symm
  · have hrestore := view.permuteWord_restoreWord y
      ((layer.permute view).isVertex_length y hy)
    have hcoord := coordinate_permuteWord layer view (iso.inv y) 0 (by omega)
    simp only [iso, permuteGraphIso] at hrestore hcoord
    rw [hrestore, hyrow, t1_permute_index layer view 0 (by omega),
      rowView_index i hi] at hcoord
    exact hcoord.symm
  · exact (iso.adjacent_iff (iso.inv x) (iso.inv y)
      (iso.inv_vertex x hx) (iso.inv_vertex y hy)).1 (by
        simpa [iso.right_inv x hx, iso.right_inv y hy] using hxy)
  · change PairOn pulledOrder pulledX pulledY
    exact pairOn_map iso.symm.map
      (by simpa [PairOn, UsesEdge] using hedge)

end PeelRoute

end BrualdiInterchange.TraversalT2
