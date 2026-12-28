/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.Boundary
import Mathlib.Tactic

/-! # Traversal T2: corridor obstruction necessity -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A unit transfer changes every displayed coordinate by at most one. -/
theorem unitTransfer_coordinate_bounds
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (htransfer : layer.UnitTransfer source target) (index : Nat)
    (hindex : index < layer.dimension) :
    layer.coordinate target index ≤ layer.coordinate source index + 1 ∧
      layer.coordinate source index ≤ layer.coordinate target index + 1 := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htransfer
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  have hindexMem : index ∈ List.range layer.dimension := List.mem_range.mpr hindex
  by_cases hig : index = gain
  · subst index
    constructor <;> omega
  by_cases hil : index = loss
  · subst index
    constructor <;> omega
  have heq : layer.coordinate source index = layer.coordinate target index := by
    have := hother index hindexMem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact (hil (h.resolve_left hig)).elim
    · exact h
  omega

/-- Undirected adjacency changes every displayed coordinate by at most one. -/
theorem adjacent_coordinate_bounds
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hadj : layer.Adjacent source target) (index : Nat)
    (hindex : index < layer.dimension) :
    layer.coordinate target index ≤ layer.coordinate source index + 1 ∧
      layer.coordinate source index ≤ layer.coordinate target index + 1 := by
  rcases hadj.2.2 with h | h
  · exact unitTransfer_coordinate_bounds layer source target h index hindex
  · exact (unitTransfer_coordinate_bounds layer target source h index hindex).symm

/-- Reassemble a displayed planar word from row, column, and residual coordinates. -/
private def planarWord (view : OrderedPlanarView) (row column residual : Nat) : Vertex :=
  match view with
  | .view012 => [row, column, residual]
  | .view021 => [row, residual, column]
  | .view102 => [column, row, residual]
  | .view120 => [residual, row, column]
  | .view201 => [column, residual, row]
  | .view210 => [residual, column, row]

@[simp] private theorem coordinate_planarWord_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (row column residual : Nat) :
    layer.coordinate (planarWord view row column residual) view.rowCoordinate = row := by
  cases view <;> rfl

/-- Every row value between the computed bounds has a concrete layer vertex. -/
theorem exists_vertex_at_planar_row
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hdim : layer.dimension = 3)
    (hlower : layer.rowLower view ≤ row)
    (hupper : row ≤ layer.rowUpper view) :
    ∃ vertex : Vertex,
      layer.IsVertex vertex ∧ layer.coordinate vertex view.rowCoordinate = row := by
  rcases List.length_eq_three.mp hdim with ⟨a, b, c, hcapacities⟩
  let column := layer.columnLower view row
  let residual := layer.rank - row - column
  refine ⟨planarWord view row column residual, ?_, coordinate_planarWord_row ..⟩
  cases view <;>
    simp [IsVertex, vertices, boundedWords, planarWord, column, residual,
      columnLower, rowLower, rowUpper, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hlower hupper ⊢ <;>
    omega

end BoundedCompositionLayer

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

private theorem chain_lies_on_one_side
    {α : Type} {relation : α → α → Prop} (coordinate : α → Nat) (cut : Nat)
    (items : List α) (hchain : items.IsChain relation)
    (havoid : ∀ item, item ∈ items → coordinate item ≠ cut)
    (hlipschitz : ∀ first second, relation first second →
      coordinate second ≤ coordinate first + 1 ∧
        coordinate first ≤ coordinate second + 1) :
    (∀ item, item ∈ items → coordinate item < cut) ∨
      ∀ item, item ∈ items → cut < coordinate item := by
  induction items with
  | nil => exact Or.inl (by simp)
  | cons first tail ih =>
      cases tail with
      | nil =>
          have hne : coordinate first ≠ cut := havoid first (by simp)
          by_cases hside : coordinate first < cut
          · exact Or.inl (by simp [hside])
          · have hside' : cut < coordinate first := by omega
            exact Or.inr (by simp [hside'])
      | cons second rest =>
          have htailChain : (second :: rest).IsChain relation := hchain.tail
          have htailAvoid : ∀ item, item ∈ second :: rest → coordinate item ≠ cut := by
            intro item hitem
            exact havoid item (by simp [hitem])
          have htailSide := ih htailChain htailAvoid
          have hrel : relation first second := hchain.rel
          have hb := hlipschitz first second hrel
          have hfirstNe : coordinate first ≠ cut := havoid first (by simp)
          rcases htailSide with hlow | hhigh
          · left
            intro item hitem
            rcases List.mem_cons.mp hitem with rfl | hitem
            · have hsecond := hlow second (by simp)
              omega
            · exact hlow item hitem
          · right
            intro item hitem
            rcases List.mem_cons.mp hitem with rfl | hitem
            · have hsecond := hhigh second (by simp)
              omega
            · exact hhigh item hitem

private theorem spanning_order_cannot_cross_separator
    {α : Type} {relation : α → α → Prop}
    (coordinate : α → Nat) (cut : Nat)
    (left right below above : α) (order : List α)
    (hleftRight : left ≠ right)
    (hleft : coordinate left = cut) (hright : coordinate right = cut)
    (hbelow : coordinate below < cut) (habove : cut < coordinate above)
    (hbelowMem : below ∈ order) (haboveMem : above ∈ order)
    (hhead : order.head? = some left) (hlast : order.getLast? = some right)
    (hnodup : order.Nodup) (hchain : ListConsecutive relation order)
    (hseparator : ∀ item, item ∈ order → coordinate item = cut →
      item = left ∨ item = right)
    (hlipschitz : ∀ first second, relation first second →
      coordinate second ≤ coordinate first + 1 ∧
        coordinate first ≤ coordinate second + 1) : False := by
  cases order with
  | nil => simp at hhead
  | cons first rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst first
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact hleftRight hlast
      | cons second tail =>
          let rest : List α := second :: tail
          have hrestNe : rest ≠ [] := by simp [rest]
          have hlastRest : rest.getLast? = some right := by
            simpa [rest, List.getLast?_cons_of_ne_nil] using hlast
          have hgetLast : rest.getLast hrestNe = right := by
            apply Option.some.inj
            exact (List.getLast?_eq_getLast_of_ne_nil hrestNe).symm.trans hlastRest
          have hrestNodup : rest.Nodup := by simpa [rest] using hnodup.of_cons
          have happendNodup : (rest.dropLast ++ [right]).Nodup := by
            rw [← hgetLast, List.dropLast_append_getLast hrestNe]
            exact hrestNodup
          have hrightNotMiddle : right ∉ rest.dropLast := by
            intro hrightMem
            exact (List.nodup_append.mp happendNodup).2.2 right hrightMem right
              (by simp) rfl
          have hbelowNeLeft : below ≠ left := by
            intro h
            subst below
            omega
          have hbelowNeRight : below ≠ right := by
            intro h
            subst below
            omega
          have haboveNeLeft : above ≠ left := by
            intro h
            subst above
            omega
          have haboveNeRight : above ≠ right := by
            intro h
            subst above
            omega
          have hbelowRest : below ∈ rest := by
            have : below = left ∨ below ∈ rest := by simpa [rest] using hbelowMem
            exact this.resolve_left hbelowNeLeft
          have haboveRest : above ∈ rest := by
            have : above = left ∨ above ∈ rest := by simpa [rest] using haboveMem
            exact this.resolve_left haboveNeLeft
          have hbelowMiddle : below ∈ rest.dropLast :=
            List.mem_dropLast_of_mem_of_ne_getLast hbelowRest (by simpa [hgetLast])
          have haboveMiddle : above ∈ rest.dropLast :=
            List.mem_dropLast_of_mem_of_ne_getLast haboveRest (by simpa [hgetLast])
          have horderChain : (left :: rest).IsChain relation :=
            (listConsecutive_iff_isChain relation (left :: rest)).mp (by
              simpa [rest] using hchain)
          have hmiddleChain : rest.dropLast.IsChain relation :=
            horderChain.tail.dropLast
          have hmiddleAvoid : ∀ item, item ∈ rest.dropLast → coordinate item ≠ cut := by
            intro item hitem heq
            have hitemRest : item ∈ rest := List.mem_of_mem_dropLast hitem
            rcases hseparator item (by simp [rest, hitemRest]) heq with h | h
            · subst item
              exact hnodup.notMem (by simpa [rest] using hitemRest)
            · subst item
              exact hrightNotMiddle hitem
          rcases chain_lies_on_one_side coordinate cut rest.dropLast hmiddleChain
              hmiddleAvoid hlipschitz with hlow | hhigh
          · exact (Nat.not_lt_of_ge (Nat.le_of_lt habove)) (hlow above haboveMiddle)
          · exact (Nat.not_lt_of_ge (Nat.le_of_lt hbelow)) (hhigh below hbelowMiddle)

/-- Proposition 4.1: deleting the two vertices of a complete internal row
separates nonempty rows on its two sides, so those vertices cannot be the
ends of a spanning path. -/
theorem corridorNecessity : CorridorNecessityStatement := by
  intro layer left right _hpositive _hproper hdimension hleftRight hcorridor hpath
  rcases hcorridor with
    ⟨hcorridorDimension, hleftVertex, hrightVertex, _hcorridorDistinct,
      view, _hview, hsameRow, hinternalLower, hinternalUpper,
      _hrowLength, hcompleteRow⟩
  let cut := layer.coordinate left view.rowCoordinate
  have hrowIndex : view.rowCoordinate < layer.dimension := by
    rw [hdimension]
    cases view <;> decide
  obtain ⟨below, hbelowVertex, hbelowRow⟩ :=
    BoundedCompositionLayer.exists_vertex_at_planar_row layer view (cut - 1)
      hcorridorDimension (by simpa [cut] using (show layer.rowLower view ≤ cut - 1 by omega))
      (by simpa [cut] using (show cut - 1 ≤ layer.rowUpper view by omega))
  obtain ⟨above, haboveVertex, haboveRow⟩ :=
    BoundedCompositionLayer.exists_vertex_at_planar_row layer view (cut + 1)
      hcorridorDimension (by simpa [cut] using (show layer.rowLower view ≤ cut + 1 by omega))
      (by simpa [cut] using (show cut + 1 ≤ layer.rowUpper view by omega))
  have hbelow : layer.coordinate below view.rowCoordinate < cut := by
    rw [hbelowRow]
    dsimp [cut] at hinternalLower ⊢
    omega
  have habove : cut < layer.coordinate above view.rowCoordinate := by
    rw [haboveRow]
    omega
  obtain ⟨order, _hpathLeft, _hpathRight, hhead, hlast, hnodup,
    hconsecutive, hcover⟩ := hpath
  have hbelowMem : below ∈ order := (hcover below).mpr hbelowVertex
  have haboveMem : above ∈ order := (hcover above).mpr haboveVertex
  apply spanning_order_cannot_cross_separator
    (fun vertex => layer.coordinate vertex view.rowCoordinate) cut
    left right below above order hleftRight rfl (by simpa [cut] using hsameRow.symm)
    hbelow habove hbelowMem haboveMem hhead hlast hnodup hconsecutive
  · intro vertex hvertexOrder hvertexRow
    have hvertex : layer.IsVertex vertex := (hcover vertex).mp hvertexOrder
    apply (hcompleteRow vertex).mp
    change vertex ∈ layer.vertices at hvertex
    simp only [BoundedCompositionLayer.rowVertices, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨hvertex, by simpa [cut] using hvertexRow⟩
  · intro first second hadj
    exact BoundedCompositionLayer.adjacent_coordinate_bounds
      layer first second hadj view.rowCoordinate hrowIndex

end BrualdiInterchange.TraversalT2
