/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSymmetry
import Mathlib.Tactic

/-! # Traversal T2: zero-capacity deletion and planar degeneracies -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

theorem eraseZeroCoordinates_forall₂ {capacities word : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) word capacities) :
    List.Forall₂ (· ≤ ·) (eraseZeroCoordinates capacities word)
      (capacities.filter fun capacity => decide (0 < capacity)) := by
  induction hbounded with
  | nil => simp [eraseZeroCoordinates]
  | @cons entry capacity word capacities hentry htail ih =>
      by_cases hzero : capacity = 0
      · subst capacity
        simp [eraseZeroCoordinates, ih]
      · have hpositive : 0 < capacity := Nat.pos_of_ne_zero hzero
        simp [eraseZeroCoordinates, hzero, hpositive, hentry, ih]

theorem eraseZeroCoordinates_sum {capacities word : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) word capacities) :
    (eraseZeroCoordinates capacities word).sum = word.sum := by
  induction hbounded with
  | nil => simp [eraseZeroCoordinates]
  | @cons entry capacity word capacities hentry htail ih =>
      by_cases hzero : capacity = 0
      · subst capacity
        have hentryZero : entry = 0 := by omega
        simp [eraseZeroCoordinates, hentryZero, ih]
      · simp [eraseZeroCoordinates, hzero, ih]

theorem filter_positive_sum (capacities : List Nat) :
    (capacities.filter fun capacity => decide (0 < capacity)).sum =
      capacities.sum := by
  induction capacities with
  | nil => simp
  | cons capacity capacities ih =>
      by_cases hzero : capacity = 0
      · subst capacity
        simp [ih]
      · have hpositive : 0 < capacity := Nat.pos_of_ne_zero hzero
        simp [hpositive, ih]

theorem eraseZeroCoordinates_injective_of_forall₂
    (capacities first second : List Nat)
    (hfirst : List.Forall₂ (· ≤ ·) first capacities)
    (hsecond : List.Forall₂ (· ≤ ·) second capacities)
    (hequal : eraseZeroCoordinates capacities first =
      eraseZeroCoordinates capacities second) :
    first = second := by
  induction capacities generalizing first second with
  | nil =>
      have hfirstLength := hfirst.length_eq
      have hsecondLength := hsecond.length_eq
      simp only [List.length_nil] at hfirstLength hsecondLength
      exact List.eq_nil_of_length_eq_zero hfirstLength |>.trans
        (List.eq_nil_of_length_eq_zero hsecondLength).symm
  | cons capacity capacities ih =>
      cases first with
      | nil => simp at hfirst
      | cons firstEntry firstTail =>
          cases second with
          | nil => simp at hsecond
          | cons secondEntry secondTail =>
              rw [List.forall₂_cons] at hfirst hsecond
              by_cases hzero : capacity = 0
              · have hfirstZero : firstEntry = 0 := by omega
                have hsecondZero : secondEntry = 0 := by omega
                simp only [eraseZeroCoordinates, hzero] at hequal
                rw [hfirstZero, hsecondZero,
                  ih firstTail secondTail hfirst.2 hsecond.2 hequal]
              · simp [eraseZeroCoordinates, hzero] at hequal
                rw [hequal.1,
                  ih firstTail secondTail hfirst.2 hsecond.2 hequal.2]

theorem forall₂_sum_le {first second : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) first second) :
    first.sum ≤ second.sum := by
  induction hbounded with
  | nil => simp
  | cons hentry _ ih =>
      simp only [List.sum_cons]
      omega

theorem eq_map_zero_of_forall₂_sum_eq_zero
    {word capacities : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) word capacities)
    (hsum : word.sum = 0) :
    word = capacities.map fun _ => 0 := by
  induction hbounded with
  | nil => rfl
  | @cons entry capacity word capacities hentry htail ih =>
      simp only [List.sum_cons] at hsum
      have hentryZero : entry = 0 := by omega
      have htailSum : word.sum = 0 := by omega
      simp [hentryZero, ih htailSum]

theorem eq_of_forall₂_sum_eq_sum {word capacities : List Nat}
    (hbounded : List.Forall₂ (· ≤ ·) word capacities)
    (hsum : word.sum = capacities.sum) :
    word = capacities := by
  induction hbounded with
  | nil => rfl
  | @cons entry capacity word capacities hentry htail ih =>
      simp only [List.sum_cons] at hsum
      have htailLe := forall₂_sum_le htail
      have hentryEq : entry = capacity := by omega
      have htailSum : word.sum = capacities.sum := by omega
      simp [hentryEq, ih htailSum]

theorem map_zero_forall₂ (capacities : List Nat) :
    List.Forall₂ (· ≤ ·) (capacities.map fun _ => 0) capacities := by
  induction capacities with
  | nil => simp
  | cons capacity capacities ih =>
      exact List.Forall₂.cons (Nat.zero_le capacity) ih

private theorem listConsecutive_iff_isChain {α : Type}
    (relation : α → α → Prop) (items : List α) :
    ListConsecutive relation items ↔ items.IsChain relation := by
  induction items with
  | nil => simp [ListConsecutive]
  | cons first tail ih =>
      cases tail with
      | nil => simp [ListConsecutive]
      | cons second rest =>
          simp only [ListConsecutive, List.isChain_cons_cons, ih]

theorem eq_take_append_two_getElem_drop {α : Type} (items : List α)
    (index : Nat) (hnext : index + 1 < items.length) :
    items = items.take index ++
      items[index] :: items[index + 1] :: items.drop (index + 2) := by
  have hcurrent : index < items.length := by omega
  calc
    items = items.take index ++ items.drop index :=
      (List.take_append_drop index items).symm
    _ = items.take index ++ items[index] :: items.drop (index + 1) := by
      rw [List.cons_getElem_drop_succ (h := hcurrent)]
    _ = items.take index ++
        items[index] :: items[index + 1] :: items.drop (index + 2) := by
      rw [List.cons_getElem_drop_succ (h := hnext)]

namespace BoundedCompositionLayer

theorem isSingleton_of_unique_vertex (layer : BoundedCompositionLayer)
    (unique : Vertex) (hunique : layer.IsVertex unique)
    (hall : ∀ word : Vertex, layer.IsVertex word → word = unique) :
    layer.IsSingleton := by
  refine ⟨unique, ?_⟩
  have hnodup := layer.vertices_nodup
  change unique ∈ layer.vertices at hunique
  cases hequal : layer.vertices with
  | nil =>
      rw [hequal] at hunique
      simp at hunique
  | cons first tail =>
      have hfirstVertex : layer.IsVertex first := by
        change first ∈ layer.vertices
        rw [hequal]
        simp
      have hfirst : first = unique := hall first hfirstVertex
      have htail : tail = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro word hword
        have hwordVertex : layer.IsVertex word := by
          change word ∈ layer.vertices
          rw [hequal]
          simp [hword]
        have hwordEq : word = unique := hall word hwordVertex
        rw [hequal] at hnodup
        simp only [List.nodup_cons] at hnodup
        exact hnodup.1 (by simpa [hfirst, hwordEq] using hword)
      simp [hfirst, htail]

theorem isVertex_zeroWord (layer : BoundedCompositionLayer)
    (hrank : layer.rank = 0) :
    layer.IsVertex (layer.capacities.map fun _ => 0) := by
  rw [isVertex_iff_forall₂]
  constructor
  · exact map_zero_forall₂ layer.capacities
  · simp [hrank]

theorem isSingleton_of_rank_eq_zero (layer : BoundedCompositionLayer)
    (hrank : layer.rank = 0) :
    layer.IsSingleton := by
  let unique := layer.capacities.map fun _ => 0
  apply layer.isSingleton_of_unique_vertex unique
  · exact layer.isVertex_zeroWord hrank
  · intro word hword
    rw [isVertex_iff_forall₂] at hword
    exact eq_map_zero_of_forall₂_sum_eq_zero hword.1 (hword.2.trans hrank)

theorem isVertex_capacityWord (layer : BoundedCompositionLayer)
    (hrank : layer.rank = layer.totalCapacity) :
    layer.IsVertex layer.capacities := by
  rw [isVertex_iff_forall₂]
  exact ⟨List.forall₂_refl layer.capacities,
    by simpa [totalCapacity] using hrank.symm⟩

theorem isSingleton_of_rank_eq_totalCapacity
    (layer : BoundedCompositionLayer)
    (hrank : layer.rank = layer.totalCapacity) :
    layer.IsSingleton := by
  apply layer.isSingleton_of_unique_vertex layer.capacities
  · exact layer.isVertex_capacityWord hrank
  · intro word hword
    rw [isVertex_iff_forall₂] at hword
    exact eq_of_forall₂_sum_eq_sum hword.1
      (hword.2.trans (by simpa [totalCapacity] using hrank))

theorem isVertex_iff_of_two_capacities
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b]) :
    layer.IsVertex word ↔
      ∃ x ≤ a, ∃ y ≤ b, word = [x, y] ∧ x + y = layer.rank := by
  simp [IsVertex, vertices, boundedWords, hcapacities]
  constructor
  · rintro ⟨⟨x, hx, y, hy, hword⟩, hsum⟩
    exact ⟨x, hx, y, hy, hword.symm, by simpa [← hword] using hsum⟩
  · rintro ⟨x, hx, y, hy, rfl, hsum⟩
    exact ⟨⟨x, hx, y, hy, rfl⟩, by simpa using hsum⟩

theorem unitTransfer_first_coordinate_step_of_two_capacities
    (layer : BoundedCompositionLayer) (x y u v a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hsumFirst : x + y = layer.rank) (hsumSecond : u + v = layer.rank)
    (hstep : x + 1 = u) :
    layer.UnitTransfer [x, y] [u, v] := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨0, by simp [dimension, hcapacities], 1,
    by simp [dimension, hcapacities], ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
  · simpa [coordinate] using hstep.symm
  · simp [coordinate]
    omega
  · intro current hcurrent
    simp only [List.mem_range] at hcurrent
    have hdimension : layer.dimension = 2 := by simp [dimension, hcapacities]
    rw [hdimension] at hcurrent
    interval_cases current <;>
      simp [coordinate]

theorem unitTransfer_first_coordinate_step_necessary_of_two_capacities
    (layer : BoundedCompositionLayer) (x y u v a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (htransfer : layer.UnitTransfer [x, y] [u, v]) :
    x + 1 = u ∨ u + 1 = x := by
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, _⟩ := htransfer
  have hdimension : layer.dimension = 2 := by simp [dimension, hcapacities]
  simp only [List.mem_range] at hgain hloss
  rw [hdimension] at hgain hloss
  interval_cases gain <;> interval_cases loss <;>
    simp [coordinate] at hne hgainEq hlossEq ⊢ <;>
    omega

theorem adjacent_iff_first_coordinate_step_of_two_capacities
    (layer : BoundedCompositionLayer) (first second : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second) :
    layer.Adjacent first second ↔
      layer.coordinate first 0 + 1 = layer.coordinate second 0 ∨
        layer.coordinate second 0 + 1 = layer.coordinate first 0 := by
  rw [isVertex_iff_of_two_capacities layer first a b hcapacities] at hfirst
  rw [isVertex_iff_of_two_capacities layer second a b hcapacities] at hsecond
  rcases hfirst with ⟨x, hx, y, hy, rfl, hsumFirst⟩
  rcases hsecond with ⟨u, hu, v, hv, rfl, hsumSecond⟩
  constructor
  · intro hadjacent
    rcases hadjacent.2.2 with htransfer | htransfer
    · exact unitTransfer_first_coordinate_step_necessary_of_two_capacities
        layer x y u v a b hcapacities htransfer
    · exact (unitTransfer_first_coordinate_step_necessary_of_two_capacities
        layer u v x y a b hcapacities htransfer).symm
  · intro hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [isVertex_iff_of_two_capacities layer [x, y] a b hcapacities]
      exact ⟨x, hx, y, hy, rfl, hsumFirst⟩
    · rw [isVertex_iff_of_two_capacities layer [u, v] a b hcapacities]
      exact ⟨u, hu, v, hv, rfl, hsumSecond⟩
    · rcases hstep with hforward | hbackward
      · left
        exact unitTransfer_first_coordinate_step_of_two_capacities layer
          x y u v a b hcapacities hsumFirst hsumSecond hforward
      · right
        exact unitTransfer_first_coordinate_step_of_two_capacities layer
          u v x y a b hcapacities hsumSecond hsumFirst hbackward

/-- The canonical increasing-first-coordinate order on a two-coordinate
composition layer. -/
def twoCoordinateOrder (a b rank : Nat) : List Vertex :=
  (List.range (min a rank + 1 - (rank - b))).map fun offset =>
    [rank - b + offset, rank - (rank - b + offset)]

theorem mem_twoCoordinateOrder_iff (layer : BoundedCompositionLayer)
    (word : Vertex) (a b : Nat) (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    word ∈ twoCoordinateOrder a b layer.rank ↔ layer.IsVertex word := by
  have hlowerUpper : layer.rank - b ≤ min a layer.rank := by
    rw [ProperRank] at hproper
    simp [totalCapacity, hcapacities] at hproper
    omega
  rw [isVertex_iff_of_two_capacities layer word a b hcapacities]
  constructor
  · intro hword
    simp only [twoCoordinateOrder, List.mem_map, List.mem_range] at hword
    obtain ⟨offset, hoffset, rfl⟩ := hword
    have hfirstUpper : layer.rank - b + offset ≤ min a layer.rank := by
      omega
    refine ⟨layer.rank - b + offset, by omega,
      layer.rank - (layer.rank - b + offset), by omega, rfl, ?_⟩
    omega
  · rintro ⟨x, hx, y, hy, rfl, hsum⟩
    have hlower : layer.rank - b ≤ x := by omega
    have hupper : x ≤ min a layer.rank := by omega
    simp only [twoCoordinateOrder, List.mem_map, List.mem_range]
    refine ⟨x - (layer.rank - b), by omega, ?_⟩
    congr <;> omega

theorem twoCoordinateOrder_nodup (a b rank : Nat) :
    (twoCoordinateOrder a b rank).Nodup := by
  unfold twoCoordinateOrder
  apply List.nodup_range.map
  intro first second hequal
  have hcoordinate := congrArg (fun word : Vertex => word.getD 0 0) hequal
  simp at hcoordinate
  omega

theorem twoCoordinateOrder_length_ge_two (layer : BoundedCompositionLayer)
    (a b : Nat) (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    2 ≤ (twoCoordinateOrder a b layer.rank).length := by
  rw [ProperRank] at hproper
  simp [totalCapacity, hcapacities] at hproper
  simp only [twoCoordinateOrder, List.length_map, List.length_range]
  by_cases harank : a ≤ layer.rank
  · rw [min_eq_left harank]
    omega
  · have hranka : layer.rank ≤ a := by omega
    rw [min_eq_right hranka]
    omega

theorem twoCoordinateOrder_consecutive (layer : BoundedCompositionLayer)
    (a b : Nat) (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    ListConsecutive layer.Adjacent (twoCoordinateOrder a b layer.rank) := by
  rw [listConsecutive_iff_isChain, twoCoordinateOrder, List.isChain_map,
    List.isChain_range]
  intro offset hoffset
  let word : Nat → Vertex := fun current =>
    [layer.rank - b + current,
      layer.rank - (layer.rank - b + current)]
  have hoffsetMem : word offset ∈ twoCoordinateOrder a b layer.rank := by
    simp only [twoCoordinateOrder, List.mem_map, List.mem_range]
    exact ⟨offset, by omega, rfl⟩
  have hnextMem : word (offset + 1) ∈ twoCoordinateOrder a b layer.rank := by
    simp only [twoCoordinateOrder, List.mem_map, List.mem_range]
    exact ⟨offset + 1, by omega, rfl⟩
  have hoffsetVertex := (mem_twoCoordinateOrder_iff layer (word offset) a b
    hcapacities hpositiveA hpositiveB hproper).1 hoffsetMem
  have hnextVertex := (mem_twoCoordinateOrder_iff layer (word (offset + 1)) a b
    hcapacities hpositiveA hpositiveB hproper).1 hnextMem
  apply (adjacent_iff_first_coordinate_step_of_two_capacities layer
    (word offset) (word (offset + 1)) a b hcapacities
    hoffsetVertex hnextVertex).2
  left
  simp [word, coordinate]
  omega

theorem twoCoordinateOrder_edges_consecutive
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    ∀ left : Vertex,
      ∀ right : Vertex,
        layer.Adjacent left right →
        ∃ before : List Vertex,
          ∃ after : List Vertex,
            twoCoordinateOrder a b layer.rank =
                before ++ left :: right :: after ∨
              twoCoordinateOrder a b layer.rank =
                before ++ right :: left :: after := by
  intro left right hadjacent
  have hleftMem := (mem_twoCoordinateOrder_iff layer left a b hcapacities
    hpositiveA hpositiveB hproper).2 hadjacent.1
  have hrightMem := (mem_twoCoordinateOrder_iff layer right a b hcapacities
    hpositiveA hpositiveB hproper).2 hadjacent.2.1
  simp only [twoCoordinateOrder, List.mem_map, List.mem_range] at hleftMem hrightMem
  obtain ⟨leftIndex, hleftIndex, rfl⟩ := hleftMem
  obtain ⟨rightIndex, hrightIndex, rfl⟩ := hrightMem
  have hstep :=
    (adjacent_iff_first_coordinate_step_of_two_capacities layer
      [layer.rank - b + leftIndex,
        layer.rank - (layer.rank - b + leftIndex)]
      [layer.rank - b + rightIndex,
        layer.rank - (layer.rank - b + rightIndex)]
      a b hcapacities hadjacent.1 hadjacent.2.1).1 hadjacent
  simp [coordinate] at hstep
  rcases hstep with hforward | hbackward
  · have hindex : leftIndex + 1 = rightIndex := by omega
    subst rightIndex
    have hnext : leftIndex + 1 <
        (twoCoordinateOrder a b layer.rank).length := by
      simpa [twoCoordinateOrder] using hrightIndex
    refine ⟨(twoCoordinateOrder a b layer.rank).take leftIndex,
      (twoCoordinateOrder a b layer.rank).drop (leftIndex + 2), Or.inl ?_⟩
    have hdecomp := eq_take_append_two_getElem_drop
      (twoCoordinateOrder a b layer.rank) leftIndex hnext
    simpa [twoCoordinateOrder] using hdecomp
  · have hindex : rightIndex + 1 = leftIndex := by omega
    subst leftIndex
    have hnext : rightIndex + 1 <
        (twoCoordinateOrder a b layer.rank).length := by
      simpa [twoCoordinateOrder] using hleftIndex
    refine ⟨(twoCoordinateOrder a b layer.rank).take rightIndex,
      (twoCoordinateOrder a b layer.rank).drop (rightIndex + 2), Or.inr ?_⟩
    have hdecomp := eq_take_append_two_getElem_drop
      (twoCoordinateOrder a b layer.rank) rightIndex hnext
    simpa [twoCoordinateOrder] using hdecomp

theorem isNontrivialPathLayer_of_two_capacities
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.IsNontrivialPathLayer := by
  refine ⟨twoCoordinateOrder a b layer.rank,
    twoCoordinateOrder_length_ge_two layer a b hcapacities hpositiveA
      hpositiveB hproper,
    twoCoordinateOrder_nodup a b layer.rank, ?_,
    twoCoordinateOrder_consecutive layer a b hcapacities hpositiveA
      hpositiveB hproper,
    twoCoordinateOrder_edges_consecutive layer a b hcapacities hpositiveA
      hpositiveB hproper⟩
  intro word
  exact mem_twoCoordinateOrder_iff layer word a b hcapacities
    hpositiveA hpositiveB hproper

theorem adjacentB_eq_true_iff (layer : BoundedCompositionLayer)
    (first second : Vertex) :
    layer.adjacentB first second = true ↔ layer.Adjacent first second := by
  simp only [adjacentB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Adjacent, UnitTransfer]
  constructor
  · rintro ⟨⟨hfirst, hsecond⟩, hadjacent⟩
    exact ⟨hfirst, hsecond, hadjacent⟩
  · rintro ⟨hfirst, hsecond, hadjacent⟩
    exact ⟨⟨hfirst, hsecond⟩, hadjacent⟩

theorem mem_neighbors_iff (layer : BoundedCompositionLayer)
    (vertex candidate : Vertex) :
    candidate ∈ layer.neighbors vertex ↔ layer.Adjacent vertex candidate := by
  rw [neighbors, List.mem_filter, adjacentB_eq_true_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.2.1, h⟩

theorem neighbors_nodup (layer : BoundedCompositionLayer) (vertex : Vertex) :
    (layer.neighbors vertex).Nodup := by
  exact layer.vertices_nodup.filter _

theorem list_eq_singleton_of_nodup_of_mem_of_forall_eq
    {α : Type} [DecidableEq α] (items : List α) (unique : α)
    (hnodup : items.Nodup) (hunique : unique ∈ items)
    (hall : ∀ item, item ∈ items → item = unique) :
    items = [unique] := by
  cases items with
  | nil => simp at hunique
  | cons first tail =>
      have hfirst : first = unique := hall first (by simp)
      have htail : tail = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro item hitem
        have hitemEq := hall item (by simp [hitem])
        simp only [List.nodup_cons] at hnodup
        exact hnodup.1 (by simpa [hfirst, hitemEq] using hitem)
      simp [hfirst, htail]

theorem list_length_ne_one_of_two_distinct_members
    {α : Type} {items : List α} {first second : α}
    (hfirst : first ∈ items) (hsecond : second ∈ items)
    (hne : first ≠ second) :
    items.length ≠ 1 := by
  intro hlength
  have hequal := List.eq_cons_of_length_one hlength
  rw [hequal] at hfirst hsecond
  simp only [List.mem_singleton] at hfirst hsecond
  exact hne (hfirst.trans hsecond.symm)

def twoCoordinateLowerWord (b rank : Nat) : Vertex :=
  [rank - b, rank - (rank - b)]

def twoCoordinateUpperWord (a rank : Nat) : Vertex :=
  [min a rank, rank - min a rank]

theorem isVertex_twoCoordinateLowerWord
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hproper : layer.ProperRank) :
    layer.IsVertex (twoCoordinateLowerWord b layer.rank) := by
  rw [isVertex_iff_of_two_capacities layer
    (twoCoordinateLowerWord b layer.rank) a b hcapacities]
  rw [ProperRank] at hproper
  simp [twoCoordinateLowerWord, totalCapacity, hcapacities] at hproper ⊢
  omega

theorem isVertex_twoCoordinateUpperWord
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hproper : layer.ProperRank) :
    layer.IsVertex (twoCoordinateUpperWord a layer.rank) := by
  rw [isVertex_iff_of_two_capacities layer
    (twoCoordinateUpperWord a layer.rank) a b hcapacities]
  rw [ProperRank] at hproper
  simp [twoCoordinateUpperWord, totalCapacity, hcapacities] at hproper ⊢
  omega

theorem twoCoordinate_vertex_coordinate_bounds
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hword : layer.IsVertex word) :
    layer.rank - b ≤ layer.coordinate word 0 ∧
      layer.coordinate word 0 ≤ min a layer.rank := by
  rw [isVertex_iff_of_two_capacities layer word a b hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, rfl, hsum⟩
  simp [coordinate]
  omega

theorem eq_of_twoCoordinate_isVertex_coordinate_zero_eq
    (layer : BoundedCompositionLayer) (first second : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hcoordinate : layer.coordinate first 0 = layer.coordinate second 0) :
    first = second := by
  rw [isVertex_iff_of_two_capacities layer first a b hcapacities] at hfirst
  rw [isVertex_iff_of_two_capacities layer second a b hcapacities] at hsecond
  rcases hfirst with ⟨x, hx, y, hy, rfl, hsumFirst⟩
  rcases hsecond with ⟨u, hu, v, hv, rfl, hsumSecond⟩
  simp [coordinate] at hcoordinate
  have hxEq : x = u := hcoordinate
  have hyEq : y = v := by omega
  simp [hxEq, hyEq]

theorem twoCoordinate_strict_bounds (layer : BoundedCompositionLayer)
    (a b : Nat) (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.rank - b < min a layer.rank := by
  have hlength := twoCoordinateOrder_length_ge_two layer a b hcapacities
    hpositiveA hpositiveB hproper
  simp [twoCoordinateOrder] at hlength
  omega

theorem lowerWord_ne_upperWord (layer : BoundedCompositionLayer)
    (a b : Nat) (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    twoCoordinateLowerWord b layer.rank ≠
      twoCoordinateUpperWord a layer.rank := by
  intro hequal
  have hcoordinate := congrArg (fun word : Vertex => word.getD 0 0) hequal
  simp [twoCoordinateLowerWord, twoCoordinateUpperWord] at hcoordinate
  have hlength := twoCoordinateOrder_length_ge_two layer a b hcapacities
    hpositiveA hpositiveB hproper
  simp [twoCoordinateOrder] at hlength
  omega

def twoCoordinateLowerNeighbor (b rank : Nat) : Vertex :=
  [rank - b + 1, rank - (rank - b + 1)]

def twoCoordinateUpperNeighbor (a rank : Nat) : Vertex :=
  [min a rank - 1, rank - (min a rank - 1)]

def twoCoordinateWordAt (rank coordinate : Nat) : Vertex :=
  [coordinate, rank - coordinate]

theorem isVertex_twoCoordinateWordAt
    (layer : BoundedCompositionLayer) (a b coordinate : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hlower : layer.rank - b ≤ coordinate)
    (hupper : coordinate ≤ min a layer.rank) :
    layer.IsVertex (twoCoordinateWordAt layer.rank coordinate) := by
  rw [isVertex_iff_of_two_capacities layer
    (twoCoordinateWordAt layer.rank coordinate) a b hcapacities]
  simp [twoCoordinateWordAt]
  omega

theorem isVertex_twoCoordinateLowerNeighbor
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.IsVertex (twoCoordinateLowerNeighbor b layer.rank) := by
  have hstrict := twoCoordinate_strict_bounds layer a b hcapacities
    hpositiveA hpositiveB hproper
  rw [isVertex_iff_of_two_capacities layer
    (twoCoordinateLowerNeighbor b layer.rank) a b hcapacities]
  simp [twoCoordinateLowerNeighbor]
  omega

theorem isVertex_twoCoordinateUpperNeighbor
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.IsVertex (twoCoordinateUpperNeighbor a layer.rank) := by
  have hstrict := twoCoordinate_strict_bounds layer a b hcapacities
    hpositiveA hpositiveB hproper
  rw [isVertex_iff_of_two_capacities layer
    (twoCoordinateUpperNeighbor a layer.rank) a b hcapacities]
  simp [twoCoordinateUpperNeighbor]
  omega

theorem neighbors_twoCoordinateLowerWord
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.neighbors (twoCoordinateLowerWord b layer.rank) =
      [twoCoordinateLowerNeighbor b layer.rank] := by
  have hlowerVertex := isVertex_twoCoordinateLowerWord layer a b
    hcapacities hproper
  have hneighborVertex := isVertex_twoCoordinateLowerNeighbor layer a b
    hcapacities hpositiveA hpositiveB hproper
  apply list_eq_singleton_of_nodup_of_mem_of_forall_eq
  · exact layer.neighbors_nodup _
  · rw [mem_neighbors_iff]
    apply (adjacent_iff_first_coordinate_step_of_two_capacities layer _ _ a b
      hcapacities hlowerVertex hneighborVertex).2
    left
    simp [twoCoordinateLowerWord, twoCoordinateLowerNeighbor, coordinate]
  · intro candidate hcandidate
    rw [mem_neighbors_iff] at hcandidate
    have hbounds := twoCoordinate_vertex_coordinate_bounds layer candidate a b
      hcapacities hcandidate.2.1
    have hstep :=
      (adjacent_iff_first_coordinate_step_of_two_capacities layer _ _ a b
        hcapacities hlowerVertex hcandidate.2.1).1 hcandidate
    change layer.rank - b + 1 = layer.coordinate candidate 0 ∨
      layer.coordinate candidate 0 + 1 = layer.rank - b at hstep
    have hcoordinate : layer.coordinate candidate 0 = layer.rank - b + 1 := by
      rcases hstep with hforward | hbackward
      · omega
      · omega
    apply eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer candidate
      (twoCoordinateLowerNeighbor b layer.rank) a b hcapacities
      hcandidate.2.1 hneighborVertex
    simpa [twoCoordinateLowerNeighbor, coordinate] using hcoordinate

theorem neighbors_twoCoordinateUpperWord
    (layer : BoundedCompositionLayer) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.neighbors (twoCoordinateUpperWord a layer.rank) =
      [twoCoordinateUpperNeighbor a layer.rank] := by
  have hupperVertex := isVertex_twoCoordinateUpperWord layer a b
    hcapacities hproper
  have hneighborVertex := isVertex_twoCoordinateUpperNeighbor layer a b
    hcapacities hpositiveA hpositiveB hproper
  apply list_eq_singleton_of_nodup_of_mem_of_forall_eq
  · exact layer.neighbors_nodup _
  · rw [mem_neighbors_iff]
    apply (adjacent_iff_first_coordinate_step_of_two_capacities layer _ _ a b
      hcapacities hupperVertex hneighborVertex).2
    right
    simp [twoCoordinateUpperWord, twoCoordinateUpperNeighbor, coordinate]
    have hstrict := twoCoordinate_strict_bounds layer a b hcapacities
      hpositiveA hpositiveB hproper
    omega
  · intro candidate hcandidate
    rw [mem_neighbors_iff] at hcandidate
    have hbounds := twoCoordinate_vertex_coordinate_bounds layer candidate a b
      hcapacities hcandidate.2.1
    have hstep :=
      (adjacent_iff_first_coordinate_step_of_two_capacities layer _ _ a b
        hcapacities hupperVertex hcandidate.2.1).1 hcandidate
    change min a layer.rank + 1 = layer.coordinate candidate 0 ∨
      layer.coordinate candidate 0 + 1 = min a layer.rank at hstep
    have hstrict := twoCoordinate_strict_bounds layer a b hcapacities
      hpositiveA hpositiveB hproper
    have hcoordinate :
        layer.coordinate candidate 0 = min a layer.rank - 1 := by
      rcases hstep with hforward | hbackward
      · omega
      · omega
    apply eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer candidate
      (twoCoordinateUpperNeighbor a layer.rank) a b hcapacities
      hcandidate.2.1 hneighborVertex
    simpa [twoCoordinateUpperNeighbor, coordinate] using hcoordinate

theorem neighbors_length_ne_one_of_twoCoordinate_interior
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hword : layer.IsVertex word)
    (hlowerNe : layer.coordinate word 0 ≠ layer.rank - b)
    (hupperNe : layer.coordinate word 0 ≠ min a layer.rank) :
    (layer.neighbors word).length ≠ 1 := by
  have hbounds := twoCoordinate_vertex_coordinate_bounds layer word a b
    hcapacities hword
  have hlower : layer.rank - b < layer.coordinate word 0 := by omega
  have hupper : layer.coordinate word 0 < min a layer.rank := by omega
  have hcoordinatePositive : 0 < layer.coordinate word 0 :=
    lt_of_le_of_lt (Nat.zero_le _) hlower
  let previous := twoCoordinateWordAt layer.rank (layer.coordinate word 0 - 1)
  let next := twoCoordinateWordAt layer.rank (layer.coordinate word 0 + 1)
  have hpreviousVertex : layer.IsVertex previous := by
    apply isVertex_twoCoordinateWordAt layer a b
      (layer.coordinate word 0 - 1) hcapacities <;>
      omega
  have hnextVertex : layer.IsVertex next := by
    apply isVertex_twoCoordinateWordAt layer a b
      (layer.coordinate word 0 + 1) hcapacities <;>
      omega
  have hpreviousMem : previous ∈ layer.neighbors word := by
    rw [mem_neighbors_iff]
    apply (adjacent_iff_first_coordinate_step_of_two_capacities layer
      word previous a b hcapacities hword hpreviousVertex).2
    right
    change layer.coordinate word 0 - 1 + 1 = layer.coordinate word 0
    exact Nat.sub_add_cancel (by omega)
  have hnextMem : next ∈ layer.neighbors word := by
    rw [mem_neighbors_iff]
    apply (adjacent_iff_first_coordinate_step_of_two_capacities layer
      word next a b hcapacities hword hnextVertex).2
    left
    simp [next, twoCoordinateWordAt, coordinate]
  have hne : previous ≠ next := by
    intro hequal
    have hcoordinate := congrArg (fun current : Vertex => current.getD 0 0) hequal
    simp [previous, next, twoCoordinateWordAt] at hcoordinate
  exact list_length_ne_one_of_two_distinct_members hpreviousMem hnextMem hne

theorem neighbors_length_eq_one_iff_twoCoordinate_extreme
    (layer : BoundedCompositionLayer) (word : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) (hword : layer.IsVertex word) :
    (layer.neighbors word).length = 1 ↔
      layer.coordinate word 0 = layer.rank - b ∨
        layer.coordinate word 0 = min a layer.rank := by
  constructor
  · intro hlength
    by_contra hextreme
    push Not at hextreme
    exact (neighbors_length_ne_one_of_twoCoordinate_interior layer word a b
      hcapacities hword hextreme.1 hextreme.2) hlength
  · intro hextreme
    rcases hextreme with hlower | hupper
    · have hlowerVertex := isVertex_twoCoordinateLowerWord layer a b
        hcapacities hproper
      have hwordEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
        word (twoCoordinateLowerWord b layer.rank) a b hcapacities hword
        hlowerVertex (by simpa [twoCoordinateLowerWord, coordinate] using hlower)
      rw [hwordEq, neighbors_twoCoordinateLowerWord layer a b hcapacities
        hpositiveA hpositiveB hproper]
      rfl
    · have hupperVertex := isVertex_twoCoordinateUpperWord layer a b
        hcapacities hproper
      have hwordEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
        word (twoCoordinateUpperWord a layer.rank) a b hcapacities hword
        hupperVertex (by simpa [twoCoordinateUpperWord, coordinate] using hupper)
      rw [hwordEq, neighbors_twoCoordinateUpperWord layer a b hcapacities
        hpositiveA hpositiveB hproper]
      rfl

theorem arePathExtremes_iff_twoCoordinate_endpoints
    (layer : BoundedCompositionLayer) (left right : Vertex) (a b : Nat)
    (hcapacities : layer.capacities = [a, b])
    (hpositiveA : 0 < a) (hpositiveB : 0 < b)
    (hproper : layer.ProperRank) :
    layer.ArePathExtremes left right ↔
      (left = twoCoordinateLowerWord b layer.rank ∧
        right = twoCoordinateUpperWord a layer.rank) ∨
      (left = twoCoordinateUpperWord a layer.rank ∧
        right = twoCoordinateLowerWord b layer.rank) := by
  have hlowerVertex := isVertex_twoCoordinateLowerWord layer a b
    hcapacities hproper
  have hupperVertex := isVertex_twoCoordinateUpperWord layer a b
    hcapacities hproper
  have hlowerUpperNe := lowerWord_ne_upperWord layer a b hcapacities
    hpositiveA hpositiveB hproper
  constructor
  · rintro ⟨hleft, hright, hne, hleftDegree, hrightDegree⟩
    have hleftExtreme :=
      (neighbors_length_eq_one_iff_twoCoordinate_extreme layer left a b
        hcapacities hpositiveA hpositiveB hproper hleft).1 hleftDegree
    have hrightExtreme :=
      (neighbors_length_eq_one_iff_twoCoordinate_extreme layer right a b
        hcapacities hpositiveA hpositiveB hproper hright).1 hrightDegree
    rcases hleftExtreme with hleftLower | hleftUpper
    · have hleftEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
        left (twoCoordinateLowerWord b layer.rank) a b hcapacities hleft
        hlowerVertex (by simpa [twoCoordinateLowerWord, coordinate] using hleftLower)
      rcases hrightExtreme with hrightLower | hrightUpper
      · have hrightEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
          right (twoCoordinateLowerWord b layer.rank) a b hcapacities hright
          hlowerVertex (by simpa [twoCoordinateLowerWord, coordinate] using hrightLower)
        exact (hne (hleftEq.trans hrightEq.symm)).elim
      · have hrightEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
          right (twoCoordinateUpperWord a layer.rank) a b hcapacities hright
          hupperVertex (by simpa [twoCoordinateUpperWord, coordinate] using hrightUpper)
        exact Or.inl ⟨hleftEq, hrightEq⟩
    · have hleftEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
        left (twoCoordinateUpperWord a layer.rank) a b hcapacities hleft
        hupperVertex (by simpa [twoCoordinateUpperWord, coordinate] using hleftUpper)
      rcases hrightExtreme with hrightLower | hrightUpper
      · have hrightEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
          right (twoCoordinateLowerWord b layer.rank) a b hcapacities hright
          hlowerVertex (by simpa [twoCoordinateLowerWord, coordinate] using hrightLower)
        exact Or.inr ⟨hleftEq, hrightEq⟩
      · have hrightEq := eq_of_twoCoordinate_isVertex_coordinate_zero_eq layer
          right (twoCoordinateUpperWord a layer.rank) a b hcapacities hright
          hupperVertex (by simpa [twoCoordinateUpperWord, coordinate] using hrightUpper)
        exact (hne (hleftEq.trans hrightEq.symm)).elim
  · rintro (hendpoints | hendpoints)
    · rcases hendpoints with ⟨rfl, rfl⟩
      exact ⟨hlowerVertex, hupperVertex, hlowerUpperNe,
        by simp [neighbors_twoCoordinateLowerWord layer a b hcapacities
          hpositiveA hpositiveB hproper],
        by simp [neighbors_twoCoordinateUpperWord layer a b hcapacities
          hpositiveA hpositiveB hproper]⟩
    · rcases hendpoints with ⟨rfl, rfl⟩
      exact ⟨hupperVertex, hlowerVertex, hlowerUpperNe.symm,
        by simp [neighbors_twoCoordinateUpperWord layer a b hcapacities
          hpositiveA hpositiveB hproper],
        by simp [neighbors_twoCoordinateLowerWord layer a b hcapacities
          hpositiveA hpositiveB hproper]⟩

theorem isSingleton_of_dimension_le_one_of_isVertex
    (layer : BoundedCompositionLayer) (witness : Vertex)
    (hdimension : layer.dimension ≤ 1) (hwitness : layer.IsVertex witness) :
    layer.IsSingleton := by
  apply layer.isSingleton_of_unique_vertex witness hwitness
  intro word hword
  have hwitnessLength := layer.isVertex_length witness hwitness
  have hwordLength := layer.isVertex_length word hword
  have hdimensionCases : layer.dimension = 0 ∨ layer.dimension = 1 := by omega
  rcases hdimensionCases with hzero | hone
  · have hwitnessNil : witness = [] :=
      List.eq_nil_of_length_eq_zero (hwitnessLength.trans hzero)
    have hwordNil : word = [] :=
      List.eq_nil_of_length_eq_zero (hwordLength.trans hzero)
    exact hwordNil.trans hwitnessNil.symm
  · have hwitnessOne : witness.length = 1 := hwitnessLength.trans hone
    have hwordOne : word.length = 1 := hwordLength.trans hone
    obtain ⟨witnessEntry, rfl⟩ := List.length_eq_one_iff.mp hwitnessOne
    obtain ⟨wordEntry, rfl⟩ := List.length_eq_one_iff.mp hwordOne
    rw [isVertex_iff_forall₂] at hwitness hword
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hwitness hword
    simp [hwitness.2, hword.2]

theorem effectiveLayer_positiveCapacities (layer : BoundedCompositionLayer) :
    layer.effectiveLayer.PositiveCapacities := by
  intro coordinate
  have hcoordinate : coordinate.1 < layer.effectiveLayer.capacities.length :=
    coordinate.2
  rw [capacity, List.getD_eq_getElem (l := layer.effectiveLayer.capacities)
    (d := 0) hcoordinate]
  have hmem :
      layer.effectiveLayer.capacities[coordinate.1] ∈
        layer.effectiveLayer.capacities := List.getElem_mem hcoordinate
  change (layer.capacities.filter fun capacity => decide (0 < capacity))[coordinate.1] ∈
    layer.capacities.filter fun capacity => decide (0 < capacity) at hmem
  rw [List.mem_filter] at hmem
  change 0 <
    (layer.capacities.filter fun capacity => decide (0 < capacity))[coordinate.1]
  simpa only [decide_eq_true_eq] using hmem.2

@[simp] theorem effectiveLayer_totalCapacity (layer : BoundedCompositionLayer) :
    layer.effectiveLayer.totalCapacity = layer.totalCapacity := by
  exact filter_positive_sum layer.capacities

@[simp] theorem effectiveLayer_rank (layer : BoundedCompositionLayer) :
    layer.effectiveLayer.rank = layer.rank := by
  rfl

theorem effectiveLayer_properRank_iff (layer : BoundedCompositionLayer) :
    layer.effectiveLayer.ProperRank ↔ layer.ProperRank := by
  simp [ProperRank]

theorem isVertex_effectiveWord (layer : BoundedCompositionLayer)
    (word : Vertex) (hword : layer.IsVertex word) :
    layer.effectiveLayer.IsVertex (layer.effectiveWord word) := by
  rw [isVertex_iff_forall₂] at hword ⊢
  exact ⟨eraseZeroCoordinates_forall₂ hword.1,
    (eraseZeroCoordinates_sum hword.1).trans hword.2⟩

theorem effectiveWord_injective_on_vertices (layer : BoundedCompositionLayer)
    (first second : Vertex) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hequal : layer.effectiveWord first = layer.effectiveWord second) :
    first = second := by
  rw [isVertex_iff_forall₂] at hfirst hsecond
  exact eraseZeroCoordinates_injective_of_forall₂ layer.capacities first second
    hfirst.1 hsecond.1 hequal

theorem isSingleton_of_effectiveLayer_isSingleton
    (layer : BoundedCompositionLayer) (witness : Vertex)
    (hwitness : layer.IsVertex witness)
    (heffective : layer.effectiveLayer.IsSingleton) :
    layer.IsSingleton := by
  rcases heffective with ⟨unique, hunique⟩
  apply layer.isSingleton_of_unique_vertex witness hwitness
  intro word hword
  apply layer.effectiveWord_injective_on_vertices word witness hword hwitness
  have hwordEffective := layer.isVertex_effectiveWord word hword
  have hwitnessEffective := layer.isVertex_effectiveWord witness hwitness
  change layer.effectiveWord word ∈ layer.effectiveLayer.vertices at hwordEffective
  change layer.effectiveWord witness ∈
    layer.effectiveLayer.vertices at hwitnessEffective
  rw [hunique] at hwordEffective hwitnessEffective
  simp only [List.mem_singleton] at hwordEffective hwitnessEffective
  exact hwordEffective.trans hwitnessEffective.symm

theorem effectiveLayer_degeneracy_classification
    (layer : BoundedCompositionLayer) (witness : Vertex)
    (hwitness : layer.IsVertex witness)
    (hdimension : layer.effectiveDimension ≤ 3) :
    layer.IsSingleton ∨
      layer.effectiveLayer.IsNontrivialPathLayer ∨
      (layer.effectiveLayer.PositiveCapacities ∧
        layer.effectiveLayer.ProperRank ∧
        layer.effectiveDimension = 3) := by
  have heffectiveWitness := layer.isVertex_effectiveWord witness hwitness
  have hpositive := layer.effectiveLayer_positiveCapacities
  by_cases hproper : layer.effectiveLayer.ProperRank
  · by_cases hsmall : layer.effectiveDimension ≤ 1
    · left
      apply layer.isSingleton_of_effectiveLayer_isSingleton witness hwitness
      exact layer.effectiveLayer.isSingleton_of_dimension_le_one_of_isVertex
        (layer.effectiveWord witness) hsmall heffectiveWitness
    · have hdimensionCases :
          layer.effectiveDimension = 2 ∨ layer.effectiveDimension = 3 := by
        omega
      rcases hdimensionCases with htwo | hthree
      · right
        left
        rcases List.length_eq_two.mp htwo with ⟨a, b, hcapacities⟩
        have hpositiveA := hpositive ⟨0, by
          simp [dimension, hcapacities]⟩
        have hpositiveB := hpositive ⟨1, by
          simp [dimension, hcapacities]⟩
        simp [capacity, hcapacities] at hpositiveA hpositiveB
        exact layer.effectiveLayer.isNontrivialPathLayer_of_two_capacities
          a b hcapacities hpositiveA hpositiveB hproper
      · exact Or.inr (Or.inr ⟨hpositive, hproper, hthree⟩)
  · left
    rw [ProperRank] at hproper
    have hrankLe :
        layer.effectiveLayer.rank ≤ layer.effectiveLayer.totalCapacity := by
      rw [isVertex_iff_forall₂] at heffectiveWitness
      have hsumLe := forall₂_sum_le heffectiveWitness.1
      simpa [totalCapacity, heffectiveWitness.2] using hsumLe
    have hextreme : layer.effectiveLayer.rank = 0 ∨
        layer.effectiveLayer.rank = layer.effectiveLayer.totalCapacity := by
      omega
    apply layer.isSingleton_of_effectiveLayer_isSingleton witness hwitness
    rcases hextreme with hzero | htotal
    · exact layer.effectiveLayer.isSingleton_of_rank_eq_zero hzero
    · exact layer.effectiveLayer.isSingleton_of_rank_eq_totalCapacity htotal

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
