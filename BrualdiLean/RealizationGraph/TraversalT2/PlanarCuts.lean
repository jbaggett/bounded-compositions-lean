/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.BadStarNecessity
import Mathlib.Tactic

/-! # Traversal T2: concrete cut and half formulas -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

theorem length_replaceAt (items : List Nat) (coordinate value : Nat) :
    (replaceAt items coordinate value).length = items.length := by
  induction items generalizing coordinate with
  | nil => simp [replaceAt]
  | cons head tail ih =>
      cases coordinate with
      | zero => simp [replaceAt]
      | succ coordinate => simp [replaceAt, ih]

theorem getD_replaceAt_self (items : List Nat) (coordinate value fallback : Nat)
    (hcoordinate : coordinate < items.length) :
    (replaceAt items coordinate value).getD coordinate fallback = value := by
  induction items generalizing coordinate with
  | nil => simp at hcoordinate
  | cons head tail ih =>
      cases coordinate with
      | zero => simp [replaceAt]
      | succ coordinate =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hcoordinate
          simpa [replaceAt] using ih coordinate hcoordinate

theorem getD_replaceAt_of_ne (items : List Nat) (coordinate index value fallback : Nat)
    (hne : index ≠ coordinate) :
    (replaceAt items coordinate value).getD index fallback = items.getD index fallback := by
  induction items generalizing coordinate index with
  | nil => simp [replaceAt]
  | cons head tail ih =>
      cases coordinate <;> cases index <;> simp_all [replaceAt]

theorem replaceAt_replaceAt (items : List Nat) (coordinate first second : Nat) :
    replaceAt (replaceAt items coordinate first) coordinate second =
      replaceAt items coordinate second := by
  induction items generalizing coordinate with
  | nil => simp [replaceAt]
  | cons head tail ih =>
      cases coordinate with
      | zero => simp [replaceAt]
      | succ coordinate => simp [replaceAt, ih]

theorem replaceAt_getD_eq_self (items : List Nat) (coordinate fallback : Nat)
    (hcoordinate : coordinate < items.length) :
    replaceAt items coordinate (items.getD coordinate fallback) = items := by
  induction items generalizing coordinate with
  | nil => simp at hcoordinate
  | cons head tail ih =>
      cases coordinate with
      | zero => simp [replaceAt]
      | succ coordinate =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hcoordinate
          simp only [List.getD_cons_succ, replaceAt, List.cons.injEq, true_and]
          exact ih coordinate hcoordinate

theorem sum_replaceAt (items : List Nat) (coordinate value : Nat)
    (hcoordinate : coordinate < items.length) :
    (replaceAt items coordinate value).sum = items.sum - items.getD coordinate 0 + value := by
  induction items generalizing coordinate with
  | nil => simp at hcoordinate
  | cons head tail ih =>
      cases coordinate with
      | zero => simp [replaceAt, Nat.add_comm]
      | succ coordinate =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hcoordinate
          simp only [replaceAt, List.sum_cons, List.getD_cons_succ]
          rw [ih coordinate hcoordinate]
          have hentry : tail.getD coordinate 0 ≤ tail.sum := by
            rw [List.getD_eq_getElem (l := tail) (d := 0) hcoordinate]
            exact List.le_sum_of_mem (List.getElem_mem hcoordinate)
          omega

theorem length_eq_of_mem_boundedWords (capacities word : List Nat)
    (hword : word ∈ boundedWords capacities) :
    word.length = capacities.length := by
  induction capacities generalizing word with
  | nil => simpa [boundedWords] using hword
  | cons capacity capacities ih =>
      simp only [boundedWords, List.mem_flatMap, List.mem_range,
        List.mem_map] at hword
      obtain ⟨entry, _, tail, htail, rfl⟩ := hword
      simp [ih tail htail]

theorem boundedWords_nodup (capacities : List Nat) :
    (boundedWords capacities).Nodup := by
  induction capacities with
  | nil => simp [boundedWords]
  | cons capacity capacities ih =>
      rw [boundedWords, List.nodup_flatMap]
      constructor
      · intro entry hentry
        exact ih.map (fun _ _ hequal => List.cons.inj hequal |>.2)
      · apply (List.nodup_range (n := capacity + 1)).imp_of_mem
        intro first second hfirst hsecond hne
        simp only [Function.onFun, List.disjoint_left]
        intro word hwordFirst hwordSecond
        simp only [List.mem_map] at hwordFirst hwordSecond
        obtain ⟨firstTail, _, rfl⟩ := hwordFirst
        obtain ⟨secondTail, _, hequal⟩ := hwordSecond
        exact hne (List.cons.inj hequal.symm).1

theorem mem_boundedWords_iff_forall₂ (capacities word : List Nat) :
    word ∈ boundedWords capacities ↔ List.Forall₂ (· ≤ ·) word capacities := by
  induction capacities generalizing word with
  | nil =>
      constructor
      · intro hword
        simp only [boundedWords, List.mem_singleton] at hword
        subst word
        exact List.Forall₂.nil
      · intro hword
        cases hword
        simp [boundedWords]
  | cons capacity capacities ih =>
      constructor
      · intro hword
        simp only [boundedWords, List.mem_flatMap, List.mem_range,
          List.mem_map] at hword
        obtain ⟨entry, hentry, tail, htail, rfl⟩ := hword
        exact List.Forall₂.cons (by omega) ((ih tail).mp htail)
      · intro hword
        cases hword with
        | cons hentry htail =>
            simp only [boundedWords, List.mem_flatMap, List.mem_range,
              List.mem_map]
            exact ⟨_, by omega, _, (ih _).mpr htail, rfl⟩

theorem forall₂_replaceAt_right_iff (capacities word : List Nat)
    (coordinate value : Nat) (hcoordinate : coordinate < capacities.length)
    (hvalue : value ≤ capacities.getD coordinate 0) :
    List.Forall₂ (· ≤ ·) word (replaceAt capacities coordinate value) ↔
      List.Forall₂ (· ≤ ·) word capacities ∧ word.getD coordinate 0 ≤ value := by
  induction capacities generalizing word coordinate with
  | nil => simp at hcoordinate
  | cons capacity capacities ih =>
      cases coordinate with
      | zero =>
          cases word with
          | nil => simp [replaceAt]
          | cons entry word =>
              simp only [replaceAt, List.forall₂_cons, List.getD_cons_zero]
              constructor
              · rintro ⟨hentry, hword⟩
                exact ⟨⟨hentry.trans hvalue, hword⟩, hentry⟩
              · rintro ⟨⟨_, hword⟩, hentry⟩
                exact ⟨hentry, hword⟩
      | succ coordinate =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hcoordinate
          simp only [List.getD_cons_succ] at hvalue ⊢
          cases word with
          | nil => simp [replaceAt]
          | cons entry word =>
              simp only [replaceAt, List.forall₂_cons]
              rw [ih word coordinate hcoordinate hvalue]
              aesop

theorem forall₂_replaceAt_both (capacities word : List Nat)
    (coordinate wordValue capacityValue : Nat)
    (hcoordinate : coordinate < capacities.length)
    (hlength : word.length = capacities.length)
    (hbounded : List.Forall₂ (· ≤ ·) word capacities)
    (hvalue : wordValue ≤ capacityValue) :
    List.Forall₂ (· ≤ ·) (replaceAt word coordinate wordValue)
      (replaceAt capacities coordinate capacityValue) := by
  induction hbounded generalizing coordinate with
  | nil => simp at hcoordinate
  | cons hentry htail ih =>
      cases coordinate with
      | zero => simp [replaceAt, hvalue, htail]
      | succ coordinate =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hcoordinate
          simp only [List.length_cons, Nat.succ.injEq] at hlength
          simp [replaceAt, hentry,
            ih coordinate hcoordinate hlength]

namespace BoundedCompositionLayer

theorem isVertex_length (layer : BoundedCompositionLayer) (word : Vertex)
    (hword : layer.IsVertex word) : word.length = layer.dimension := by
  simp only [IsVertex, vertices, List.mem_filter, decide_eq_true_eq] at hword
  exact length_eq_of_mem_boundedWords layer.capacities word hword.1

theorem isVertex_iff_forall₂ (layer : BoundedCompositionLayer) (word : Vertex) :
    layer.IsVertex word ↔
      List.Forall₂ (· ≤ ·) word layer.capacities ∧ word.sum = layer.rank := by
  simp only [IsVertex, vertices, List.mem_filter, decide_eq_true_eq,
    mem_boundedWords_iff_forall₂]

theorem coordinate_le_rank_of_isVertex (layer : BoundedCompositionLayer)
    (word : Vertex) (coordinate : Nat) (hcoordinate : coordinate < layer.dimension)
    (hword : layer.IsVertex word) : layer.coordinate word coordinate ≤ layer.rank := by
  have hlength := layer.isVertex_length word hword
  rw [isVertex_iff_forall₂] at hword
  have hwordCoordinate : coordinate < word.length := by omega
  have hentry : layer.coordinate word coordinate ≤ word.sum := by
    rw [BoundedCompositionLayer.coordinate,
      List.getD_eq_getElem (l := word) (d := 0) hwordCoordinate]
    exact List.le_sum_of_mem (List.getElem_mem hwordCoordinate)
  omega

theorem vertices_nodup (layer : BoundedCompositionLayer) : layer.vertices.Nodup := by
  exact (boundedWords_nodup layer.capacities).filter _

end BoundedCompositionLayer

namespace LayerCut

theorem lowerLayer_dimension {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.lowerLayer.dimension = layer.dimension := by
  simp [BoundedCompositionLayer.dimension, lowerLayer, length_replaceAt]

theorem upperLayer_dimension {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.upperLayer.dimension = layer.dimension := by
  simp [BoundedCompositionLayer.dimension, upperLayer, length_replaceAt]

theorem lowerLayer_capacity_self {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.lowerLayer.capacity current.coordinate = current.cut := by
  exact getD_replaceAt_self layer.capacities current.coordinate current.cut 0
    current.coordinate_lt_dimension

theorem upperLayer_capacity_self {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.upperLayer.capacity current.coordinate =
      layer.capacity current.coordinate - current.cut - 1 := by
  exact getD_replaceAt_self layer.capacities current.coordinate
    (layer.capacity current.coordinate - current.cut - 1) 0
    current.coordinate_lt_dimension

theorem lowerLayer_capacity_of_ne {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (coordinate : Nat)
    (hne : coordinate ≠ current.coordinate) :
    current.lowerLayer.capacity coordinate = layer.capacity coordinate := by
  exact getD_replaceAt_of_ne layer.capacities current.coordinate coordinate
    current.cut 0 hne

theorem upperLayer_capacity_of_ne {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (coordinate : Nat)
    (hne : coordinate ≠ current.coordinate) :
    current.upperLayer.capacity coordinate = layer.capacity coordinate := by
  exact getD_replaceAt_of_ne layer.capacities current.coordinate coordinate
    (layer.capacity current.coordinate - current.cut - 1) 0 hne

theorem lowerLayer_totalCapacity {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.lowerLayer.totalCapacity =
      layer.totalCapacity - layer.capacity current.coordinate + current.cut := by
  exact sum_replaceAt layer.capacities current.coordinate current.cut
    current.coordinate_lt_dimension

theorem upperLayer_totalCapacity {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.upperLayer.totalCapacity =
      layer.totalCapacity - layer.capacity current.coordinate +
        (layer.capacity current.coordinate - current.cut - 1) := by
  exact sum_replaceAt layer.capacities current.coordinate
    (layer.capacity current.coordinate - current.cut - 1)
    current.coordinate_lt_dimension

theorem lowerLayer_totalCapacity_lt {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.lowerLayer.totalCapacity < layer.totalCapacity := by
  have hcapacity : layer.capacity current.coordinate ≤ layer.totalCapacity := by
    rw [BoundedCompositionLayer.capacity, BoundedCompositionLayer.totalCapacity,
      List.getD_eq_getElem (l := layer.capacities) (d := 0)
        current.coordinate_lt_dimension]
    exact List.le_sum_of_mem (List.getElem_mem current.coordinate_lt_dimension)
  rw [lowerLayer_totalCapacity]
  have hcut := current.cut_lt_capacity
  omega

theorem upperLayer_totalCapacity_lt {layer : BoundedCompositionLayer}
    (current : LayerCut layer) :
    current.upperLayer.totalCapacity < layer.totalCapacity := by
  have hcapacity : layer.capacity current.coordinate ≤ layer.totalCapacity := by
    rw [BoundedCompositionLayer.capacity, BoundedCompositionLayer.totalCapacity,
      List.getD_eq_getElem (l := layer.capacities) (d := 0)
        current.coordinate_lt_dimension]
    exact List.le_sum_of_mem (List.getElem_mem current.coordinate_lt_dimension)
  rw [upperLayer_totalCapacity]
  have hcut := current.cut_lt_capacity
  omega

/-- The lower half is exactly the parent layer restricted to the lower side
of the cut; its words are not translated. -/
theorem lowerLayer_isVertex_iff {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) :
    current.lowerLayer.IsVertex word ↔ current.OnLowerSide word := by
  simp only [OnLowerSide]
  rw [BoundedCompositionLayer.isVertex_iff_forall₂,
    BoundedCompositionLayer.isVertex_iff_forall₂]
  change
    (List.Forall₂ (· ≤ ·) word
          (replaceAt layer.capacities current.coordinate current.cut) ∧
        word.sum = layer.rank) ↔
      (List.Forall₂ (· ≤ ·) word layer.capacities ∧
          word.sum = layer.rank) ∧
        word.getD current.coordinate 0 ≤ current.cut
  rw [forall₂_replaceAt_right_iff layer.capacities word current.coordinate
    current.cut current.coordinate_lt_dimension
      (by simpa [BoundedCompositionLayer.capacity] using
        Nat.le_of_lt current.cut_lt_capacity)]
  aesop

theorem lowerLayer_isVertex_of_onLowerSide {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hword : current.OnLowerSide word) : current.lowerLayer.IsVertex word :=
  (lowerLayer_isVertex_iff current word).mpr hword

theorem parent_isVertex_of_lowerLayer_isVertex {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hword : current.lowerLayer.IsVertex word) : layer.IsVertex word :=
  (lowerLayer_isVertex_iff current word).mp hword |>.1

/-- If the parent has an actual upper-side vertex, the computed lower half has
strictly fewer vertices than the parent. -/
theorem lowerLayer_vertices_length_lt_of_onUpperSide
    {layer : BoundedCompositionLayer} (current : LayerCut layer)
    (upperWord : BoundedCompositionLayer.Vertex)
    (hupperWord : current.OnUpperSide upperWord) :
    current.lowerLayer.vertices.length < layer.vertices.length := by
  have hsubset : current.lowerLayer.vertices.toFinset ⊆ layer.vertices.toFinset := by
    intro word hword
    simp only [List.mem_toFinset] at hword ⊢
    exact parent_isVertex_of_lowerLayer_isVertex current word hword
  have hparent : upperWord ∈ layer.vertices := hupperWord.1
  have hnotLower : upperWord ∉ current.lowerLayer.vertices := by
    intro hlower
    have hlowerSide := (lowerLayer_isVertex_iff current upperWord).mp hlower
    exact (Nat.not_lt_of_ge hlowerSide.2) hupperWord.2
  have hne : current.lowerLayer.vertices.toFinset ≠ layer.vertices.toFinset := by
    intro hequal
    have : upperWord ∈ current.lowerLayer.vertices.toFinset := by
      rw [hequal]
      simpa using hparent
    exact hnotLower (by simpa using this)
  have hcard := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩)
  rw [List.toFinset_card_of_nodup current.lowerLayer.vertices_nodup,
    List.toFinset_card_of_nodup layer.vertices_nodup] at hcard
  exact hcard

theorem translateUpper_length {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) :
    (current.translateUpper word).length = word.length :=
  length_replaceAt word current.coordinate _

theorem liftUpper_length {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) :
    (current.liftUpper word).length = word.length :=
  length_replaceAt word current.coordinate _

theorem translateUpper_coordinate_self {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension) :
    layer.coordinate (current.translateUpper word) current.coordinate =
    layer.coordinate word current.coordinate - current.cut - 1 := by
  have hcoordinate := current.coordinate_lt_dimension
  exact getD_replaceAt_self word current.coordinate
    (layer.coordinate word current.coordinate - current.cut - 1) 0
    (by omega)

theorem liftUpper_coordinate_self {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension) :
    layer.coordinate (current.liftUpper word) current.coordinate =
    layer.coordinate word current.coordinate + current.cut + 1 := by
  have hcoordinate := current.coordinate_lt_dimension
  exact getD_replaceAt_self word current.coordinate
    (layer.coordinate word current.coordinate + current.cut + 1) 0
    (by omega)

theorem translateUpper_coordinate_of_ne {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (coordinate : Nat) (hne : coordinate ≠ current.coordinate) :
    layer.coordinate (current.translateUpper word) coordinate =
      layer.coordinate word coordinate :=
  getD_replaceAt_of_ne word current.coordinate coordinate _ 0 hne

theorem liftUpper_coordinate_of_ne {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (coordinate : Nat) (hne : coordinate ≠ current.coordinate) :
    layer.coordinate (current.liftUpper word) coordinate =
      layer.coordinate word coordinate :=
  getD_replaceAt_of_ne word current.coordinate coordinate _ 0 hne

theorem translateUpper_sum {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension)
    (hupper : current.cut < layer.coordinate word current.coordinate) :
    (current.translateUpper word).sum = word.sum - current.cut - 1 := by
  have hcutCoordinate := current.coordinate_lt_dimension
  have hcoordinate : current.coordinate < word.length := by omega
  rw [translateUpper, sum_replaceAt word current.coordinate _ hcoordinate]
  have hentry : layer.coordinate word current.coordinate ≤ word.sum := by
    rw [BoundedCompositionLayer.coordinate,
      List.getD_eq_getElem (l := word) (d := 0) hcoordinate]
    exact List.le_sum_of_mem (List.getElem_mem hcoordinate)
  change current.cut < word.getD current.coordinate 0 at hupper
  change word.getD current.coordinate 0 ≤ word.sum at hentry
  change word.sum - word.getD current.coordinate 0 +
      (word.getD current.coordinate 0 - current.cut - 1) =
    word.sum - current.cut - 1
  omega

theorem liftUpper_sum {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension) :
    (current.liftUpper word).sum = word.sum + current.cut + 1 := by
  have hcutCoordinate := current.coordinate_lt_dimension
  have hcoordinate : current.coordinate < word.length := by omega
  rw [liftUpper, sum_replaceAt word current.coordinate _ hcoordinate]
  have hentry : layer.coordinate word current.coordinate ≤ word.sum := by
    rw [BoundedCompositionLayer.coordinate,
      List.getD_eq_getElem (l := word) (d := 0) hcoordinate]
    exact List.le_sum_of_mem (List.getElem_mem hcoordinate)
  change word.getD current.coordinate 0 ≤ word.sum at hentry
  change word.sum - word.getD current.coordinate 0 +
      (word.getD current.coordinate 0 + current.cut + 1) =
    word.sum + current.cut + 1
  omega

/-- Translation sends every actual parent upper-side vertex to the computed
upper half. -/
theorem upperLayer_isVertex_translateUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hword : current.OnUpperSide word) :
    current.upperLayer.IsVertex (current.translateUpper word) := by
  obtain ⟨hvertex, hupper⟩ := hword
  have hlength := layer.isVertex_length word hvertex
  rw [BoundedCompositionLayer.isVertex_iff_forall₂] at hvertex ⊢
  change
    List.Forall₂ (· ≤ ·) (current.translateUpper word)
        (replaceAt layer.capacities current.coordinate
          (layer.capacity current.coordinate - current.cut - 1)) ∧
      (current.translateUpper word).sum = layer.rank - current.cut - 1
  constructor
  · apply forall₂_replaceAt_both layer.capacities word current.coordinate
      (layer.coordinate word current.coordinate - current.cut - 1)
      (layer.capacity current.coordinate - current.cut - 1)
      current.coordinate_lt_dimension hlength hvertex.1
    have hwordCoordinate : layer.coordinate word current.coordinate ≤
        layer.capacity current.coordinate := by
      have hcutCoordinate := current.coordinate_lt_dimension
      have hwordCoordinate : current.coordinate < word.length := by omega
      have hpair := hvertex.1.get hwordCoordinate current.coordinate_lt_dimension
      rw [BoundedCompositionLayer.coordinate,
        List.getD_eq_getElem (l := word) (d := 0) hwordCoordinate,
        BoundedCompositionLayer.capacity,
        List.getD_eq_getElem (l := layer.capacities) (d := 0)
          current.coordinate_lt_dimension]
      exact hpair
    omega
  · rw [translateUpper_sum current word hlength hupper, hvertex.2]

/-- When the cut lies below the parent rank, lifting any computed upper-half
vertex recovers an actual parent upper-side vertex. -/
theorem onUpperSide_liftUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hcutRank : current.cut < layer.rank)
    (hword : current.upperLayer.IsVertex word) :
    current.OnUpperSide (current.liftUpper word) := by
  have hlengthUpper := current.upperLayer.isVertex_length word hword
  have hlength : word.length = layer.dimension := by
    rw [hlengthUpper, upperLayer_dimension]
  rw [BoundedCompositionLayer.isVertex_iff_forall₂] at hword
  constructor
  · rw [BoundedCompositionLayer.isVertex_iff_forall₂]
    constructor
    · change List.Forall₂ (· ≤ ·)
        (replaceAt word current.coordinate
          (layer.coordinate word current.coordinate + current.cut + 1))
        layer.capacities
      have htransformed := forall₂_replaceAt_both
        current.upperLayer.capacities word current.coordinate
        (layer.coordinate word current.coordinate + current.cut + 1)
        (layer.capacity current.coordinate)
        (by
          simpa [upperLayer, BoundedCompositionLayer.dimension,
            length_replaceAt] using current.coordinate_lt_dimension)
        (by
          change word.length = current.upperLayer.dimension
          rw [upperLayer_dimension]
          exact hlength)
        hword.1
        (by
          have hwordCoordinate : current.upperLayer.coordinate word current.coordinate ≤
              current.upperLayer.capacity current.coordinate := by
            have hcutCoordinate := current.coordinate_lt_dimension
            have hwordCoordinate : current.coordinate < word.length := by omega
            have hcapacityCoordinate :
                current.coordinate < current.upperLayer.capacities.length := by
              change current.coordinate < current.upperLayer.dimension
              rw [upperLayer_dimension]
              exact current.coordinate_lt_dimension
            have hpair := hword.1.get hwordCoordinate hcapacityCoordinate
            rw [BoundedCompositionLayer.coordinate,
              List.getD_eq_getElem (l := word) (d := 0) hwordCoordinate,
              BoundedCompositionLayer.capacity,
              List.getD_eq_getElem (l := current.upperLayer.capacities) (d := 0)
                hcapacityCoordinate]
            exact hpair
          have hwordCoordinate' : layer.coordinate word current.coordinate ≤
              layer.capacity current.coordinate - current.cut - 1 := by
            rw [← upperLayer_capacity_self current]
            exact hwordCoordinate
          have hcut := current.cut_lt_capacity
          have hupperCapacity := upperLayer_capacity_self current
          omega)
      have hrestoreCapacities :
          replaceAt layer.capacities current.coordinate
            (layer.capacity current.coordinate) = layer.capacities := by
        exact replaceAt_getD_eq_self layer.capacities current.coordinate 0
          current.coordinate_lt_dimension
      change List.Forall₂ (· ≤ ·)
        (replaceAt word current.coordinate
          (layer.coordinate word current.coordinate + current.cut + 1))
        (replaceAt
          (replaceAt layer.capacities current.coordinate
            (layer.capacity current.coordinate - current.cut - 1))
          current.coordinate (layer.capacity current.coordinate)) at htransformed
      rw [replaceAt_replaceAt, hrestoreCapacities] at htransformed
      exact htransformed
    · have hsum := hword.2
      change word.sum = layer.rank - current.cut - 1 at hsum
      rw [liftUpper_sum current word hlength, hsum]
      omega
  · rw [liftUpper_coordinate_self current word hlength]
    omega

theorem liftUpper_translateUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension)
    (hupper : current.cut < layer.coordinate word current.coordinate) :
    current.liftUpper (current.translateUpper word) = word := by
  have hcutCoordinate := current.coordinate_lt_dimension
  have hcoordinate : current.coordinate < word.length := by omega
  have htranslatedLength :
      (current.translateUpper word).length = layer.dimension := by
    rw [translateUpper_length, hwordLength]
  rw [liftUpper, translateUpper]
  have htranslatedCoordinate :
      layer.coordinate
          (replaceAt word current.coordinate
            (layer.coordinate word current.coordinate - current.cut - 1))
          current.coordinate =
        layer.coordinate word current.coordinate - current.cut - 1 :=
    getD_replaceAt_self word current.coordinate _ 0 hcoordinate
  rw [htranslatedCoordinate]
  have hrestore :
      layer.coordinate word current.coordinate - current.cut - 1 +
          current.cut + 1 =
        layer.coordinate word current.coordinate := by omega
  rw [hrestore, replaceAt_replaceAt]
  exact replaceAt_getD_eq_self word current.coordinate 0 hcoordinate

theorem translateUpper_liftUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex)
    (hwordLength : word.length = layer.dimension) :
    current.translateUpper (current.liftUpper word) = word := by
  have hcutCoordinate := current.coordinate_lt_dimension
  have hcoordinate : current.coordinate < word.length := by omega
  rw [translateUpper, liftUpper]
  have hliftedCoordinate :
      layer.coordinate
          (replaceAt word current.coordinate
            (layer.coordinate word current.coordinate + current.cut + 1))
          current.coordinate =
        layer.coordinate word current.coordinate + current.cut + 1 :=
    getD_replaceAt_self word current.coordinate _ 0 hcoordinate
  rw [hliftedCoordinate]
  have hrestore :
      layer.coordinate word current.coordinate + current.cut + 1 -
          current.cut - 1 =
        layer.coordinate word current.coordinate := by omega
  rw [hrestore, replaceAt_replaceAt]
  exact replaceAt_getD_eq_self word current.coordinate 0 hcoordinate

/-- If the parent has an actual lower-side vertex and the cut is below the
rank, lifting embeds the upper half as a proper subset of the parent layer. -/
theorem upperLayer_vertices_length_lt_of_onLowerSide
    {layer : BoundedCompositionLayer} (current : LayerCut layer)
    (hcutRank : current.cut < layer.rank)
    (lowerWord : BoundedCompositionLayer.Vertex)
    (hlowerWord : current.OnLowerSide lowerWord) :
    current.upperLayer.vertices.length < layer.vertices.length := by
  let liftedVertices := current.upperLayer.vertices.toFinset.image current.liftUpper
  have hinjective : Set.InjOn current.liftUpper
      (current.upperLayer.vertices.toFinset : Set BoundedCompositionLayer.Vertex) := by
    intro first hfirst second hsecond hequal
    have hfirstVertex : current.upperLayer.IsVertex first := by
      simpa [BoundedCompositionLayer.IsVertex] using hfirst
    have hsecondVertex : current.upperLayer.IsVertex second := by
      simpa [BoundedCompositionLayer.IsVertex] using hsecond
    have hfirstLength : first.length = layer.dimension := by
      rw [current.upperLayer.isVertex_length first hfirstVertex,
        upperLayer_dimension]
    have hsecondLength : second.length = layer.dimension := by
      rw [current.upperLayer.isVertex_length second hsecondVertex,
        upperLayer_dimension]
    calc
      first = current.translateUpper (current.liftUpper first) :=
        (translateUpper_liftUpper current first hfirstLength).symm
      _ = current.translateUpper (current.liftUpper second) := by rw [hequal]
      _ = second := translateUpper_liftUpper current second hsecondLength
  have hsubset : liftedVertices ⊆ layer.vertices.toFinset := by
    intro lifted hlifted
    rw [Finset.mem_image] at hlifted
    obtain ⟨word, hword, rfl⟩ := hlifted
    simp only [List.mem_toFinset] at hword ⊢
    exact (onUpperSide_liftUpper current word hcutRank hword).1
  have hnotImage : lowerWord ∉ liftedVertices := by
    intro hlowerImage
    rw [Finset.mem_image] at hlowerImage
    obtain ⟨word, hword, hequal⟩ := hlowerImage
    have hwordVertex : current.upperLayer.IsVertex word := by
      simpa [BoundedCompositionLayer.IsVertex] using hword
    have hwordUpper := onUpperSide_liftUpper current word hcutRank hwordVertex
    rw [hequal] at hwordUpper
    exact (Nat.not_lt_of_ge hlowerWord.2) hwordUpper.2
  have hne : liftedVertices ≠ layer.vertices.toFinset := by
    intro hequal
    have : lowerWord ∈ liftedVertices := by
      rw [hequal]
      simpa [BoundedCompositionLayer.IsVertex] using hlowerWord.1
    exact hnotImage this
  have hcard := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩)
  have hcardImage : liftedVertices.card =
      current.upperLayer.vertices.toFinset.card :=
    Finset.card_image_iff.mpr hinjective
  rw [hcardImage,
    List.toFinset_card_of_nodup current.upperLayer.vertices_nodup,
    List.toFinset_card_of_nodup layer.vertices_nodup] at hcard
  exact hcard

theorem cut_lt_rank_of_separates {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (lowerTerminal upperTerminal :
      BoundedCompositionLayer.Vertex)
    (hseparates : current.Separates lowerTerminal upperTerminal) :
    current.cut < layer.rank := by
  have hcoordinate := layer.coordinate_le_rank_of_isVertex upperTerminal
    current.coordinate current.coordinate_lt_dimension hseparates.2.1
  exact hseparates.2.2.trans_le hcoordinate

/-- A separating cut makes both computed halves strictly smaller in the exact
vertex-count order used by the frozen planar induction hypothesis. -/
theorem half_vertices_length_lt_of_separates {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (lowerTerminal upperTerminal :
      BoundedCompositionLayer.Vertex)
    (hseparates : current.Separates lowerTerminal upperTerminal) :
    current.lowerLayer.vertices.length < layer.vertices.length ∧
      current.upperLayer.vertices.length < layer.vertices.length := by
  constructor
  · exact lowerLayer_vertices_length_lt_of_onUpperSide current upperTerminal
      hseparates.2
  · exact upperLayer_vertices_length_lt_of_onLowerSide current
      (cut_lt_rank_of_separates current lowerTerminal upperTerminal hseparates)
      lowerTerminal hseparates.1

end LayerCut

end BrualdiInterchange.TraversalT2
