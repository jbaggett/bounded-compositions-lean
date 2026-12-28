/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly

/-! # Moving one unit, and the global complement in every dimension

Facts about words that need no theorem about Hamilton paths: a unit can be moved between two bins,
the two ends of a path of a lower half have distinct neighbours in the bottom row of the upper half,
and the complement `x ↦ a - x` is a graph isomorphism in every dimension.

These declarations were moved here unchanged on 2026-12-20, from `PancyclicSplit.lean` (moving one
unit), `VertexPancyclicSplit.lean` (the global complement) and `PancyclicDefs.lean` (vertex counts), so that the short proof of
Theorem 1.2 (`ShortAssembly.lean`) can use them without importing the pancyclicity modules, and so
without importing the earlier formal proof of Theorems 1.2 and 1.3. Those files import this one.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-! ## Moving one unit -/

/-- Move one unit from bin `loss` to bin `gain`. -/
def moveUnit (word : Vertex) (loss gain : Nat) : Vertex :=
  replaceAt (replaceAt word loss (word.getD loss 0 - 1)) gain
    (word.getD gain 0 + 1)

theorem getD_le_sum (word : List Nat) (index : Nat) :
    word.getD index 0 ≤ word.sum := by
  by_cases hindex : index < word.length
  · rw [List.getD_eq_getElem (l := word) (d := 0) hindex]
    exact List.le_sum_of_mem (List.getElem_mem hindex)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem lt_length_of_getD_pos (word : List Nat) (index : Nat)
    (hpositive : 0 < word.getD index 0) : index < word.length := by
  by_contra hnot
  rw [List.getD_eq_default _ _ (by omega)] at hpositive
  omega

theorem coordinate_moveUnit_gain (layer : BoundedCompositionLayer)
    (word : Vertex) (loss gain : Nat) (hgain : gain < word.length) :
    layer.coordinate (moveUnit word loss gain) gain =
      layer.coordinate word gain + 1 :=
  getD_replaceAt_self _ gain _ 0 (by rw [length_replaceAt]; exact hgain)

theorem coordinate_moveUnit_loss (layer : BoundedCompositionLayer)
    (word : Vertex) (loss gain : Nat) (hne : loss ≠ gain)
    (hloss : loss < word.length) :
    layer.coordinate (moveUnit word loss gain) loss =
      layer.coordinate word loss - 1 := by
  unfold moveUnit coordinate
  rw [getD_replaceAt_of_ne _ gain loss _ 0 hne,
    getD_replaceAt_self _ loss _ 0 hloss]

theorem coordinate_moveUnit_of_ne (layer : BoundedCompositionLayer)
    (word : Vertex) (loss gain index : Nat)
    (hloss : index ≠ loss) (hgain : index ≠ gain) :
    layer.coordinate (moveUnit word loss gain) index =
      layer.coordinate word index := by
  unfold moveUnit coordinate
  rw [getD_replaceAt_of_ne _ gain index _ 0 hgain,
    getD_replaceAt_of_ne _ loss index _ 0 hloss]

theorem isVertex_moveUnit (layer : BoundedCompositionLayer)
    (word : Vertex) (loss gain : Nat) (hword : layer.IsVertex word)
    (hne : loss ≠ gain)
    (hloss : loss < layer.dimension) (hgain : gain < layer.dimension)
    (hpositive : 1 ≤ layer.coordinate word loss)
    (hroom : layer.coordinate word gain < layer.capacity gain) :
    layer.IsVertex (moveUnit word loss gain) := by
  have hlength := layer.isVertex_length word hword
  have hbounded := (layer.isVertex_iff_forall₂ word).mp hword
  have hlossCapacity :=
    layer.coordinate_le_capacity_of_isVertex word ⟨loss, hloss⟩ hword
  change word.length = layer.capacities.length at hlength
  change loss < layer.capacities.length at hloss
  change gain < layer.capacities.length at hgain
  change 1 ≤ word.getD loss 0 at hpositive
  change word.getD gain 0 < layer.capacities.getD gain 0 at hroom
  change word.getD loss 0 ≤ layer.capacities.getD loss 0 at hlossCapacity
  rw [isVertex_iff_forall₂]
  constructor
  · have hfirst := forall₂_replaceAt_both layer.capacities word loss
      (word.getD loss 0 - 1) (layer.capacities.getD loss 0) hloss hlength
      hbounded.1 (by omega)
    rw [replaceAt_getD_eq_self layer.capacities loss 0 hloss] at hfirst
    have hsecond := forall₂_replaceAt_both layer.capacities _ gain
      (word.getD gain 0 + 1) (layer.capacities.getD gain 0) hgain
      (by rw [length_replaceAt]; exact hlength) hfirst (by omega)
    rw [replaceAt_getD_eq_self layer.capacities gain 0 hgain] at hsecond
    exact hsecond
  · unfold moveUnit
    have hinner := getD_le_sum (replaceAt word loss (word.getD loss 0 - 1)) gain
    have houter := getD_le_sum word loss
    rw [sum_replaceAt _ gain _ (by rw [length_replaceAt]; omega),
      getD_replaceAt_of_ne _ loss gain _ 0 (Ne.symm hne),
      sum_replaceAt _ loss _ (by omega)]
    rw [getD_replaceAt_of_ne _ loss gain _ 0 (Ne.symm hne),
      sum_replaceAt _ loss _ (by omega)] at hinner
    omega

theorem adjacent_moveUnit (layer : BoundedCompositionLayer)
    (word : Vertex) (loss gain : Nat) (hword : layer.IsVertex word)
    (hne : loss ≠ gain)
    (hloss : loss < layer.dimension) (hgain : gain < layer.dimension)
    (hpositive : 1 ≤ layer.coordinate word loss)
    (hroom : layer.coordinate word gain < layer.capacity gain) :
    layer.Adjacent word (moveUnit word loss gain) := by
  have hlength := layer.isVertex_length word hword
  refine ⟨hword, isVertex_moveUnit layer word loss gain hword hne hloss hgain
    hpositive hroom, Or.inl ?_⟩
  rw [unitTransfer_iff_fin layer rfl]
  refine ⟨⟨gain, hgain⟩, ⟨loss, hloss⟩, ?_, ?_, ?_, ?_⟩
  · intro hequal
    exact hne (congrArg Fin.val hequal).symm
  · exact coordinate_moveUnit_gain layer word loss gain (by omega)
  · change layer.coordinate word loss =
      layer.coordinate (moveUnit word loss gain) loss + 1
    rw [coordinate_moveUnit_loss layer word loss gain hne (by omega)]
    omega
  · intro current
    by_cases hcurrentGain : current.1 = gain
    · exact Or.inl (Fin.ext hcurrentGain)
    · by_cases hcurrentLoss : current.1 = loss
      · exact Or.inr (Or.inl (Fin.ext hcurrentLoss))
      · exact Or.inr (Or.inr (coordinate_moveUnit_of_ne layer word loss gain
          current.1 hcurrentLoss hcurrentGain).symm)

/-! ## Supports of words -/

theorem exists_pos_getD_of_sum_pos (word : List Nat) (hsum : 0 < word.sum) :
    ∃ index, 0 < word.getD index 0 := by
  induction word with
  | nil => simp at hsum
  | cons head tail ih =>
      by_cases hhead : 0 < head
      · exact ⟨0, by simpa using hhead⟩
      · simp only [List.sum_cons] at hsum
        obtain ⟨index, hindex⟩ := ih (by omega)
        exact ⟨index + 1, by simpa using hindex⟩

theorem exists_ne_pos_getD (word : List Nat) (index : Nat)
    (hsum : word.getD index 0 < word.sum) :
    ∃ other, other ≠ index ∧ 0 < word.getD other 0 := by
  induction word generalizing index with
  | nil => simp at hsum
  | cons head tail ih =>
      cases index with
      | zero =>
          simp only [List.getD_cons_zero, List.sum_cons] at hsum
          obtain ⟨other, hother⟩ := exists_pos_getD_of_sum_pos tail (by omega)
          exact ⟨other + 1, by omega, by simpa using hother⟩
      | succ index =>
          simp only [List.getD_cons_succ, List.sum_cons] at hsum
          by_cases hhead : 0 < head
          · exact ⟨0, by omega, by simpa using hhead⟩
          · obtain ⟨other, hne, hother⟩ := ih index (by omega)
            exact ⟨other + 1, by omega, by simpa using hother⟩

theorem word_ext (left right : List Nat) (hlength : left.length = right.length)
    (hentries : ∀ index, left.getD index 0 = right.getD index 0) :
    left = right := by
  apply List.ext_getElem hlength
  intro index hleft hright
  have hentry := hentries index
  rwa [List.getD_eq_getElem (l := left) (d := 0) hleft,
    List.getD_eq_getElem (l := right) (d := 0) hright] at hentry

/-! ## Neighbours across the split `x_i = 0 | x_i ≥ 1` -/

/-- Every word with an empty bin `i` has a neighbour with one unit there. -/
theorem exists_upper_neighbor (layer : BoundedCompositionLayer) (i : Nat)
    (hi : i < layer.dimension) (hcapacity : 0 < layer.capacity i)
    (hrank : 1 ≤ layer.rank)
    (x : Vertex) (hx : layer.IsVertex x) (hxi : layer.coordinate x i = 0) :
    ∃ p, layer.Adjacent x p ∧ layer.coordinate p i = 1 := by
  have hlength := layer.isVertex_length x hx
  have hsum := ((layer.isVertex_iff_forall₂ x).mp hx).2
  obtain ⟨j, hji, hj⟩ := exists_ne_pos_getD x i (by
    change layer.coordinate x i < x.sum
    omega)
  have hjLength := lt_length_of_getD_pos x j hj
  refine ⟨moveUnit x j i,
    adjacent_moveUnit layer x j i hx hji (by omega) hi hj (by omega), ?_⟩
  rw [coordinate_moveUnit_gain layer x j i (by omega), hxi]

/-- A word with an empty bin `i` and two other occupied bins has two
distinct neighbours with one unit in bin `i`. -/
theorem two_upper_neighbors (layer : BoundedCompositionLayer) (i : Nat)
    (hi : i < layer.dimension) (hcapacity : 0 < layer.capacity i)
    (z : Vertex) (hz : layer.IsVertex z) (hzi : layer.coordinate z i = 0)
    (j k : Nat) (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i)
    (hj : 0 < layer.coordinate z j) (hk : 0 < layer.coordinate z k) :
    ∃ p q, layer.Adjacent z p ∧ layer.Adjacent z q ∧
      layer.coordinate p i = 1 ∧ layer.coordinate q i = 1 ∧ p ≠ q := by
  have hlength := layer.isVertex_length z hz
  have hjLength := lt_length_of_getD_pos z j hj
  have hkLength := lt_length_of_getD_pos z k hk
  refine ⟨moveUnit z j i, moveUnit z k i,
    adjacent_moveUnit layer z j i hz hji (by omega) hi hj (by omega),
    adjacent_moveUnit layer z k i hz hki (by omega) hi hk (by omega), ?_, ?_, ?_⟩
  · rw [coordinate_moveUnit_gain layer z j i (by omega), hzi]
  · rw [coordinate_moveUnit_gain layer z k i (by omega), hzi]
  · intro hequal
    have hcoordinate : layer.coordinate (moveUnit z j i) j =
        layer.coordinate (moveUnit z k i) j := by rw [hequal]
    rw [coordinate_moveUnit_loss layer z j i hji hjLength,
      coordinate_moveUnit_of_ne layer z k i j hjk hji] at hcoordinate
    omega

/-- Some word with an empty bin `i` has two distinct neighbours with one
unit in bin `i`, as soon as one word with an empty bin `i` exists. -/
theorem exists_two_upper_neighbors (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : 3 ≤ layer.dimension)
    (hrank : 2 ≤ layer.rank) (i : Nat) (hi : i < layer.dimension)
    (x : Vertex) (hx : layer.IsVertex x) (hxi : layer.coordinate x i = 0) :
    ∃ z p q, layer.IsVertex z ∧ layer.coordinate z i = 0 ∧
      layer.Adjacent z p ∧ layer.Adjacent z q ∧
      layer.coordinate p i = 1 ∧ layer.coordinate q i = 1 ∧ p ≠ q := by
  have hcapacity : 0 < layer.capacity i := hpositive ⟨i, hi⟩
  have hlength := layer.isVertex_length x hx
  have hsum := ((layer.isVertex_iff_forall₂ x).mp hx).2
  obtain ⟨j, hji, hj⟩ := exists_ne_pos_getD x i (by
    change layer.coordinate x i < x.sum
    omega)
  have hjLength := lt_length_of_getD_pos x j hj
  by_cases hother : ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < layer.coordinate x k
  · obtain ⟨k, hki, hkj, hk⟩ := hother
    obtain ⟨p, q, hp, hq, hpi, hqi, hne⟩ :=
      two_upper_neighbors layer i hi hcapacity x hx hxi j k (Ne.symm hkj)
        hji hki hj hk
    exact ⟨x, p, q, hx, hxi, hp, hq, hpi, hqi, hne⟩
  · have hall : ∀ k, k ≠ i → k ≠ j → layer.coordinate x k = 0 := by
      intro k hki hkj
      by_contra hne
      exact hother ⟨k, hki, hkj, by omega⟩
    have hfull : layer.rank ≤ layer.coordinate x j := by
      by_contra hnot
      obtain ⟨m, hmj, hm⟩ := exists_ne_pos_getD x j (by
        change layer.coordinate x j < x.sum
        omega)
      by_cases hmi : m = i
      · subst hmi
        change 0 < layer.coordinate x m at hm
        omega
      · have := hall m hmi hmj
        change 0 < layer.coordinate x m at hm
        omega
    obtain ⟨k, hkThree, hki, hkj⟩ : ∃ k, k < 3 ∧ k ≠ i ∧ k ≠ j := by
      by_cases hzero : 0 ≠ i ∧ 0 ≠ j
      · exact ⟨0, by omega, hzero.1, hzero.2⟩
      · by_cases hone : 1 ≠ i ∧ 1 ≠ j
        · exact ⟨1, by omega, hone.1, hone.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    have hkDimension : k < layer.dimension := by omega
    have hkCapacity : 0 < layer.capacity k := hpositive ⟨k, hkDimension⟩
    have hkZero := hall k hki hkj
    have hzVertex := isVertex_moveUnit layer x j k hx (Ne.symm hkj)
      (by omega) hkDimension hj (by omega)
    obtain ⟨p, q, hp, hq, hpi, hqi, hne⟩ :=
      two_upper_neighbors layer i hi hcapacity (moveUnit x j k) hzVertex
        (by rw [coordinate_moveUnit_of_ne layer x j k i (Ne.symm hji)
          (Ne.symm hki), hxi])
        j k (Ne.symm hkj) hji hki
        (by
          rw [coordinate_moveUnit_loss layer x j k (Ne.symm hkj) hjLength]
          omega)
        (by
          rw [coordinate_moveUnit_gain layer x j k (by omega)]
          omega)
    exact ⟨moveUnit x j k, p, q, hzVertex,
      by rw [coordinate_moveUnit_of_ne layer x j k i (Ne.symm hji)
        (Ne.symm hki), hxi],
      hp, hq, hpi, hqi, hne⟩

/-- Two distinct words with an empty bin `i` have distinct neighbours with
one unit in bin `i`. -/
theorem exists_distinct_upper_neighbors (layer : BoundedCompositionLayer)
    (hrank : 2 ≤ layer.rank) (i : Nat) (hi : i < layer.dimension)
    (hcapacity : 0 < layer.capacity i)
    (x y : Vertex) (hx : layer.IsVertex x) (hy : layer.IsVertex y)
    (hxi : layer.coordinate x i = 0) (hyi : layer.coordinate y i = 0)
    (hxy : x ≠ y) :
    ∃ p q, layer.Adjacent x p ∧ layer.Adjacent y q ∧
      layer.coordinate p i = 1 ∧ layer.coordinate q i = 1 ∧ p ≠ q := by
  have hxLength := layer.isVertex_length x hx
  have hyLength := layer.isVertex_length y hy
  have hxSum := ((layer.isVertex_iff_forall₂ x).mp hx).2
  have hySum := ((layer.isVertex_iff_forall₂ y).mp hy).2
  by_cases hcommon :
      ∃ j, j ≠ i ∧ 0 < layer.coordinate x j ∧ 0 < layer.coordinate y j
  · obtain ⟨j, hji, hxj, hyj⟩ := hcommon
    have hjLength := lt_length_of_getD_pos x j hxj
    refine ⟨moveUnit x j i, moveUnit y j i,
      adjacent_moveUnit layer x j i hx hji (by omega) hi hxj (by omega),
      adjacent_moveUnit layer y j i hy hji (by omega) hi hyj (by omega), ?_, ?_, ?_⟩
    · rw [coordinate_moveUnit_gain layer x j i (by omega), hxi]
    · rw [coordinate_moveUnit_gain layer y j i (by omega), hyi]
    · intro hequal
      apply hxy
      apply word_ext x y (by omega)
      intro m
      change layer.coordinate x m = layer.coordinate y m
      by_cases hmi : m = i
      · rw [hmi, hxi, hyi]
      · by_cases hmj : m = j
        · have hcoordinate : layer.coordinate (moveUnit x j i) j =
              layer.coordinate (moveUnit y j i) j := by rw [hequal]
          rw [coordinate_moveUnit_loss layer x j i hji (by omega),
            coordinate_moveUnit_loss layer y j i hji (by omega)] at hcoordinate
          rw [hmj]
          omega
        · have hcoordinate : layer.coordinate (moveUnit x j i) m =
              layer.coordinate (moveUnit y j i) m := by rw [hequal]
          rwa [coordinate_moveUnit_of_ne layer x j i m hmj hmi,
            coordinate_moveUnit_of_ne layer y j i m hmj hmi] at hcoordinate
  · obtain ⟨j, hji, hxj⟩ := exists_ne_pos_getD x i (by
      change layer.coordinate x i < x.sum
      omega)
    obtain ⟨k, hki, hyk⟩ := exists_ne_pos_getD y i (by
      change layer.coordinate y i < y.sum
      omega)
    have hjLength := lt_length_of_getD_pos x j hxj
    have hkLength := lt_length_of_getD_pos y k hyk
    have hp := adjacent_moveUnit layer x j i hx hji (by omega) hi hxj (by omega)
    have hq := adjacent_moveUnit layer y k i hy hki (by omega) hi hyk (by omega)
    have hpi : layer.coordinate (moveUnit x j i) i = 1 := by
      rw [coordinate_moveUnit_gain layer x j i (by omega), hxi]
    have hqi : layer.coordinate (moveUnit y k i) i = 1 := by
      rw [coordinate_moveUnit_gain layer y k i (by omega), hyi]
    refine ⟨moveUnit x j i, moveUnit y k i, hp, hq, hpi, hqi, ?_⟩
    intro hequal
    have hpSum := ((layer.isVertex_iff_forall₂ _).mp hp.2.1).2
    obtain ⟨m, hmi, hm⟩ := exists_ne_pos_getD (moveUnit x j i) i (by
      change layer.coordinate (moveUnit x j i) i < (moveUnit x j i).sum
      omega)
    apply hcommon
    refine ⟨m, hmi, ?_, ?_⟩
    · change 0 < layer.coordinate (moveUnit x j i) m at hm
      by_cases hmj : m = j
      · rw [hmj] at hm ⊢
        rw [coordinate_moveUnit_loss layer x j i hji (by omega)] at hm
        omega
      · rwa [coordinate_moveUnit_of_ne layer x j i m hmj hmi] at hm
    · rw [hequal] at hm
      change 0 < layer.coordinate (moveUnit y k i) m at hm
      by_cases hmk : m = k
      · rw [hmk] at hm ⊢
        rw [coordinate_moveUnit_loss layer y k i hki (by omega)] at hm
        omega
      · rwa [coordinate_moveUnit_of_ne layer y k i m hmk hmi] at hm

/-! ## The global complement in every dimension -/

theorem getD_zipWith_sub (capacities word : List Nat)
    (hlength : word.length = capacities.length) (index : Nat) :
    (List.zipWith (fun capacity entry => capacity - entry) capacities
        word).getD index 0 =
      capacities.getD index 0 - word.getD index 0 := by
  induction capacities generalizing word index with
  | nil => simp
  | cons head tail ih =>
      cases word with
      | nil => simp at hlength
      | cons first rest =>
          cases index with
          | zero => simp
          | succ index =>
              simpa using ih rest (by simpa using hlength) index

theorem zipWith_sub_facts (capacities word : List Nat)
    (hbounded : List.Forall₂ (· ≤ ·) word capacities) :
    List.Forall₂ (· ≤ ·)
        (List.zipWith (fun capacity entry => capacity - entry) capacities word)
        capacities ∧
      (List.zipWith (fun capacity entry => capacity - entry) capacities
          word).sum + word.sum = capacities.sum ∧
      List.zipWith (fun capacity entry => capacity - entry) capacities
          (List.zipWith (fun capacity entry => capacity - entry) capacities
            word) = word := by
  induction hbounded with
  | nil => simp
  | @cons entry capacity word capacities hhead _ ih =>
      obtain ⟨hforall, hsum, hinvolution⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.zipWith_cons_cons]
        exact List.Forall₂.cons (Nat.sub_le _ _) hforall
      · simp only [List.zipWith_cons_cons, List.sum_cons]
        omega
      · simp only [List.zipWith_cons_cons]
        rw [hinvolution, Nat.sub_sub_self hhead]

theorem coordinate_complementWord_anyDim (layer : BoundedCompositionLayer)
    (word : Vertex) (index : Nat) (hlength : word.length = layer.dimension) :
    layer.globalComplement.coordinate (layer.complementWord word) index =
      layer.capacity index - layer.coordinate word index :=
  getD_zipWith_sub layer.capacities word hlength index

theorem isVertex_complementWord_anyDim (layer : BoundedCompositionLayer)
    (word : Vertex) (hword : layer.IsVertex word) :
    layer.globalComplement.IsVertex (layer.complementWord word) := by
  rw [isVertex_iff_forall₂] at hword ⊢
  obtain ⟨hforall, hsum, _⟩ :=
    zipWith_sub_facts layer.capacities word hword.1
  refine ⟨hforall, ?_⟩
  change (List.zipWith (fun capacity entry => capacity - entry)
    layer.capacities word).sum = layer.capacities.sum - layer.rank
  omega

theorem complementWord_complementWord_anyDim (layer : BoundedCompositionLayer)
    (word : Vertex) (hword : layer.IsVertex word) :
    layer.globalComplement.complementWord (layer.complementWord word) = word :=
  (zipWith_sub_facts layer.capacities word
    ((layer.isVertex_iff_forall₂ word).mp hword).1).2.2

theorem unitTransfer_complementWord_reverse_anyDim
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (htransfer : layer.UnitTransfer source target) :
    layer.globalComplement.UnitTransfer
      (layer.complementWord target) (layer.complementWord source) := by
  have hsourceLength := layer.isVertex_length source hsource
  have htargetLength := layer.isVertex_length target htarget
  rw [unitTransfer_iff_fin layer rfl] at htransfer
  rw [unitTransfer_iff_fin layer.globalComplement
    (show layer.globalComplement.dimension = layer.dimension from rfl)]
  obtain ⟨gain, loss, hne, hgain, hloss, hother⟩ := htransfer
  have htargetBound := coordinate_le_capacity_of_isVertex layer target gain htarget
  have hsourceBound := coordinate_le_capacity_of_isVertex layer source loss hsource
  refine ⟨gain, loss, hne, ?_, ?_, ?_⟩
  · rw [coordinate_complementWord_anyDim layer source gain hsourceLength,
      coordinate_complementWord_anyDim layer target gain htargetLength]
    omega
  · rw [coordinate_complementWord_anyDim layer target loss htargetLength,
      coordinate_complementWord_anyDim layer source loss hsourceLength]
    omega
  · intro current
    rcases hother current with hgainEq | hlossEq | hequal
    · exact Or.inl hgainEq
    · exact Or.inr (Or.inl hlossEq)
    · right
      right
      rw [coordinate_complementWord_anyDim layer target current htargetLength,
        coordinate_complementWord_anyDim layer source current hsourceLength,
        hequal]

theorem adjacent_complementWord_anyDim (layer : BoundedCompositionLayer)
    (source target : Vertex) (hadjacent : layer.Adjacent source target) :
    layer.globalComplement.Adjacent
      (layer.complementWord source) (layer.complementWord target) := by
  refine ⟨isVertex_complementWord_anyDim layer source hadjacent.1,
    isVertex_complementWord_anyDim layer target hadjacent.2.1, ?_⟩
  rcases hadjacent.2.2 with hforward | hbackward
  · exact Or.inr (unitTransfer_complementWord_reverse_anyDim layer source target
      hadjacent.1 hadjacent.2.1 hforward)
  · exact Or.inl (unitTransfer_complementWord_reverse_anyDim layer target source
      hadjacent.2.1 hadjacent.1 hbackward)

theorem adjacent_complementWord_iff_anyDim (layer : BoundedCompositionLayer)
    (source target : Vertex)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    layer.globalComplement.Adjacent
        (layer.complementWord source) (layer.complementWord target) ↔
      layer.Adjacent source target := by
  constructor
  · intro hadjacent
    have hback := adjacent_complementWord_anyDim layer.globalComplement
      (layer.complementWord source) (layer.complementWord target) hadjacent
    rw [globalComplement_globalComplement layer hrank,
      complementWord_complementWord_anyDim layer source hsource,
      complementWord_complementWord_anyDim layer target htarget] at hback
    exact hback
  · exact adjacent_complementWord_anyDim layer source target

/-- The complement `x ↦ a - x` is a graph isomorphism from `Γ(a,s)` onto
`Γ(a,A-s)`, in every dimension. -/
def complementGraphIso (layer : BoundedCompositionLayer)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    LayerGraphIso layer layer.globalComplement where
  map := layer.complementWord
  inv := layer.globalComplement.complementWord
  map_vertex := isVertex_complementWord_anyDim layer
  inv_vertex := fun word hword => by
    have hback := isVertex_complementWord_anyDim layer.globalComplement word hword
    rwa [globalComplement_globalComplement layer hrank] at hback
  left_inv := complementWord_complementWord_anyDim layer
  right_inv := fun word hword =>
    complementWord_complementWord_anyDim layer.globalComplement word hword
  adjacent_iff := fun left right hleft hright =>
    adjacent_complementWord_iff_anyDim layer left right hleft hright hrank

/-! ## Vertex counts: injective lists and layer graph isomorphisms -/

/-- A duplicate-free list of vertices is no longer than the vertex list. -/
theorem length_le_vertices_of_nodup (layer : BoundedCompositionLayer)
    (order : List Vertex) (hnodup : order.Nodup)
    (hvertices : ∀ v ∈ order, layer.IsVertex v) :
    order.length ≤ layer.vertices.length :=
  (List.subperm_of_subset hnodup (fun v hv => hvertices v hv)).length_le

theorem LayerGraphIso.vertices_length_le
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) :
    source.vertices.length ≤ target.vertices.length := by
  have hnodup : (source.vertices.map iso.map).Nodup := by
    apply source.vertices_nodup.map_on
    intro first hfirst second hsecond hequal
    have := congrArg iso.inv hequal
    simpa [iso.left_inv first hfirst, iso.left_inv second hsecond] using this
  have hle := target.length_le_vertices_of_nodup _ hnodup (by
    intro v hv
    rcases List.mem_map.mp hv with ⟨original, horiginal, rfl⟩
    exact iso.map_vertex original horiginal)
  simpa using hle

theorem LayerGraphIso.vertices_length
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) :
    source.vertices.length = target.vertices.length :=
  le_antisymm iso.vertices_length_le iso.symm.vertices_length_le

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
