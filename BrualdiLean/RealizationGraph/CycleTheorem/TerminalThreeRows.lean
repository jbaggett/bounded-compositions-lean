/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.StripPrimitives

/-!
# Terminal three-row cycle with simultaneous ears

The first-row construction inserts every internal vertex of the middle row
immediately after the lower-row vertex with the same horizontal coordinate.
The reflected last-row statement is obtained by reversing the row frame.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- An internal horizontal coordinate of the middle row. -/
abbrev MiddleInternal (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame)
    (t y : ℕ) : Prop :=
  rowLower a s F (t + 1) < y ∧ y < rowUpper a s F (t + 1)

/-- The lower-row vertex at `y`, followed by the middle-row ear vertex when
`y` is internal to the middle row. -/
def firstEarSegment (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame)
    (t y : ℕ) : List (Fin 3 → ℕ) :=
  rowPoint F t y (s - t - y) ::
    if _h : MiddleInternal a s F t y then
      [rowPoint F (t + 1) y (s - (t + 1) - y)]
    else []

/-- The first row with all middle-row internal ears inserted simultaneously. -/
def firstEarPath (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  (rowValues a s F t).flatMap (firstEarSegment a s F t)

/-- Explicit first-terminal three-row cycle word. -/
def firstTerminalThreeRowWord (a : Fin 3 → ℕ) (s : ℕ)
    (F : RowFrame) (t : ℕ) : List (Fin 3 → ℕ) :=
  firstEarPath a s F t ++
    [rowPoint F (t + 1) (rowUpper a s F (t + 1))
      (s - (t + 1) - rowUpper a s F (t + 1))] ++
    (rowVertices a s F (t + 2)).reverse ++
    [rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1))]

/-- Formula (1.9) supplies both lower-row endpoints needed by every internal
middle-row ear. -/
theorem middleInternal_fits_first {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht : NonemptyRow a s F t)
    (hmid : MiddleInternal a s F t y) :
    y ∈ rowValues a s F t ∧ y + 1 ∈ rowValues a s F t := by
  have hl := rowLower_succ a s F t
  have hu := rowUpper_succ a s F t
  have hmid' := hmid
  simp only [MiddleInternal] at hmid'
  have hlow : rowLower a s F t ≤ y := by
    rcases hl with hl | hl <;> omega
  have hupp : y + 1 ≤ rowUpper a s F t := by
    rcases hu with hu | hu <;> omega
  rw [mem_rowValues_iff, mem_rowValues_iff]
  constructor
  · exact ⟨ht.1, ht.2.1, ⟨hlow, by omega⟩⟩
  · exact ⟨ht.1, ht.2.1, ⟨by omega, hupp⟩⟩

/-- With a nonempty row on each side and positive horizontal/remaining
capacities, the middle row has at least two vertices. -/
theorem middle_row_nonsingleton {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2)) :
    2 ≤ (rowVertices a s F (t + 1)).length := by
  rw [rowVertices_length F ht1]
  let q := s - (t + 1)
  have ht1s := ht1.2.1
  have ht2s := ht2.2.1
  have hst : s - t = q + 1 := by
    dsimp [q]
    omega
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have h0 := ht.2.2
  simp only [rowLower, rowUpper] at h0
  rw [hst] at h0
  simp only [rowLower, rowUpper]
  change 2 ≤ min (a F.horizontalCoord) q + 1 -
    (q - a F.remainingCoord)
  by_cases hb : a F.horizontalCoord ≤ q
  · rw [min_eq_left hb]
    rw [min_eq_left (hb.trans (Nat.le_succ q))] at h0
    by_cases hc : a F.remainingCoord ≤ q <;> omega
  · have hqb : q ≤ a F.horizontalCoord := by omega
    have hq1b : q + 1 ≤ a F.horizontalCoord := by omega
    rw [min_eq_right hqb]
    rw [min_eq_right hq1b] at h0
    by_cases hc : a F.remainingCoord ≤ q <;> omega

@[simp]
theorem firstEarSegment_ne_nil (a : Fin 3 → ℕ) (s : ℕ)
    (F : RowFrame) (t y : ℕ) : firstEarSegment a s F t y ≠ [] := by
  simp [firstEarSegment]

theorem mem_firstEarSegment_horizontal {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} {x : Fin 3 → ℕ}
    (hx : x ∈ firstEarSegment a s F t y) :
    x F.horizontalCoord = y := by
  by_cases h : MiddleInternal a s F t y
  · rw [firstEarSegment, dif_pos h] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> subst x <;> simp
  · rw [firstEarSegment, dif_neg h] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    simp

theorem firstEarSegment_nodup {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t y : ℕ) :
    (firstEarSegment a s F t y).Nodup := by
  by_cases h : MiddleInternal a s F t y
  · rw [firstEarSegment, dif_pos h]
    simp [rowPoint_eq_iff]
  · rw [firstEarSegment, dif_neg h]
    simp

theorem firstEarSegment_isChain {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht1 : NonemptyRow a s F (t + 1)) :
    (firstEarSegment a s F t y).IsChain DirectedUnitTransfer := by
  by_cases h : MiddleInternal a s F t y
  · rw [firstEarSegment, dif_pos h]
    simp only [List.isChain_pair]
    apply straightCross_directedUnitTransfer F ht1.2.1
    exact h.2.le.trans (min_le_right _ _)
  · rw [firstEarSegment, dif_neg h]
    exact List.IsChain.singleton _

theorem firstEarSegments_connect {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1))
    (hy : y ∈ rowValues a s F t)
    (hy1 : y + 1 ∈ rowValues a s F t) :
    ∀ x ∈ (firstEarSegment a s F t y).getLast?,
      ∀ z ∈ (firstEarSegment a s F t (y + 1)).head?,
        DirectedUnitTransfer x z := by
  intro x hx z hz
  have hz' : z = rowPoint F t (y + 1) (s - t - (y + 1)) := by
    simpa [firstEarSegment] using hz.symm
  subst z
  by_cases h : MiddleInternal a s F t y
  · have hx' : x = rowPoint F (t + 1) y (s - (t + 1) - y) := by
      symm
      simpa [firstEarSegment, dif_pos h] using hx
    subst x
    exact directedUnitTransfer_symm <|
      skewCross_directedUnitTransfer F ht1.2.1 (Nat.zero_lt_succ y)
        ((le_min_iff.mp (mem_rowValues_iff.mp hy1).2.2.2).2)
  · have hx' : x = rowPoint F t y (s - t - y) := by
      symm
      simpa [firstEarSegment, dif_neg h] using hx
    subst x
    exact horizontal_directedUnitTransfer F ht.2.1
      ((le_min_iff.mp (mem_rowValues_iff.mp hy1).2.2.2).2)

theorem rowValues_isChain_succ {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowValues a s F t).IsChain (fun y z => z = y + 1) := by
  rw [rowValues, if_pos ⟨ht.1, ht.2.1⟩,
    List.range'_eq_map_range, List.isChain_map, List.isChain_range]
  intro n hn
  omega

theorem rowValues_isChain_with_mem {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowValues a s F t).IsChain (fun y z =>
      z = y + 1 ∧ y ∈ rowValues a s F t ∧ z ∈ rowValues a s F t) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact ⟨List.isChain_iff_getElem.mp (rowValues_isChain_succ F ht) i hi,
    List.getElem_mem (by omega), List.getElem_mem hi⟩

theorem firstEarPath_isChain {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    (firstEarPath a s F t).IsChain DirectedUnitTransfer := by
  change (List.flatten ((rowValues a s F t).map
    (firstEarSegment a s F t))).IsChain DirectedUnitTransfer
  rw [List.isChain_flatten (by simp)]
  constructor
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨y, _, rfl⟩ := hl
    exact firstEarSegment_isChain F ht1
  · rw [List.isChain_map]
    apply (rowValues_isChain_with_mem F ht).imp
    intro y z hyz x hx w hw
    rcases hyz with ⟨hyz, hy, hz⟩
    subst z
    exact firstEarSegments_connect F ht ht1 hy hz x hx w hw

theorem firstEarPath_nodup {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t : ℕ) :
    (firstEarPath a s F t).Nodup := by
  rw [firstEarPath, List.nodup_flatMap]
  constructor
  · intro y _
    exact firstEarSegment_nodup F t y
  · apply (rowValues_nodup a s F t).imp
    intro y z hyz
    change List.Disjoint (firstEarSegment a s F t y)
      (firstEarSegment a s F t z)
    rw [List.disjoint_left]
    intro x hxy hxz
    apply hyz
    rw [← mem_firstEarSegment_horizontal F hxy,
      ← mem_firstEarSegment_horizontal F hxz]

theorem rowValues_head? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowValues a s F t).head? = some (rowLower a s F t) := by
  rw [rowValues, if_pos ⟨ht.1, ht.2.1⟩, List.head?_range']
  have hne : rowUpper a s F t + 1 - rowLower a s F t ≠ 0 := by
    have hb : rowLower a s F t ≤ rowUpper a s F t := ht.2.2
    have hpos : 0 < rowUpper a s F t + 1 - rowLower a s F t :=
      Nat.sub_pos_of_lt (by omega)
    omega
  simp [hne]

theorem rowValues_getLast? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowValues a s F t).getLast? = some (rowUpper a s F t) := by
  rw [rowValues, if_pos ⟨ht.1, ht.2.1⟩, List.getLast?_range']
  have hne : rowUpper a s F t + 1 - rowLower a s F t ≠ 0 := by
    have hb : rowLower a s F t ≤ rowUpper a s F t := ht.2.2
    have hpos : 0 < rowUpper a s F t + 1 - rowLower a s F t :=
      Nat.sub_pos_of_lt (by omega)
    omega
  have hend : rowLower a s F t +
      (rowUpper a s F t + 1 - rowLower a s F t) - 1 =
      rowUpper a s F t := by
    omega
  simp [hne, hend]

theorem firstEarPath_head? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (firstEarPath a s F t).head? =
      some (rowPoint F t (rowLower a s F t)
        (s - t - rowLower a s F t)) := by
  have hlo : rowLower a s F t ∈ rowValues a s F t := by
    rw [mem_rowValues_iff]
    exact ⟨ht.1, ht.2.1, le_rfl, ht.2.2⟩
  obtain ⟨y, ys, hys⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem hlo)
  have hhead := rowValues_head? F ht
  rw [hys] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst y
  rw [firstEarPath, hys]
  simp [firstEarSegment]

theorem firstEarPath_getLast? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (firstEarPath a s F t).getLast? =
      some (rowPoint F t (rowUpper a s F t)
        (s - t - rowUpper a s F t)) := by
  have hlast := rowValues_getLast? F ht
  have hmem : rowUpper a s F t ∈ (rowValues a s F t).getLast? := by
    simpa [hlast]
  have hdecomp := List.dropLast_append_getLast?
    (rowUpper a s F t) hmem
  have hnot : ¬MiddleInternal a s F t (rowUpper a s F t) := by
    have hu := rowUpper_succ a s F t
    simp only [MiddleInternal, not_and]
    intro _
    rcases hu with hu | hu <;> omega
  rw [firstEarPath, ← hdecomp, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, firstEarSegment, dif_neg hnot,
    List.getLast?_append_of_ne_nil _ (by simp)]
  simp

/-- Exact population of the simultaneous-ear path: the first row together
with precisely the internal vertices of the middle row. -/
theorem mem_firstEarPath_iff {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) (x : Fin 3 → ℕ) :
    x ∈ firstEarPath a s F t ↔
      x ∈ rowVertices a s F t ∨
        (x ∈ rowVertices a s F (t + 1) ∧
          MiddleInternal a s F t (x F.horizontalCoord)) := by
  rw [firstEarPath, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hx⟩
    by_cases h : MiddleInternal a s F t y
    · rw [firstEarSegment, dif_pos h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · left
        rw [rowVertices, List.mem_map]
        exact ⟨y, hy, hx.symm⟩
      · right
        subst x
        constructor
        · rw [rowVertices, List.mem_map]
          refine ⟨y, ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, h.1.le, h.2.le⟩
        · simpa using h
    · rw [firstEarSegment, dif_neg h] at hx
      simp only [List.mem_singleton] at hx
      left
      rw [rowVertices, List.mem_map]
      exact ⟨y, hy, hx.symm⟩
  · rintro (hx | ⟨hx, hint⟩)
    · rw [rowVertices, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, by simp [firstEarSegment]⟩
    · rw [rowVertices, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hint' : MiddleInternal a s F t y := by simpa using hint
      exact ⟨y, (middleInternal_fits_first F ht hint').1, by
        simp [firstEarSegment, dif_pos hint']⟩

/-- **Lemma 3.2, first-terminal orientation.**  All internal middle-row
vertices are installed as simultaneous ears on the first row.  The remaining
two middle-row endpoints join the first-row ear path to the reversed last
row, so all four extreme cross-edges occur in the cycle. -/
theorem terminal_three_row_cycle_first {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2)) :
    IsHamiltonCycle
      (inducedListedGraph (Gamma a s)
        ((rowVertices a s F t).toFinset ∪
          (rowVertices a s F (t + 1)).toFinset ∪
          (rowVertices a s F (t + 2)).toFinset))
      (firstTerminalThreeRowWord a s F t) := by
  let P := firstEarPath a s F t
  let C := rowVertices a s F (t + 2)
  let MR := rowPoint F (t + 1) (rowUpper a s F (t + 1))
    (s - (t + 1) - rowUpper a s F (t + 1))
  let ML := rowPoint F (t + 1) (rowLower a s F (t + 1))
    (s - (t + 1) - rowLower a s F (t + 1))
  let S := MR :: (C.reverse ++ [ML])
  rw [firstTerminalThreeRowWord]
  simp only [List.append_assoc]
  change IsHamiltonCycle
    (inducedListedGraph (Gamma a s)
      ((rowVertices a s F t).toFinset ∪
        (rowVertices a s F (t + 1)).toFinset ∪
        (rowVertices a s F (t + 2)).toFinset))
    (P ++ S)
  have hmidlen := middle_row_nonsingleton F hhor hrem ht ht1 ht2
  rw [rowVertices_length F ht1] at hmidlen
  have hmidbounds : rowLower a s F (t + 1) ≤
      rowUpper a s F (t + 1) := ht1.2.2
  have hmidlt : rowLower a s F (t + 1) <
      rowUpper a s F (t + 1) := by
    by_contra h
    have heq : rowLower a s F (t + 1) =
        rowUpper a s F (t + 1) :=
      Nat.le_antisymm hmidbounds (Nat.le_of_not_gt h)
    rw [heq] at hmidlen
    simp at hmidlen
  have hMRneML : MR ≠ ML := by
    intro h
    have hcoords := (rowPoint_eq_iff F).mp h
    simp only [MR, ML] at hcoords
    omega
  have hMRnotP : MR ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_firstEarPath_iff F ht ht1] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [MR, rowPoint_rowCoord] at hr
      omega
    · simp [MR, MiddleInternal] at h
  have hMLnotP : ML ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_firstEarPath_iff F ht ht1] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [ML, rowPoint_rowCoord] at hr
      omega
    · simp [ML, MiddleInternal] at h
  have hMRnotC : MR ∉ C := by
    intro h
    have hr := (mem_rowVertices_iff F).mp h |>.2
    simp only [MR, rowPoint_rowCoord] at hr
    omega
  have hMLnotC : ML ∉ C := by
    intro h
    have hr := (mem_rowVertices_iff F).mp h |>.2
    simp only [ML, rowPoint_rowCoord] at hr
    omega
  have hCnodup : C.reverse.Nodup :=
    List.nodup_reverse.mpr (rowVertices_nodup a s F (t + 2))
  have hSnodup : S.Nodup := by
    simp only [S]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hCnodup, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_reverse,
        List.mem_singleton, not_or]
      exact ⟨hMRnotC, hMRneML⟩
    · intro x hx y hy
      simp only [List.mem_reverse] at hx
      simp only [List.mem_singleton] at hy
      subst y
      intro hxy
      exact hMLnotC (hxy ▸ hx)
  have hPdisjS : ∀ x ∈ P, ∀ y ∈ S, x ≠ y := by
    intro x hx y hy hxy
    simp only [S] at hy
    simp only [List.mem_cons, List.mem_append, List.mem_reverse,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact hMRnotP (hxy ▸ hx)
    · subst y
      simp only [P] at hx
      rw [mem_firstEarPath_iff F ht ht1] at hx
      have hyr := (mem_rowVertices_iff F).mp hy |>.2
      rcases hx with hx | ⟨hx, _⟩
      · have hxr := (mem_rowVertices_iff F).mp hx |>.2
        omega
      · have hxr := (mem_rowVertices_iff F).mp hx |>.2
        omega
    · exact hMLnotP (hxy ▸ hx)
  have hnodup : (P ++ S).Nodup := by
    rw [List.nodup_append]
    exact ⟨firstEarPath_nodup F t, hSnodup, hPdisjS⟩
  have hPne : P ≠ [] := by
    intro h
    have hp := firstEarPath_head? F ht
    simp only [P] at h
    rw [h] at hp
    simp at hp
  have hCne : C ≠ [] := rowVertices_ne_nil F ht2
  have hlen : 3 ≤ (P ++ S).length := by
    have hp0 : P.length ≠ 0 := by
      intro h
      exact hPne (List.eq_nil_of_length_eq_zero h)
    have hc0 : C.length ≠ 0 := by
      intro h
      exact hCne (List.eq_nil_of_length_eq_zero h)
    have hp : 0 < P.length := Nat.pos_of_ne_zero hp0
    have hc : 0 < C.length := Nat.pos_of_ne_zero hc0
    simp only [List.length_append, S, List.length_cons,
      List.length_reverse, List.length_singleton]
    omega
  have hCrevchain : C.reverse.IsChain DirectedUnitTransfer := by
    rw [List.isChain_reverse]
    exact (rowVertices_isChain F ht2).imp fun _ _ h =>
      directedUnitTransfer_symm h
  have hright12 : ∀ x ∈ ([MR] : List (Fin 3 → ℕ)).getLast?,
      ∀ y ∈ C.reverse.head?, DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    subst x
    have hheadrev : C.reverse.head? = C.getLast? := by
      rw [← List.getLast?_reverse]
      simp
    simp only [C] at hheadrev hy
    rw [hheadrev, rowVertices_getLast? F ht2] at hy
    simp only [Option.mem_some_iff] at hy
    subst y
    exact rightExtreme_adj F ht1 ht2
  have hleft12 : ∀ x ∈ C.reverse.getLast?,
      ∀ y ∈ ([ML] : List (Fin 3 → ℕ)).head?,
        DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst y
    have hlastrev : C.reverse.getLast? = C.head? :=
      List.getLast?_reverse
    simp only [C] at hlastrev hx
    rw [hlastrev, rowVertices_head? F ht2] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    exact directedUnitTransfer_symm (leftExtreme_adj F ht1 ht2)
  have hSchain : S.IsChain DirectedUnitTransfer := by
    simp only [S]
    rw [← List.singleton_append]
    exact (List.IsChain.singleton MR).append
      (hCrevchain.append (List.IsChain.singleton ML) hleft12) (by
        intro x hx y hy
        have hCrevne : C.reverse ≠ [] := by simpa using hCne
        have hhead : (C.reverse ++ [ML]).head? = C.reverse.head? :=
          List.head?_append_of_ne_nil C.reverse hCrevne
        have hyC : y ∈ C.reverse.head? := by
          rw [← hhead]
          exact hy
        exact hright12 x hx y hyC)
  have hright01 : ∀ x ∈ P.getLast?, ∀ y ∈ S.head?,
      DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [P] at hx
    rw [firstEarPath_getLast? F ht] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    simp only [S, List.head?_cons, Option.mem_some_iff] at hy
    subst y
    exact rightExtreme_adj F ht ht1
  have hchain : (P ++ S).IsChain DirectedUnitTransfer :=
    (firstEarPath_isChain F ht ht1).append hSchain hright01
  have hlastS : S.getLast? = some ML := by
    simp only [S]
    rw [List.getLast?_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have hclose : DirectedUnitTransfer
      ((P ++ S).getLast?.getD
        (rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)))
      (rowPoint F t (rowLower a s F t)
        (s - t - rowLower a s F t)) := by
    rw [List.getLast?_append_of_ne_nil _ (by
      intro h
      rw [h] at hlastS
      simp at hlastS), hlastS]
    simp only [Option.getD_some]
    exact directedUnitTransfer_symm (leftExtreme_adj F ht ht1)
  have hpopulation : ∀ x, x ∈ P ++ S ↔
      x ∈ rowVertices a s F t ∨
        x ∈ rowVertices a s F (t + 1) ∨
        x ∈ rowVertices a s F (t + 2) := by
    intro x
    constructor
    · intro hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [P] at hx
        rw [mem_firstEarPath_iff F ht ht1] at hx
        exact hx.elim Or.inl (fun h => Or.inr (Or.inl h.1))
      · simp only [S] at hx
        simp only [List.mem_cons, List.mem_append, List.mem_reverse,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · right; left
          rw [rowVertices, List.mem_map]
          refine ⟨rowUpper a s F (t + 1), ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, ht1.2.2, le_rfl⟩
        · exact Or.inr (Or.inr hx)
        · right; left
          rw [rowVertices, List.mem_map]
          refine ⟨rowLower a s F (t + 1), ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, le_rfl, ht1.2.2⟩
    · rintro (hx | hx | hx)
      · rw [List.mem_append]
        left
        simp only [P]
        rw [mem_firstEarPath_iff F ht ht1]
        exact Or.inl hx
      · rw [rowVertices, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyb := (mem_rowValues_iff.mp hy).2.2
        have hylow := hyb.1
        have hyup := hyb.2
        by_cases hlo : y = rowLower a s F (t + 1)
        · rw [List.mem_append]
          right
          simp only [S]
          simp [hlo, ML]
        · by_cases hup : y = rowUpper a s F (t + 1)
          · rw [List.mem_append]
            right
            simp only [S]
            simp [hup, MR]
          · rw [List.mem_append]
            left
            simp only [P]
            rw [mem_firstEarPath_iff F ht ht1]
            right
            constructor
            · rw [rowVertices, List.mem_map]
              exact ⟨y, hy, rfl⟩
            · simp only [rowPoint_horizontalCoord, MiddleInternal]
              omega
      · rw [List.mem_append]
        right
        simp only [S]
        simp only [List.mem_cons, List.mem_append, List.mem_reverse,
          List.not_mem_nil, or_false]
        exact Or.inr (Or.inl hx)
  have hhead := firstEarPath_head? F ht
  obtain ⟨x, xs, hword⟩ : ∃ x xs, P ++ S = x :: xs := by
    exact List.exists_cons_of_ne_nil (by
      intro h
      have : P = [] := List.eq_nil_of_append_eq_nil h |>.1
      exact hPne this)
  have hx : x = rowPoint F t (rowLower a s F t)
      (s - t - rowLower a s F t) := by
    have hphead : (P ++ S).head? = P.head? :=
      List.head?_append_of_ne_nil P hPne
    have htotal : (P ++ S).head? = some
        (rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)) := by
      rw [hphead]
      simpa only [P] using hhead
    rw [hword] at htotal
    simpa using htotal
  rw [hword] at hnodup hlen hchain hclose hpopulation ⊢
  subst x
  refine ⟨hnodup, hlen, ?_, ?_⟩
  · intro x
    simpa [inducedListedGraph] using hpopulation x
  · have hclose' : DirectedUnitTransfer
        (xs.getLast?.getD
          (rowPoint F t (rowLower a s F t)
            (s - t - rowLower a s F t)))
        (rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)) := by
      rw [List.getLast?_cons] at hclose
      exact hclose
    exact cyclePairs_adj_of_isChain _ _ hchain hclose'

#print axioms firstEarSegment_ne_nil
#print axioms mem_firstEarSegment_horizontal
#print axioms firstEarSegment_nodup
#print axioms firstEarSegment_isChain
#print axioms firstEarSegments_connect
#print axioms rowValues_isChain_succ
#print axioms rowValues_isChain_with_mem
#print axioms firstEarPath_isChain
#print axioms firstEarPath_nodup
#print axioms rowValues_head?
#print axioms rowValues_getLast?
#print axioms firstEarPath_head?
#print axioms firstEarPath_getLast?
#print axioms mem_firstEarPath_iff
#print axioms terminal_three_row_cycle_first

#print axioms MiddleInternal
#print axioms firstEarSegment
#print axioms firstEarPath
#print axioms firstTerminalThreeRowWord
#print axioms middleInternal_fits_first
#print axioms middle_row_nonsingleton

end Brualdi.RealizationGraph.CycleTheorem
