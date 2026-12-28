/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.TerminalThreeRows

/-!
# Reflected terminal three-row cycle

This file proves the reflected half of Lemma 3.2 directly.  An internal
middle-row vertex at horizontal coordinate `y + 1` is inserted between the
last-row vertices at `y` and `y + 1`.  Reversing that ear path gives the
perimeter orientation used by the final cycle and leaves every horizontal
edge of the first row untouched.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

/-- A last-row vertex at `y`, followed by the middle-row ear at `y+1` when
that middle vertex is internal. -/
def lastEarSegment (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame)
    (t y : ℕ) : List (Fin 3 → ℕ) :=
  rowPoint F (t + 2) y (s - (t + 2) - y) ::
    if _h : MiddleInternal a s F t (y + 1) then
      [rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1))]
    else []

/-- Increasing last-row path with all internal middle-row ears installed. -/
def lastEarPath (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  (rowValues a s F (t + 2)).flatMap (lastEarSegment a s F t)

/-- Explicit reflected terminal three-row cycle word. -/
def lastTerminalThreeRowWord (a : Fin 3 → ℕ) (s : ℕ)
    (F : RowFrame) (t : ℕ) : List (Fin 3 → ℕ) :=
  rowVertices a s F t ++
    [rowPoint F (t + 1) (rowUpper a s F (t + 1))
      (s - (t + 1) - rowUpper a s F (t + 1))] ++
    (lastEarPath a s F t).reverse ++
    [rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1))]

/-- Formula (1.9), in the reflected direction, supplies the two consecutive
last-row vertices under every internal middle-row vertex. -/
theorem middleInternal_fits_last {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht2 : NonemptyRow a s F (t + 2))
    (hmid : MiddleInternal a s F t y) :
    y - 1 ∈ rowValues a s F (t + 2) ∧
      y ∈ rowValues a s F (t + 2) := by
  have hl : rowLower a s F (t + 2) = rowLower a s F (t + 1) ∨
      rowLower a s F (t + 1) = rowLower a s F (t + 2) + 1 := by
    simpa [Nat.add_assoc] using rowLower_succ a s F (t + 1)
  have hu : rowUpper a s F (t + 2) = rowUpper a s F (t + 1) ∨
      rowUpper a s F (t + 1) = rowUpper a s F (t + 2) + 1 := by
    simpa [Nat.add_assoc] using rowUpper_succ a s F (t + 1)
  have hmid' := hmid
  simp only [MiddleInternal] at hmid'
  have hypos : 0 < y := by
    omega
  have hlow : rowLower a s F (t + 2) ≤ y - 1 := by
    rcases hl with hl | hl <;> omega
  have hupp : y ≤ rowUpper a s F (t + 2) := by
    rcases hu with hu | hu <;> omega
  rw [mem_rowValues_iff, mem_rowValues_iff]
  constructor
  · exact ⟨ht2.1, ht2.2.1, hlow, by omega⟩
  · exact ⟨ht2.1, ht2.2.1, by omega, hupp⟩

@[simp]
theorem lastEarSegment_ne_nil (a : Fin 3 → ℕ) (s : ℕ)
    (F : RowFrame) (t y : ℕ) : lastEarSegment a s F t y ≠ [] := by
  simp [lastEarSegment]

theorem lastEarSegment_nodup {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t y : ℕ) :
    (lastEarSegment a s F t y).Nodup := by
  by_cases h : MiddleInternal a s F t (y + 1)
  · rw [lastEarSegment, dif_pos h]
    simp [rowPoint_eq_iff]
  · rw [lastEarSegment, dif_neg h]
    simp

theorem lastEarSegment_isChain {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht2 : NonemptyRow a s F (t + 2)) :
    (lastEarSegment a s F t y).IsChain DirectedUnitTransfer := by
  by_cases h : MiddleInternal a s F t (y + 1)
  · rw [lastEarSegment, dif_pos h]
    simp only [List.isChain_pair]
    have e := skewCross_directedUnitTransfer F ht2.2.1
      (Nat.zero_lt_succ y)
      (h.2.le.trans (min_le_right _ _))
    simpa using directedUnitTransfer_symm e
  · rw [lastEarSegment, dif_neg h]
    exact List.IsChain.singleton _

theorem lastEarSegments_connect {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2))
    (hy : y ∈ rowValues a s F (t + 2))
    (hy1 : y + 1 ∈ rowValues a s F (t + 2)) :
    ∀ x ∈ (lastEarSegment a s F t y).getLast?,
      ∀ z ∈ (lastEarSegment a s F t (y + 1)).head?,
        DirectedUnitTransfer x z := by
  intro x hx z hz
  have hz' : z = rowPoint F (t + 2) (y + 1)
      (s - (t + 2) - (y + 1)) := by
    simpa [lastEarSegment] using hz.symm
  subst z
  by_cases h : MiddleInternal a s F t (y + 1)
  · have hx' : x = rowPoint F (t + 1) (y + 1)
        (s - (t + 1) - (y + 1)) := by
      symm
      simpa [lastEarSegment, dif_pos h] using hx
    subst x
    apply straightCross_directedUnitTransfer F ht2.2.1
    exact (le_min_iff.mp (mem_rowValues_iff.mp hy1).2.2.2).2
  · have hx' : x = rowPoint F (t + 2) y
        (s - (t + 2) - y) := by
      symm
      simpa [lastEarSegment, dif_neg h] using hx
    subst x
    apply horizontal_directedUnitTransfer F ht2.2.1
    exact (le_min_iff.mp (mem_rowValues_iff.mp hy1).2.2.2).2

theorem lastEarPath_isChain {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2)) :
    (lastEarPath a s F t).IsChain DirectedUnitTransfer := by
  change (List.flatten ((rowValues a s F (t + 2)).map
    (lastEarSegment a s F t))).IsChain DirectedUnitTransfer
  rw [List.isChain_flatten (by simp)]
  constructor
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨y, _, rfl⟩ := hl
    exact lastEarSegment_isChain F ht2
  · rw [List.isChain_map]
    apply (rowValues_isChain_with_mem F ht2).imp
    intro y z hyz x hx w hw
    rcases hyz with ⟨hyz, hy, hz⟩
    subst z
    exact lastEarSegments_connect F ht1 ht2 hy hz x hx w hw

theorem lastEarSegments_disjoint {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y z : ℕ} (hyz : y ≠ z) :
    List.Disjoint (lastEarSegment a s F t y)
      (lastEarSegment a s F t z) := by
  rw [List.disjoint_left]
  intro x hxy hxz
  have hxy' : x = rowPoint F (t + 2) y (s - (t + 2) - y) ∨
      x = rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1)) := by
    by_cases hy : MiddleInternal a s F t (y + 1)
    · rw [lastEarSegment, dif_pos hy] at hxy
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hxy
    · rw [lastEarSegment, dif_neg hy] at hxy
      exact Or.inl (by simpa using hxy)
  have hxz' : x = rowPoint F (t + 2) z (s - (t + 2) - z) ∨
      x = rowPoint F (t + 1) (z + 1) (s - (t + 1) - (z + 1)) := by
    by_cases hz : MiddleInternal a s F t (z + 1)
    · rw [lastEarSegment, dif_pos hz] at hxz
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hxz
    · rw [lastEarSegment, dif_neg hz] at hxz
      exact Or.inl (by simpa using hxz)
  rcases hxy' with hxy | hxy <;> rcases hxz' with hxz | hxz <;>
    subst x <;> simp only [rowPoint_eq_iff] at * <;> omega

theorem lastEarPath_nodup {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) (t : ℕ) : (lastEarPath a s F t).Nodup := by
  rw [lastEarPath, List.nodup_flatMap]
  constructor
  · intro y _
    exact lastEarSegment_nodup F t y
  · apply (rowValues_nodup a s F (t + 2)).imp
    intro y z hyz
    exact lastEarSegments_disjoint F hyz

theorem lastEarPath_head? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht2 : NonemptyRow a s F (t + 2)) :
    (lastEarPath a s F t).head? =
      some (rowPoint F (t + 2) (rowLower a s F (t + 2))
        (s - (t + 2) - rowLower a s F (t + 2))) := by
  have hlo : rowLower a s F (t + 2) ∈ rowValues a s F (t + 2) := by
    rw [mem_rowValues_iff]
    exact ⟨ht2.1, ht2.2.1, le_rfl, ht2.2.2⟩
  obtain ⟨y, ys, hys⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem hlo)
  have hhead := rowValues_head? F ht2
  rw [hys] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst y
  rw [lastEarPath, hys]
  simp [lastEarSegment]

theorem lastEarPath_getLast? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht2 : NonemptyRow a s F (t + 2)) :
    (lastEarPath a s F t).getLast? =
      some (rowPoint F (t + 2) (rowUpper a s F (t + 2))
        (s - (t + 2) - rowUpper a s F (t + 2))) := by
  have hlast := rowValues_getLast? F ht2
  have hmem : rowUpper a s F (t + 2) ∈
      (rowValues a s F (t + 2)).getLast? := by
    simpa [hlast]
  have hdecomp := List.dropLast_append_getLast?
    (rowUpper a s F (t + 2)) hmem
  have hnot : ¬MiddleInternal a s F t
      (rowUpper a s F (t + 2) + 1) := by
    have hu : rowUpper a s F (t + 2) = rowUpper a s F (t + 1) ∨
        rowUpper a s F (t + 1) = rowUpper a s F (t + 2) + 1 := by
      simpa [Nat.add_assoc] using rowUpper_succ a s F (t + 1)
    simp only [MiddleInternal, not_and]
    intro _
    rcases hu with hu | hu <;> omega
  rw [lastEarPath, ← hdecomp, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, lastEarSegment, dif_neg hnot,
    List.getLast?_append_of_ne_nil _ (by simp)]
  simp

/-- Exact population of the reflected ear path: the last row and precisely
the internal vertices of the middle row. -/
theorem mem_lastEarPath_iff {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2)) (x : Fin 3 → ℕ) :
    x ∈ lastEarPath a s F t ↔
      x ∈ rowVertices a s F (t + 2) ∨
        (x ∈ rowVertices a s F (t + 1) ∧
          MiddleInternal a s F t (x F.horizontalCoord)) := by
  rw [lastEarPath, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hx⟩
    by_cases h : MiddleInternal a s F t (y + 1)
    · rw [lastEarSegment, dif_pos h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · left
        rw [rowVertices, List.mem_map]
        exact ⟨y, hy, hx.symm⟩
      · right
        subst x
        constructor
        · rw [rowVertices, List.mem_map]
          refine ⟨y + 1, ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, h.1.le, h.2.le⟩
        · simpa using h
    · rw [lastEarSegment, dif_neg h] at hx
      simp only [List.mem_singleton] at hx
      left
      rw [rowVertices, List.mem_map]
      exact ⟨y, hy, hx.symm⟩
  · rintro (hx | ⟨hx, hint⟩)
    · rw [rowVertices, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, by simp [lastEarSegment]⟩
    · rw [rowVertices, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hint' : MiddleInternal a s F t y := by simpa using hint
      have hypos : 0 < y := by
        have := hint'.1
        omega
      refine ⟨y - 1, (middleInternal_fits_last F ht2 hint').1, ?_⟩
      have hpred : y - 1 + 1 = y := by omega
      simp [lastEarSegment, hpred, dif_pos hint']

/-- **Lemma 3.2, reflected last-terminal orientation.**  The first row is
left intact, while all internal middle-row vertices are simultaneous ears on
the last row. -/
theorem terminal_three_row_cycle_last {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1))
    (ht2 : NonemptyRow a s F (t + 2)) :
    IsHamiltonCycle
      (inducedListedGraph (Gamma a s)
        ((rowVertices a s F t).toFinset ∪
          (rowVertices a s F (t + 1)).toFinset ∪
          (rowVertices a s F (t + 2)).toFinset))
      (lastTerminalThreeRowWord a s F t) := by
  let C := rowVertices a s F t
  let P := lastEarPath a s F t
  let MR := rowPoint F (t + 1) (rowUpper a s F (t + 1))
    (s - (t + 1) - rowUpper a s F (t + 1))
  let ML := rowPoint F (t + 1) (rowLower a s F (t + 1))
    (s - (t + 1) - rowLower a s F (t + 1))
  let S := MR :: (P.reverse ++ [ML])
  rw [lastTerminalThreeRowWord]
  simp only [List.append_assoc]
  change IsHamiltonCycle
    (inducedListedGraph (Gamma a s)
      ((rowVertices a s F t).toFinset ∪
        (rowVertices a s F (t + 1)).toFinset ∪
        (rowVertices a s F (t + 2)).toFinset))
    (C ++ S)
  have hmidlen := middle_row_nonsingleton F hhor hrem ht ht1 ht2
  rw [rowVertices_length F ht1] at hmidlen
  have hmidbounds := ht1.2.2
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
    omega
  have hMRnotP : MR ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_lastEarPath_iff F ht1 ht2] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [MR, rowPoint_rowCoord] at hr
      omega
    · simp [MR, MiddleInternal] at h
  have hMLnotP : ML ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_lastEarPath_iff F ht1 ht2] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [ML, rowPoint_rowCoord] at hr
      omega
    · simp [ML, MiddleInternal] at h
  have hSnodup : S.Nodup := by
    simp only [S]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_reverse.mpr (lastEarPath_nodup F t),
      by simp, ?_⟩
    · simp only [List.mem_append, List.mem_reverse,
        List.mem_singleton, not_or]
      exact ⟨hMRnotP, hMRneML⟩
    · intro x hx y hy
      simp only [List.mem_reverse] at hx
      simp only [List.mem_singleton] at hy
      subst y
      intro hxy
      exact hMLnotP (hxy ▸ hx)
  have hCdisjS : ∀ x ∈ C, ∀ y ∈ S, x ≠ y := by
    intro x hx y hy hxy
    simp only [S] at hy
    simp only [List.mem_cons, List.mem_append, List.mem_reverse,
      List.not_mem_nil, or_false] at hy
    have hxr := (mem_rowVertices_iff F).mp hx |>.2
    rcases hy with hy | hy | hy
    · have hxMR : x = MR := hxy.trans hy
      subst x
      have hMRrow : MR F.rowCoord = t + 1 := by simp [MR]
      rw [hxMR, hMRrow] at hxr
      omega
    · subst y
      simp only [P] at hy
      rw [mem_lastEarPath_iff F ht1 ht2] at hy
      rcases hy with hy | ⟨hy, _⟩
      · have hyr := (mem_rowVertices_iff F).mp hy |>.2
        omega
      · have hyr := (mem_rowVertices_iff F).mp hy |>.2
        omega
    · have hxML : x = ML := hxy.trans hy
      subst x
      have hMLrow : ML F.rowCoord = t + 1 := by simp [ML]
      rw [hxML, hMLrow] at hxr
      omega
  have hnodup : (C ++ S).Nodup := by
    rw [List.nodup_append]
    exact ⟨rowVertices_nodup a s F t, hSnodup, hCdisjS⟩
  have hCne : C ≠ [] := rowVertices_ne_nil F ht
  have hPne : P ≠ [] := by
    intro h
    have hp := lastEarPath_head? F ht2
    simp only [P] at h
    rw [h] at hp
    simp at hp
  have hlen : 3 ≤ (C ++ S).length := by
    have hc0 : C.length ≠ 0 := by
      intro h
      exact hCne (List.eq_nil_of_length_eq_zero h)
    have hp0 : P.length ≠ 0 := by
      intro h
      exact hPne (List.eq_nil_of_length_eq_zero h)
    have hc := Nat.pos_of_ne_zero hc0
    have hp := Nat.pos_of_ne_zero hp0
    simp only [List.length_append, S, List.length_cons,
      List.length_reverse, List.length_singleton]
    omega
  have hPrevchain : P.reverse.IsChain DirectedUnitTransfer := by
    rw [List.isChain_reverse]
    exact (lastEarPath_isChain F ht1 ht2).imp fun _ _ h =>
      directedUnitTransfer_symm h
  have hright12 : ∀ x ∈ ([MR] : List (Fin 3 → ℕ)).getLast?,
      ∀ y ∈ P.reverse.head?, DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    subst x
    have hheadrev : P.reverse.head? = P.getLast? := by
      rw [← List.getLast?_reverse]
      simp
    simp only [P] at hheadrev hy
    rw [hheadrev, lastEarPath_getLast? F ht2] at hy
    simp only [Option.mem_some_iff] at hy
    subst y
    exact rightExtreme_adj F ht1 ht2
  have hleft12 : ∀ x ∈ P.reverse.getLast?,
      ∀ y ∈ ([ML] : List (Fin 3 → ℕ)).head?,
        DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst y
    have hlastrev : P.reverse.getLast? = P.head? :=
      List.getLast?_reverse
    simp only [P] at hlastrev hx
    rw [hlastrev, lastEarPath_head? F ht2] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    exact directedUnitTransfer_symm (leftExtreme_adj F ht1 ht2)
  have hSchain : S.IsChain DirectedUnitTransfer := by
    simp only [S]
    rw [← List.singleton_append]
    exact (List.IsChain.singleton MR).append
      (hPrevchain.append (List.IsChain.singleton ML) hleft12) (by
        intro x hx y hy
        have hPrevne : P.reverse ≠ [] := by simpa using hPne
        have hhead : (P.reverse ++ [ML]).head? = P.reverse.head? :=
          List.head?_append_of_ne_nil P.reverse hPrevne
        have hyP : y ∈ P.reverse.head? := by
          rw [← hhead]
          exact hy
        exact hright12 x hx y hyP)
  have hright01 : ∀ x ∈ C.getLast?, ∀ y ∈ S.head?,
      DirectedUnitTransfer x y := by
    intro x hx y hy
    simp only [C] at hx
    rw [rowVertices_getLast? F ht] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    simp only [S, List.head?_cons, Option.mem_some_iff] at hy
    subst y
    exact rightExtreme_adj F ht ht1
  have hchain : (C ++ S).IsChain DirectedUnitTransfer :=
    (rowVertices_isChain F ht).append hSchain hright01
  have hlastS : S.getLast? = some ML := by
    simp only [S]
    rw [List.getLast?_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have hclose : DirectedUnitTransfer
      ((C ++ S).getLast?.getD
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
  have hpopulation : ∀ x, x ∈ C ++ S ↔
      x ∈ rowVertices a s F t ∨
        x ∈ rowVertices a s F (t + 1) ∨
        x ∈ rowVertices a s F (t + 2) := by
    intro x
    constructor
    · intro hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · simp only [S] at hx
        simp only [List.mem_cons, List.mem_append, List.mem_reverse,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · right; left
          rw [rowVertices, List.mem_map]
          refine ⟨rowUpper a s F (t + 1), ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, ht1.2.2, le_rfl⟩
        · simp only [P] at hx
          rw [mem_lastEarPath_iff F ht1 ht2] at hx
          exact hx.elim (fun h => Or.inr (Or.inr h))
            (fun h => Or.inr (Or.inl h.1))
        · right; left
          rw [rowVertices, List.mem_map]
          refine ⟨rowLower a s F (t + 1), ?_, rfl⟩
          rw [mem_rowValues_iff]
          exact ⟨ht1.1, ht1.2.1, le_rfl, ht1.2.2⟩
    · rintro (hx | hx | hx)
      · rw [List.mem_append]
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
            right
            simp only [S]
            simp only [List.mem_cons, List.mem_append, List.mem_reverse,
              List.not_mem_nil, or_false]
            right; left
            simp only [P]
            rw [mem_lastEarPath_iff F ht1 ht2]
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
        right; left
        simp only [P]
        rw [mem_lastEarPath_iff F ht1 ht2]
        exact Or.inl hx
  have hhead := rowVertices_head? F ht
  obtain ⟨x, xs, hword⟩ : ∃ x xs, C ++ S = x :: xs := by
    exact List.exists_cons_of_ne_nil (by
      intro h
      have : C = [] := List.eq_nil_of_append_eq_nil h |>.1
      exact hCne this)
  have hx : x = rowPoint F t (rowLower a s F t)
      (s - t - rowLower a s F t) := by
    have hChead : C.head? = some
        (rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)) := by
      simpa only [C] using hhead
    have htotal : (C ++ S).head? = some
        (rowPoint F t (rowLower a s F t)
          (s - t - rowLower a s F t)) := by
      rw [List.head?_append_of_ne_nil C hCne]
      exact hChead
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

#print axioms lastEarSegment
#print axioms lastEarPath
#print axioms lastTerminalThreeRowWord
#print axioms middleInternal_fits_last
#print axioms lastEarSegment_ne_nil
#print axioms lastEarSegment_nodup
#print axioms lastEarSegment_isChain
#print axioms lastEarSegments_connect
#print axioms lastEarPath_isChain
#print axioms lastEarSegments_disjoint
#print axioms lastEarPath_nodup
#print axioms lastEarPath_head?
#print axioms lastEarPath_getLast?
#print axioms mem_lastEarPath_iff
#print axioms terminal_three_row_cycle_last

end Brualdi.RealizationGraph.CycleTheorem
