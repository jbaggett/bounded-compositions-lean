/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BothTerminalChain

/-!
# The four-row middle-gap bridge

The lower two rows are traversed by `firstEarPath`, capped by the two
endpoints of their second row.  The upper two rows use the reflected
`lastEarPath`.  Reversing the upper path and joining corresponding endpoints
with the two middle-gap extreme edges gives the required spanning cycle.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

def lowerBridgePath (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  rowPoint F (t + 1) (rowLower a s F (t + 1))
      (s - (t + 1) - rowLower a s F (t + 1)) ::
    firstEarPath a s F t ++
    [rowPoint F (t + 1) (rowUpper a s F (t + 1))
      (s - (t + 1) - rowUpper a s F (t + 1))]

def upperBridgePath (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  rowPoint F (t + 2) (rowLower a s F (t + 2))
      (s - (t + 2) - rowLower a s F (t + 2)) ::
    lastEarPath a s F (t + 1) ++
    [rowPoint F (t + 2) (rowUpper a s F (t + 2))
      (s - (t + 2) - rowUpper a s F (t + 2))]

def fourRowBridgeWord (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  lowerBridgePath a s F t ++ (upperBridgePath a s F t).reverse

theorem fourRowMiddleGapBridge : FourRowMiddleGapBridgeResidue := by
  intro a s F t ha hrows e f heper hfper hecross hfcross _
  have ht := hrows t (by omega) (by omega)
  have ht1 := hrows (t + 1) (by omega) (by omega)
  have ht2 := hrows (t + 2) (by omega) (by omega)
  have ht3 := hrows (t + 3) (by omega) (by omega)
  let P := firstEarPath a s F t
  let Q := lastEarPath a s F (t + 1)
  let ML1 := rowPoint F (t + 1) (rowLower a s F (t + 1))
    (s - (t + 1) - rowLower a s F (t + 1))
  let MR1 := rowPoint F (t + 1) (rowUpper a s F (t + 1))
    (s - (t + 1) - rowUpper a s F (t + 1))
  let ML2 := rowPoint F (t + 2) (rowLower a s F (t + 2))
    (s - (t + 2) - rowLower a s F (t + 2))
  let MR2 := rowPoint F (t + 2) (rowUpper a s F (t + 2))
    (s - (t + 2) - rowUpper a s F (t + 2))
  let L := ML1 :: (P ++ [MR1])
  let U := ML2 :: (Q ++ [MR2])
  let cyc := L ++ U.reverse
  have hlen1 := middle_row_nonsingleton F
    (ha F.horizontalCoord) (ha F.remainingCoord) ht ht1 ht2
  have hlen2 := middle_row_nonsingleton F
    (ha F.horizontalCoord) (ha F.remainingCoord) ht1 ht2 ht3
  rw [rowVertices_length F ht1] at hlen1
  rw [rowVertices_length F ht2] at hlen2
  have hlt1 : rowLower a s F (t + 1) < rowUpper a s F (t + 1) := by
    omega
  have hlt2 : rowLower a s F (t + 2) < rowUpper a s F (t + 2) := by
    omega
  have hML1neMR1 : ML1 ≠ MR1 := by
    intro h
    have hc := (rowPoint_eq_iff F).mp h
    omega
  have hML2neMR2 : ML2 ≠ MR2 := by
    intro h
    have hc := (rowPoint_eq_iff F).mp h
    omega
  have hML1notP : ML1 ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_firstEarPath_iff F ht ht1] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [ML1, rowPoint_rowCoord] at hr
      omega
    · simp [ML1, MiddleInternal] at h
  have hMR1notP : MR1 ∉ P := by
    intro h
    simp only [P] at h
    rw [mem_firstEarPath_iff F ht ht1] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [MR1, rowPoint_rowCoord] at hr
      omega
    · simp [MR1, MiddleInternal] at h
  have hML2notQ : ML2 ∉ Q := by
    intro h
    simp only [Q] at h
    rw [mem_lastEarPath_iff F ht2 ht3] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [ML2, rowPoint_rowCoord] at hr
      omega
    · simp [ML2, MiddleInternal] at h
  have hMR2notQ : MR2 ∉ Q := by
    intro h
    simp only [Q] at h
    rw [mem_lastEarPath_iff F ht2 ht3] at h
    rcases h with h | ⟨_, h⟩
    · have hr := (mem_rowVertices_iff F).mp h |>.2
      simp only [MR2, rowPoint_rowCoord] at hr
      omega
    · simp [MR2, MiddleInternal] at h
  have hLnodup : L.Nodup := by
    simp only [L]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, firstEarPath_nodup F t, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hML1notP, hML1neMR1⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      intro h
      exact hMR1notP (h ▸ hx)
  have hUnodup : U.Nodup := by
    simp only [U]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, lastEarPath_nodup F (t + 1), by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hML2notQ, hML2neMR2⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      intro h
      exact hMR2notQ (h ▸ hx)
  have hLpop : ∀ x, x ∈ L ↔
      x ∈ rowVertices a s F t ∨ x ∈ rowVertices a s F (t + 1) := by
    intro x
    constructor
    · intro hx
      simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · right
        rw [rowVertices, List.mem_map]
        exact ⟨_, rowLower_mem F ht1, rfl⟩
      · simp only [P] at hx
        rw [mem_firstEarPath_iff F ht ht1] at hx
        exact hx.elim Or.inl (fun h => Or.inr h.1)
      · right
        rw [rowVertices, List.mem_map]
        exact ⟨_, rowUpper_mem F ht1, rfl⟩
    · rintro (hx | hx)
      · simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false]
        right; left
        simp only [P]
        rw [mem_firstEarPath_iff F ht ht1]
        exact Or.inl hx
      · rw [rowVertices, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hb := (mem_rowValues_iff.mp hy).2.2
        have hlow := hb.1
        have hupp := hb.2
        by_cases hlo : y = rowLower a s F (t + 1)
        · simp [L, ML1, hlo]
        · by_cases hup : y = rowUpper a s F (t + 1)
          · simp [L, MR1, hup]
          · simp only [L, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false]
            right; left
            simp only [P]
            rw [mem_firstEarPath_iff F ht ht1]
            right
            constructor
            · rw [rowVertices, List.mem_map]
              exact ⟨y, hy, rfl⟩
            · simp only [rowPoint_horizontalCoord, MiddleInternal]
              omega
  have hUpop : ∀ x, x ∈ U ↔
      x ∈ rowVertices a s F (t + 2) ∨
        x ∈ rowVertices a s F (t + 3) := by
    intro x
    constructor
    · intro hx
      simp only [U, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · left
        rw [rowVertices, List.mem_map]
        exact ⟨_, rowLower_mem F ht2, rfl⟩
      · simp only [Q] at hx
        rw [mem_lastEarPath_iff F ht2 ht3] at hx
        exact hx.elim (fun h => Or.inr h) (fun h => Or.inl h.1)
      · left
        rw [rowVertices, List.mem_map]
        exact ⟨_, rowUpper_mem F ht2, rfl⟩
    · rintro (hx | hx)
      · rw [rowVertices, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hb := (mem_rowValues_iff.mp hy).2.2
        have hlow := hb.1
        have hupp := hb.2
        by_cases hlo : y = rowLower a s F (t + 2)
        · simp [U, ML2, hlo]
        · by_cases hup : y = rowUpper a s F (t + 2)
          · simp [U, MR2, hup]
          · simp only [U, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false]
            right; left
            simp only [Q]
            rw [mem_lastEarPath_iff F ht2 ht3]
            right
            constructor
            · rw [rowVertices, List.mem_map]
              exact ⟨y, hy, rfl⟩
            · simp only [rowPoint_horizontalCoord, MiddleInternal]
              change rowLower a s F (t + 2) < y ∧
                y < rowUpper a s F (t + 2)
              omega
      · simp only [U, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false]
        right; left
        simp only [Q]
        rw [mem_lastEarPath_iff F ht2 ht3]
        exact Or.inl hx
  have hnodup : cyc.Nodup := by
    simp only [cyc]
    rw [List.nodup_append]
    refine ⟨hLnodup, List.nodup_reverse.mpr hUnodup, ?_⟩
    intro x hx y hy hxy
    have hx' := (hLpop x).mp hx
    have hy' := (hUpop y).mp (List.mem_reverse.mp hy)
    subst y
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    all_goals
      have hrx := (mem_rowVertices_iff F).mp hx' |>.2
      have hry := (mem_rowVertices_iff F).mp hy' |>.2
      omega
  have hPne : P ≠ [] := by
    intro h
    have hp := firstEarPath_head? F ht
    simp only [P] at h
    rw [h] at hp
    simp at hp
  have hQne : Q ≠ [] := by
    intro h
    have hp := lastEarPath_head? F ht3
    simp only [Q] at h
    rw [h] at hp
    simp at hp
  have hLhead : L.head? = some ML1 := by simp [L]
  have hLlast : L.getLast? = some MR1 := by
    simp only [L]
    rw [List.getLast?_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have hUhead : U.head? = some ML2 := by simp [U]
  have hUlast : U.getLast? = some MR2 := by
    simp only [U]
    rw [List.getLast?_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have hLchain : L.IsChain DirectedUnitTransfer := by
    have hright : ∀ x ∈ P.getLast?, ∀ y ∈ ([MR1] : List (Fin 3 → ℕ)).head?,
        DirectedUnitTransfer x y := by
      intro x hx y hy
      simp only [P] at hx
      rw [firstEarPath_getLast? F ht] at hx
      simp only [Option.mem_some_iff, List.head?_singleton] at hx hy
      subst x
      subst y
      exact rightExtreme_adj F ht ht1
    have hleft : ∀ x ∈ ([ML1] : List (Fin 3 → ℕ)).getLast?,
        ∀ y ∈ (P ++ [MR1]).head?, DirectedUnitTransfer x y := by
      intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
      subst x
      have hhead : (P ++ [MR1]).head? = P.head? :=
        List.head?_append_of_ne_nil P hPne
      rw [hhead] at hy
      simp only [P] at hy
      rw [firstEarPath_head? F ht] at hy
      simp only [Option.mem_some_iff] at hy
      subst y
      exact directedUnitTransfer_symm (leftExtreme_adj F ht ht1)
    change (ML1 :: (P ++ [MR1])).IsChain DirectedUnitTransfer
    simpa only [List.singleton_append] using
      (List.IsChain.singleton ML1).append
        ((firstEarPath_isChain F ht ht1).append
          (List.IsChain.singleton MR1) hright) hleft
  have hUchain : U.IsChain DirectedUnitTransfer := by
    have hright : ∀ x ∈ Q.getLast?, ∀ y ∈ ([MR2] : List (Fin 3 → ℕ)).head?,
        DirectedUnitTransfer x y := by
      intro x hx y hy
      simp only [Q] at hx
      rw [lastEarPath_getLast? F ht3] at hx
      simp only [Option.mem_some_iff, List.head?_singleton] at hx hy
      subst x
      subst y
      exact directedUnitTransfer_symm (rightExtreme_adj F ht2 ht3)
    have hleft : ∀ x ∈ ([ML2] : List (Fin 3 → ℕ)).getLast?,
        ∀ y ∈ (Q ++ [MR2]).head?, DirectedUnitTransfer x y := by
      intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
      subst x
      have hhead : (Q ++ [MR2]).head? = Q.head? :=
        List.head?_append_of_ne_nil Q hQne
      rw [hhead] at hy
      simp only [Q] at hy
      rw [lastEarPath_head? F ht3] at hy
      simp only [Option.mem_some_iff] at hy
      subst y
      exact leftExtreme_adj F ht2 ht3
    change (ML2 :: (Q ++ [MR2])).IsChain DirectedUnitTransfer
    simpa only [List.singleton_append] using
      (List.IsChain.singleton ML2).append
        ((lastEarPath_isChain F ht2 ht3).append
          (List.IsChain.singleton MR2) hright) hleft
  have hUrevchain : U.reverse.IsChain DirectedUnitTransfer := by
    rw [List.isChain_reverse]
    exact hUchain.imp fun _ _ h => directedUnitTransfer_symm h
  have hjoin : ∀ x ∈ L.getLast?, ∀ y ∈ U.reverse.head?,
      DirectedUnitTransfer x y := by
    intro x hx y hy
    rw [hLlast] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    rw [List.head?_reverse, hUlast] at hy
    simp only [Option.mem_some_iff] at hy
    subst y
    exact rightExtreme_adj F ht1 ht2
  have hchain : cyc.IsChain DirectedUnitTransfer := by
    simp only [cyc]
    exact hLchain.append hUrevchain hjoin
  have hclose : DirectedUnitTransfer (cyc.getLast?.getD ML1) ML1 := by
    simp only [cyc]
    rw [List.getLast?_append_of_ne_nil _ (by simp [U]),
      List.getLast?_reverse, hUhead]
    simp only [Option.getD_some]
    exact directedUnitTransfer_symm (leftExtreme_adj F ht1 ht2)
  have hlen : 3 ≤ cyc.length := by
    have hPlen : 0 < P.length := Nat.pos_of_ne_zero fun h =>
      hPne (List.eq_nil_of_length_eq_zero h)
    simp only [cyc, L, List.length_append, List.length_cons,
      List.length_nil, List.length_reverse]
    omega
  have hpop : ∀ x, x ∈ cyc ↔
      x ∈ rowVertices a s F t ∨ x ∈ rowVertices a s F (t + 1) ∨
        x ∈ rowVertices a s F (t + 2) ∨
          x ∈ rowVertices a s F (t + 3) := by
    intro x
    simp only [cyc, List.mem_append, List.mem_reverse]
    rw [hLpop, hUpop]
    tauto
  obtain ⟨x, xs, hword⟩ : ∃ x xs, cyc = x :: xs := by
    exact List.exists_cons_of_ne_nil (by simp [cyc, L])
  have hx : x = ML1 := by
    have hhead : cyc.head? = some ML1 := by
      simp only [cyc]
      rw [List.head?_append_of_ne_nil L (by simp [L]), hLhead]
    rw [hword] at hhead
    simpa using hhead
  have hcyc : IsHamiltonCycle
      (inducedListedGraph (Gamma a s) (stripVertices a s F t 4)) cyc := by
    rw [hword] at hnodup hlen hchain hclose hpop ⊢
    subst x
    refine ⟨hnodup, hlen, ?_, ?_⟩
    · intro z
      simpa [stripVertices, List.range', inducedListedGraph] using hpop z
    · have hclose' : DirectedUnitTransfer (xs.getLast?.getD ML1) ML1 := by
        rw [List.getLast?_cons] at hclose
        exact hclose
      exact cyclePairs_adj_of_isChain _ _ hchain hclose'
  have hleft :
      (rowPoint F (t + 2) (rowLower a s F (t + 2))
          (s - (t + 2) - rowLower a s F (t + 2)),
        rowPoint F (t + 1) (rowLower a s F (t + 1))
          (s - (t + 1) - rowLower a s F (t + 1))) ∈ cyclePairs cyc := by
    simp only [cyc]
    apply closing_pair_mem_cyclePairs_append
    · exact hLhead
    · rw [List.getLast?_reverse, hUhead]
  have hright :
      (rowPoint F (t + 1) (rowUpper a s F (t + 1))
          (s - (t + 1) - rowUpper a s F (t + 1)),
        rowPoint F (t + 2) (rowUpper a s F (t + 2))
          (s - (t + 2) - rowUpper a s F (t + 2))) ∈ cyclePairs cyc := by
    simp only [cyc]
    apply pair_mem_cyclePairs_append_boundary
    · exact hLlast
    · rw [List.head?_reverse, hUlast]
  have heext : ExtremeCrossEdgeAt a s F (t + 1) e :=
    (crossEdge_perimeter_iff_extreme F
      (crossEdgeAt_of_crossesRowGap F hecross)).mp heper
  have hfext : ExtremeCrossEdgeAt a s F (t + 1) f :=
    (crossEdge_perimeter_iff_extreme F
      (crossEdgeAt_of_crossesRowGap F hfcross)).mp hfper
  refine ⟨cyc, ?_,
    extremeCrossEdge_onCycle_of_boundary_pairs F cyc hleft hright heext,
    extremeCrossEdge_onCycle_of_boundary_pairs F cyc hleft hright hfext⟩
  simpa [stripVertices] using hcyc

#print axioms lowerBridgePath
#print axioms upperBridgePath
#print axioms fourRowBridgeWord
#print axioms fourRowMiddleGapBridge

end Brualdi.RealizationGraph.CycleTheorem
