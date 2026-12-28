/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.RowForm
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Range

/-!
# Strip primitives for the three-coordinate cycle theorem

The constructions are explicit vertex lists.  In particular, the two-row
boundary word is the increasing lower row followed by the decreasing upper
row; the singleton-row case is therefore literally the boundary triangle.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

private theorem rowValues_eq_range' {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    rowValues a s F t = List.range' (rowLower a s F t)
      (rowUpper a s F t + 1 - rowLower a s F t) := by
  rw [rowValues, if_pos ⟨ht.1, ht.2.1⟩]

theorem rowVertices_length {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowVertices a s F t).length =
      rowUpper a s F t + 1 - rowLower a s F t := by
  simp [rowVertices, rowValues_eq_range' F ht]

theorem rowVertices_head? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowVertices a s F t).head? =
      some (rowPoint F t (rowLower a s F t)
        (s - t - rowLower a s F t)) := by
  rw [rowVertices, rowValues_eq_range' F ht, List.head?_map,
    List.head?_range']
  have hbounds := ht.2.2
  have hpos : rowUpper a s F t + 1 - rowLower a s F t ≠ 0 := by omega
  simp [hpos]

theorem rowVertices_getLast? {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowVertices a s F t).getLast? =
      some (rowPoint F t (rowUpper a s F t)
        (s - t - rowUpper a s F t)) := by
  rw [rowVertices, List.getLast?_map, rowValues_eq_range' F ht,
    List.getLast?_range']
  have hbounds := ht.2.2
  have hpos : rowUpper a s F t + 1 - rowLower a s F t ≠ 0 := by omega
  have hend : rowLower a s F t +
      (rowUpper a s F t + 1 - rowLower a s F t) - 1 =
      rowUpper a s F t := by
    rw [Nat.add_sub_of_le
      (by omega : rowLower a s F t ≤ rowUpper a s F t + 1)]
    omega
  simp [hpos, hend]

theorem rowVertices_ne_nil {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    rowVertices a s F t ≠ [] := by
  intro h
  have := rowVertices_head? F ht
  rw [h] at this
  simp at this

/-- Every ordinary consecutive pair in a row is horizontal. -/
theorem rowVertices_isChain {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t) :
    (rowVertices a s F t).IsChain DirectedUnitTransfer := by
  rw [rowVertices, rowValues_eq_range' F ht, List.range'_eq_map_range,
    List.isChain_map, List.isChain_map, List.isChain_range]
  intro n hn
  apply horizontal_directedUnitTransfer F ht.2.1
  have hu : rowUpper a s F t ≤ s - t := min_le_right _ _
  omega

theorem leftExtreme_adj {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    DirectedUnitTransfer
      (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t))
      (rowPoint F (t + 1) (rowLower a s F (t + 1))
        (s - (t + 1) - rowLower a s F (t + 1))) := by
  rcases rowLower_succ a s F t with heq | heq
  · rw [heq]
    apply straightCross_directedUnitTransfer F ht1.2.1
    have hle : rowLower a s F t ≤ s - (t + 1) := by
      rw [← heq]
      exact ht1.2.2.trans (min_le_right _ _)
    exact hle
  · have hpos : 0 < rowLower a s F t := by omega
    rw [show rowLower a s F (t + 1) = rowLower a s F t - 1 by omega]
    apply skewCross_directedUnitTransfer F ht1.2.1 hpos
    exact ht.2.2.trans (min_le_right _ _)

theorem rightExtreme_adj {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    DirectedUnitTransfer
      (rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t))
      (rowPoint F (t + 1) (rowUpper a s F (t + 1))
        (s - (t + 1) - rowUpper a s F (t + 1))) := by
  rcases rowUpper_succ a s F t with heq | heq
  · rw [heq]
    apply straightCross_directedUnitTransfer F ht1.2.1
    have hle : rowUpper a s F t ≤ s - (t + 1) := by
      rw [← heq]
      exact min_le_right (a F.horizontalCoord) (s - (t + 1))
    exact hle
  · have hpos : 0 < rowUpper a s F t := by
      have hlo := ht.2.2
      omega
    rw [show rowUpper a s F (t + 1) = rowUpper a s F t - 1 by omega]
    apply skewCross_directedUnitTransfer F ht1.2.1 hpos
    exact min_le_right (a F.horizontalCoord) (s - t)

/-- Adjacent nonempty rows have at least three vertices in total.  Equality
is the singleton-row triangle case. -/
theorem adjacent_rows_total_length {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    3 ≤ (rowVertices a s F t).length +
      (rowVertices a s F (t + 1)).length := by
  rw [rowVertices_length F ht, rowVertices_length F ht1]
  let q := s - (t + 1)
  have ht1s := ht1.2.1
  have hst : s - t = q + 1 := by
    dsimp [q]
    omega
  have h0 := ht.2.2
  have h1 := ht1.2.2
  simp only [rowLower, rowUpper] at h0 h1
  rw [hst] at h0
  change q - a F.remainingCoord ≤ min (a F.horizontalCoord) q at h1
  simp only [rowLower, rowUpper]
  rw [hst]
  change 3 ≤ min (a F.horizontalCoord) (q + 1) + 1 -
      ((q + 1) - a F.remainingCoord) +
    (min (a F.horizontalCoord) q + 1 - (q - a F.remainingCoord))
  by_cases hb : a F.horizontalCoord ≤ q
  · rw [min_eq_left hb, min_eq_left (hb.trans (Nat.le_succ q))]
    rw [min_eq_left hb] at h1
    rw [min_eq_left (hb.trans (Nat.le_succ q))] at h0
    by_cases hc : a F.remainingCoord ≤ q <;> omega
  · have hqb : q ≤ a F.horizontalCoord := by omega
    have hq1b : q + 1 ≤ a F.horizontalCoord := by omega
    rw [min_eq_right hqb, min_eq_right hq1b]
    rw [min_eq_right hqb] at h1
    rw [min_eq_right hq1b] at h0
    by_cases hc : a F.remainingCoord ≤ q <;> omega

/-- The singleton lower-row specialization of Lemma 3.1: its neighboring
row has length two, so the boundary word has length three. -/
theorem singleton_first_row_triangle {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1))
    (hsing : (rowVertices a s F t).length = 1) :
    (rowVertices a s F (t + 1)).length = 2 := by
  have hsum := adjacent_rows_total_length F hhor hrem ht ht1
  rw [hsing] at hsum
  rw [rowVertices_length F ht] at hsing
  rw [rowVertices_length F ht1] at hsum ⊢
  rcases rowLower_succ a s F t with hl | hl <;>
    rcases rowUpper_succ a s F t with hu | hu <;> omega

/-- The boundary word of two consecutive rows. -/
def twoRowBoundary (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    List (Fin 3 → ℕ) :=
  rowVertices a s F t ++ (rowVertices a s F (t + 1)).reverse

theorem cyclePairsAux_adj_of_isChain {V : Type*}
    {R : V → V → Prop} (first previous : V) (xs : List V)
    (hchain : (previous :: xs).IsChain R)
    (hclose : R (xs.getLast?.getD previous) first) :
    ∀ p, p ∈ cyclePairsAux first previous xs → R p.1 p.2 := by
  induction xs generalizing previous with
  | nil =>
      intro p hp
      simp only [cyclePairsAux, List.mem_singleton] at hp
      subst p
      exact hclose
  | cons x xs ih =>
      intro p hp
      simp only [cyclePairsAux, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (List.isChain_cons_cons.mp hchain).1
      · have hc : R (xs.getLast?.getD x) first := by
          rw [List.getLast?_cons] at hclose
          simpa using hclose
        apply ih x (List.isChain_cons_cons.mp hchain).2 hc p hp

theorem cyclePairs_adj_of_isChain {V : Type*} {R : V → V → Prop}
    (x : V) (xs : List V) (hchain : (x :: xs).IsChain R)
    (hclose : R (xs.getLast?.getD x) x) :
    ∀ p, p ∈ cyclePairs (x :: xs) → R p.1 p.2 :=
  cyclePairsAux_adj_of_isChain x x xs hchain hclose

theorem isChain_of_cyclePairsAux_adj {V : Type*} {R : V → V → Prop}
    (first previous : V) (xs : List V)
    (h : ∀ p, p ∈ cyclePairsAux first previous xs → R p.1 p.2) :
    (previous :: xs).IsChain R := by
  induction xs generalizing previous with
  | nil => exact List.IsChain.singleton previous
  | cons x xs ih =>
      rw [List.isChain_cons_cons]
      constructor
      · exact h (previous, x) (by simp [cyclePairsAux])
      · apply ih x
        intro p hp
        exact h p (by simp [cyclePairsAux, hp])

theorem isChain_of_cyclePairs_adj {V : Type*} {R : V → V → Prop}
    (x : V) (xs : List V)
    (h : ∀ p, p ∈ cyclePairs (x :: xs) → R p.1 p.2) :
    (x :: xs).IsChain R :=
  isChain_of_cyclePairsAux_adj x x xs h

private theorem closing_mem_cyclePairsAux {V : Type*}
    (first previous : V) (xs : List V) :
    (xs.getLast?.getD previous, first) ∈ cyclePairsAux first previous xs := by
  induction xs generalizing previous with
  | nil => simp [cyclePairsAux]
  | cons x xs ih =>
      rw [List.getLast?_cons]
      simp only [Option.getD_some, cyclePairsAux, List.mem_cons]
      exact Or.inr (ih x)

theorem close_of_cyclePairs_adj {V : Type*} {R : V → V → Prop}
    (x : V) (xs : List V)
    (h : ∀ p, p ∈ cyclePairs (x :: xs) → R p.1 p.2) :
    R (xs.getLast?.getD x) x :=
  h _ (closing_mem_cyclePairsAux x x xs)

theorem pair_mem_cyclePairsAux_append {V : Type*}
    (first previous u v : V) (pre suffix : List V) :
    (u, v) ∈ cyclePairsAux first previous (pre ++ u :: v :: suffix) := by
  induction pre generalizing previous with
  | nil => simp [cyclePairsAux]
  | cons x pre ih =>
      simp only [List.cons_append, cyclePairsAux, List.mem_cons]
      exact Or.inr (ih x)

/-- **Lemma 3.1 (two-row cycle).**  The boundary word is a genuine spanning
cycle of the induced two-row graph.  Its two cross-edges are the right and
left extremes; when one row is a singleton this same word is the boundary
triangle. -/
theorem two_row_cycle {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ}
    (hhor : 0 < a F.horizontalCoord) (hrem : 0 < a F.remainingCoord)
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1)) :
    IsHamiltonCycle
      (inducedListedGraph (Gamma a s)
        ((rowVertices a s F t).toFinset ∪
          (rowVertices a s F (t + 1)).toFinset))
      (twoRowBoundary a s F t) := by
  let A := rowVertices a s F t
  let B := rowVertices a s F (t + 1)
  change IsHamiltonCycle
    (inducedListedGraph (Gamma a s) (A.toFinset ∪ B.toFinset))
    (A ++ B.reverse)
  have hA : A.Nodup := rowVertices_nodup a s F t
  have hB : B.Nodup := rowVertices_nodup a s F (t + 1)
  have hdisj : ∀ x ∈ A, ∀ y ∈ B.reverse, x ≠ y := by
    intro x hx y hy hxy
    have hxrow := (mem_rowVertices_iff F).mp hx |>.2
    have hyrow := (mem_rowVertices_iff F).mp (List.mem_reverse.mp hy) |>.2
    subst y
    omega
  have hnodup : (A ++ B.reverse).Nodup := by
    rw [List.nodup_append]
    exact ⟨hA, List.nodup_reverse.mpr hB, hdisj⟩
  have hlen : 3 ≤ (A ++ B.reverse).length := by
    simpa [A, B] using adjacent_rows_total_length F hhor hrem ht ht1
  have hchainA : A.IsChain DirectedUnitTransfer := rowVertices_isChain F ht
  have hchainB : B.IsChain DirectedUnitTransfer := rowVertices_isChain F ht1
  have hchainBrev : B.reverse.IsChain DirectedUnitTransfer := by
    rw [List.isChain_reverse]
    exact hchainB.imp fun _ _ h => directedUnitTransfer_symm h
  have hright : ∀ x ∈ A.getLast?, ∀ y ∈ B.reverse.head?,
      DirectedUnitTransfer x y := by
    intro x hx y hy
    rw [rowVertices_getLast? F ht] at hx
    have hbrev : B.reverse.head? = B.getLast? := by
      rw [← List.getLast?_reverse]
      simp
    rw [hbrev, rowVertices_getLast? F ht1] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst x
    subst y
    exact rightExtreme_adj F ht ht1
  have hchain : (A ++ B.reverse).IsChain DirectedUnitTransfer :=
    hchainA.append hchainBrev hright
  have hclose : DirectedUnitTransfer
      ((A ++ B.reverse).getLast?.getD
        (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)))
      (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) := by
    rw [List.getLast?_append_of_ne_nil _ (by
      simpa using rowVertices_ne_nil F ht1)]
    have hlastrev : B.reverse.getLast? = B.head? := List.getLast?_reverse
    rw [hlastrev, rowVertices_head? F ht1]
    simp only [Option.getD_some]
    exact directedUnitTransfer_symm (leftExtreme_adj F ht ht1)
  have hAhead : A.head? = some
      (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) :=
    rowVertices_head? F ht
  obtain ⟨x, xs, hAeq⟩ : ∃ x xs, A = x :: xs := by
    exact List.exists_cons_of_ne_nil (rowVertices_ne_nil F ht)
  have hx : x = rowPoint F t (rowLower a s F t)
      (s - t - rowLower a s F t) := by
    rw [hAeq] at hAhead
    simpa using hAhead
  rw [hAeq] at hchain hnodup hlen hclose ⊢
  simp only [List.cons_append] at hchain hnodup hlen hclose ⊢
  subst x
  refine ⟨hnodup, hlen, ?_, ?_⟩
  · intro x
    simp [inducedListedGraph]
  · have hclose' : DirectedUnitTransfer
        ((xs ++ B.reverse).getLast?.getD
          (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)))
        (rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)) := by
      rw [List.getLast?_cons] at hclose
      simpa using hclose
    exact cyclePairs_adj_of_isChain _ _ hchain hclose'

/-! ## Lemma 3.3: marked lozenge splice -/

/-- The explicit word obtained by deleting the first edge of each input
cycle and installing the two cross sides of a lozenge. -/
def lozengeSpliceWord {V : Type*} (a₀ a₁ : V) (as : List V)
    (b₀ b₁ : V) (bs : List V) : List V :=
  a₀ :: b₀ :: (bs.reverse ++ b₁ :: a₁ :: as)

/-- The parallel lozenge: the two consumed horizontal edges have the same
`y`-coordinate, and the added sides are straight cross-edges. -/
theorem parallel_lozenge_geometry {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ}
    (h0 : y ∈ rowValues a s F t)
    (h0in : y + 1 ∈ rowValues a s F t)
    (h1 : y ∈ rowValues a s F (t + 1))
    (h1in : y + 1 ∈ rowValues a s F (t + 1)) :
    DirectedUnitTransfer
        (rowPoint F t y (s - t - y))
        (rowPoint F t (y + 1) (s - t - (y + 1))) ∧
      DirectedUnitTransfer
        (rowPoint F (t + 1) y (s - (t + 1) - y))
        (rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1))) ∧
      DirectedUnitTransfer
        (rowPoint F t y (s - t - y))
        (rowPoint F (t + 1) y (s - (t + 1) - y)) ∧
      DirectedUnitTransfer
        (rowPoint F t (y + 1) (s - t - (y + 1)))
        (rowPoint F (t + 1) (y + 1) (s - (t + 1) - (y + 1))) := by
  exact ⟨(horizontalLayerEdge F h0 h0in).adjacent,
    (horizontalLayerEdge F h1 h1in).adjacent,
    (straightCrossLayerEdge F h0 h1).adjacent,
    (straightCrossLayerEdge F h0in h1in).adjacent⟩

/-- The lead-verified **skew lozenge**.  The consumed horizontal edges start
at `y` and `y-1`; the marked and inward added sides are the two skew
cross-edges `(y,y-1)` and `(y+1,y)`.  This is the orientation forced by the
one-column-overlap geometry. -/
theorem skew_lozenge_geometry {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (hypos : 0 < y)
    (h0 : y ∈ rowValues a s F t)
    (h0in : y + 1 ∈ rowValues a s F t)
    (h1 : y - 1 ∈ rowValues a s F (t + 1))
    (h1in : y ∈ rowValues a s F (t + 1)) :
    DirectedUnitTransfer
        (rowPoint F t y (s - t - y))
        (rowPoint F t (y + 1) (s - t - (y + 1))) ∧
      DirectedUnitTransfer
        (rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1)))
        (rowPoint F (t + 1) y (s - (t + 1) - y)) ∧
      DirectedUnitTransfer
        (rowPoint F t y (s - t - y))
        (rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1))) ∧
      DirectedUnitTransfer
        (rowPoint F t (y + 1) (s - t - (y + 1)))
        (rowPoint F (t + 1) y (s - (t + 1) - y)) := by
  have hsucc : (y - 1) + 1 = y := by omega
  have hsucc' : (y + 1) - 1 = y := by omega
  have h1in' : (y - 1) + 1 ∈ rowValues a s F (t + 1) := by
    simpa [hsucc] using h1in
  have h1inSkew : (y + 1) - 1 ∈ rowValues a s F (t + 1) := by
    simpa [hsucc'] using h1in
  refine ⟨(horizontalLayerEdge F h0 h0in).adjacent, ?_,
    (skewCrossLayerEdge F h0 h1 hypos).adjacent, ?_⟩
  · have e := (horizontalLayerEdge F h1 h1in').adjacent
    change DirectedUnitTransfer _ _ at e
    simpa [horizontalLayerEdge, hsucc] using e
  · have e :=
      (skewCrossLayerEdge F h0in h1inSkew (Nat.zero_lt_succ y)).adjacent
    change DirectedUnitTransfer _ _ at e
    simpa [skewCrossLayerEdge, hsucc'] using e

/-- **Lemma 3.3, combinatorial splice.**  Two disjoint selected cycles whose
displayed first edges are opposite sides of a lozenge merge into one cycle.
Both added cross sides occur in the result, so either may be the prescribed
perimeter edge. -/
theorem marked_lozenge_splice {V : Type*} [DecidableEq V]
    (G : ListedGraph V) (S T : Finset V) (a₀ a₁ b₀ b₁ : V)
    (as bs : List V)
    (hA : IsHamiltonCycle (inducedListedGraph G S) (a₀ :: a₁ :: as))
    (hB : IsHamiltonCycle (inducedListedGraph G T) (b₀ :: b₁ :: bs))
    (hST : Disjoint S T) (hcross₀ : G.Adj a₀ b₀)
    (hcross₁ : G.Adj b₁ a₁) :
    IsHamiltonCycle (inducedListedGraph G (S ∪ T))
        (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) ∧
      (a₀, b₀) ∈ cyclePairs (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) ∧
      (b₁, a₁) ∈ cyclePairs (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) := by
  have hAn := hA.1
  have hBn := hB.1
  have hAcross : ∀ x ∈ (a₀ :: a₁ :: as), x ∉ (b₀ :: b₁ :: bs) := by
    intro x hx hxb
    have hxS := (hA.2.2.1 x).mp hx
    have hxT := (hB.2.2.1 x).mp hxb
    exact Finset.disjoint_left.mp hST hxS hxT
  have hBtrailN : (b₀ :: (bs.reverse ++ [b₁])).Nodup := by
    have hBn0 := List.nodup_cons.mp hBn
    have hBn1 := List.nodup_cons.mp hBn0.2
    apply List.nodup_cons.mpr
    refine ⟨?_, ?_⟩
    · simpa [and_comm] using hBn0.1
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hBn1.2, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact fun h => hBn1.1 (List.mem_reverse.mp (h ▸ hx))
  have hmergedN : (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs).Nodup := by
    have hAn0 := List.nodup_cons.mp hAn
    have hAn1 := List.nodup_cons.mp hAn0.2
    rw [lozengeSpliceWord, List.nodup_cons]
    constructor
    · intro ha
      simp only [List.mem_cons, List.mem_append, List.mem_reverse] at ha
      rcases ha with hab0 | habs | hab1 | haa1 | haas
      · exact hAcross a₀ (by simp) (by simp [hab0])
      · exact hAcross a₀ (by simp) (by simp [habs])
      · exact hAcross a₀ (by simp) (by simp [hab1])
      · exact hAn0.1 (by simp [haa1])
      · exact hAn0.1 (by simp [haas])
    · rw [show bs.reverse ++ b₁ :: a₁ :: as =
          (bs.reverse ++ [b₁]) ++ (a₁ :: as) by simp]
      rw [show b₀ :: ((bs.reverse ++ [b₁]) ++ a₁ :: as) =
          (b₀ :: bs.reverse ++ [b₁]) ++ (a₁ :: as) by simp]
      apply List.Nodup.append hBtrailN hAn0.2
      rw [List.disjoint_left]
      intro x hxB hxA
      apply hAcross x (by simp [hxA])
      simp only [List.mem_cons, List.mem_append, List.mem_singleton,
        List.mem_reverse] at hxB ⊢
      tauto
  have hlen : 3 ≤ (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs).length := by
    simp [lozengeSpliceWord]
    omega
  have hAdjA := hA.2.2.2
  have hAdjB := hB.2.2.2
  change ∀ p, p ∈ cyclePairs (a₀ :: a₁ :: as) → G.Adj p.1 p.2 at hAdjA
  change ∀ p, p ∈ cyclePairs (b₀ :: b₁ :: bs) → G.Adj p.1 p.2 at hAdjB
  have hchainA := isChain_of_cyclePairs_adj a₀ (a₁ :: as) hAdjA
  have hchainB := isChain_of_cyclePairs_adj b₀ (b₁ :: bs) hAdjB
  have hcloseA := close_of_cyclePairs_adj a₀ (a₁ :: as) hAdjA
  have hcloseB := close_of_cyclePairs_adj b₀ (b₁ :: bs) hAdjB
  have hBrot : (b₁ :: bs ++ [b₀]).IsChain G.Adj := by
    apply hchainB.tail.append (List.IsChain.singleton b₀)
    intro x hx y hy
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst y
    have hx' : bs.getLast?.getD b₁ = x := by
      simpa [List.getLast?_cons] using hx
    subst x
    simpa [List.getLast?_cons] using hcloseB
  have hBtrail : (b₀ :: (bs.reverse ++ [b₁])).IsChain G.Adj := by
    rw [← List.isChain_reverse]
    simpa using hBrot.imp (fun _ _ h => G.adj_symm h)
  have hfirst : (a₀ :: (b₀ :: bs.reverse ++ [b₁])).IsChain G.Adj := by
    apply List.IsChain.cons_of_ne_nil (by simp) hBtrail
    simpa using hcross₀
  have hchainMerged :
      (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs).IsChain G.Adj := by
    rw [show lozengeSpliceWord a₀ a₁ as b₀ b₁ bs =
        (a₀ :: (b₀ :: bs.reverse ++ [b₁])) ++ (a₁ :: as) by
      simp [lozengeSpliceWord]]
    apply hfirst.append hchainA.tail
    intro x hx y hy
    have hlast : (a₀ :: (b₀ :: bs.reverse ++ [b₁])).getLast? = some b₁ := by
      rw [show a₀ :: (b₀ :: bs.reverse ++ [b₁]) =
          (a₀ :: b₀ :: bs.reverse) ++ [b₁] by simp,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    rw [hlast] at hx
    have hx' : b₁ = x := by simpa using hx
    have hy' : a₁ = y := by simpa using hy
    subst x
    subst y
    exact hcross₁
  have hcloseMerged : G.Adj
      ((b₀ :: (bs.reverse ++ b₁ :: a₁ :: as)).getLast?.getD a₀) a₀ := by
    have has_ne : a₁ :: as ≠ [] := by simp
    rw [show b₀ :: (bs.reverse ++ b₁ :: a₁ :: as) =
        (b₀ :: bs.reverse ++ [b₁]) ++ (a₁ :: as) by simp,
      List.getLast?_append_of_ne_nil _ has_ne]
    simpa using hcloseA
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hmergedN, hlen, ?_, ?_⟩
    · intro x
      have hpopA : x ∈ (a₀ :: a₁ :: as) ↔ x ∈ S := by
        simpa [inducedListedGraph] using hA.2.2.1 x
      have hpopB : x ∈ (b₀ :: b₁ :: bs) ↔ x ∈ T := by
        simpa [inducedListedGraph] using hB.2.2.1 x
      change x ∈ lozengeSpliceWord a₀ a₁ as b₀ b₁ bs ↔ x ∈ S ∪ T
      rw [Finset.mem_union, ← hpopA, ← hpopB]
      simp only [lozengeSpliceWord, List.mem_cons, List.mem_append,
        List.mem_reverse]
      aesop
    · exact cyclePairs_adj_of_isChain a₀ _ hchainMerged hcloseMerged
  · simp [lozengeSpliceWord, cyclePairs, cyclePairsAux]
  · simp only [lozengeSpliceWord, cyclePairs]
    exact pair_mem_cyclePairsAux_append a₀ a₀ b₁ a₁
      (b₀ :: bs.reverse) as

#print axioms rowVertices_length
#print axioms rowVertices_head?
#print axioms rowVertices_getLast?
#print axioms rowVertices_ne_nil
#print axioms rowVertices_isChain
#print axioms adjacent_rows_total_length
#print axioms singleton_first_row_triangle
#print axioms twoRowBoundary
#print axioms two_row_cycle
#print axioms lozengeSpliceWord
#print axioms parallel_lozenge_geometry
#print axioms skew_lozenge_geometry
#print axioms marked_lozenge_splice

end Brualdi.RealizationGraph.CycleTheorem
