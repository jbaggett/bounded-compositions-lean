/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Transport
import BrualdiLean.Panconnected.UnitBins

/-! # Theorem B: with four or more bins the graph is panconnected

The induction, for capacities given as a function.  The one input is a Hamilton cycle with three
bins, `ThreeBinCycles`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BrualdiInterchange.Panconnected

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- With three bins and a proper sum there is a Hamilton cycle. -/
def ThreeBinCycles (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (a : ι → ℕ) (s : ℕ), bins a = 3 → 0 < s → s < ∑ i, a i → ∀ u, Vert a s u → CycleFrom a s u

/-- A panconnected box has a Hamilton cycle. -/
theorem cycleFrom_of_pan {a : ι → ℕ} {s : ℕ} (h : Pan a s) (h3 : 3 ≤ bins a) (hs : 0 < s)
    (hs' : s < ∑ i, a i) {u : ι → ℕ} (hu : Vert a s u) : CycleFrom a s u := by
  obtain ⟨y, -, -, hy, -, hay, -⟩ := exists_two_neighbors h3 hs hs' hu
  have hord := delta_add_two_le h3 hs hs' hu hy hay.ne
  rw [delta_adj hay] at hord
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h u y hu hy hay.ne (order a s)
    (by rw [delta_adj hay]; omega) le_rfl
  refine ⟨l, by omega, h2, h3, h4, ?_, fun x => ⟨h6 x, fun hx => ?_⟩⟩
  · intro w hw
    rw [h5] at hw
    simp only [Option.some.injEq] at hw
    subst hw; exact adj_symm _ _ hay
  · have hsub : l.toFinset ⊆ verts a s := fun z hz => mem_verts.mpr (h6 z (List.mem_toFinset.mp hz))
    have := eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup h2, h1]; exact le_rfl)
    rw [← List.mem_toFinset, this]
    exact mem_verts.mpr hx

theorem sum_pos_of_mem {a : ι → ℕ} {i : ι} (hi : 0 < a i) : 0 < ∑ l, a l :=
  lt_of_lt_of_le hi (single_le_sum (fun l _ => Nat.zero_le (a l)) (mem_univ i))

/-- **Case 1**, with the cut directly above `u i`. -/
theorem step_cut (three : ThreeBinCycles ι) {a : ι → ℕ} {s : ℕ}
    (ih : ∀ (b : ι → ℕ) (t : ℕ), ∑ i, b i < ∑ i, a i → 4 ≤ bins b → 0 < t → t < ∑ i, b i → Pan b t)
    (h4 : 4 ≤ bins a) (hs' : s < ∑ i, a i) {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) {i : ι} (hi : u i < v i) (hroom : 5 ≤ bins a ∨ u i + 2 ≤ a i) {k : ℕ}
    (hk : delta u v + 1 ≤ k) (hk' : k ≤ order a s) : PathIn (Vert a s) Adj u v k := by
  have hva := hv.1 i
  have hai : 0 < a i := by omega
  have hs : u i + 1 ≤ s := by
    rw [← hv.2]
    exact (Nat.succ_le_of_lt hi).trans (single_le_sum (fun l _ => Nat.zero_le (v l)) (mem_univ i))
  have hulow : Vert (lowCap a i (u i)) s u := (vert_low (by omega)).mpr ⟨hu, le_rfl⟩
  have hlowsum := sum_update a i (u i)
  have hhighsum := sum_update a i (a i - (u i + 1))
  refine cut_step hu hv rfl hi ?_ ?_ ?_ hk hk'
  · have : (univ.filter fun l => l ≠ i ∧ 0 < a l) = (univ.filter fun l => 0 < a l).erase i := by
      ext l; simp
    rw [this, card_erase_of_mem (by simpa using hai)]
    unfold bins at h4
    omega
  · have hle := sum_le_of_vert hulow
    rcases (Nat.eq_or_lt_of_le hle) with h | h
    · exact Or.inl (order_eq_one hulow (Or.inr h))
    · right
      rcases Nat.eq_zero_or_pos (u i) with h0 | h0
      · refine Or.inl ⟨h0, ?_⟩
        have hb : bins (lowCap a i (u i)) + 1 = bins a := by
          rw [h0]; exact bins_update_zero hai
        rcases (by omega : bins (lowCap a i (u i)) = 3 ∨ 4 ≤ bins (lowCap a i (u i))) with h3 | h3
        · exact three _ s h3 (by omega) h u hulow
        · exact cycleFrom_of_pan (ih _ s (by unfold lowCap at *; omega) h3 (by omega) h) (by omega)
            (by omega) h hulow
      · refine Or.inr ⟨h0, ih _ s (by unfold lowCap at *; omega) ?_ (by omega) h⟩
        rw [lowCap, bins_update_pos hai h0]; exact h4
  · intro hs2
    have hb : 4 ≤ bins (highCap a i (u i)) := by
      rcases Nat.eq_zero_or_pos (a i - (u i + 1)) with h0 | h0
      · have := bins_update_zero (a := a) hai
        rw [highCap, h0]
        omega
      · rw [highCap, bins_update_pos hai h0]; exact h4
    have hsum : s - (u i + 1) < ∑ l, highCap a i (u i) l := by unfold highCap; omega
    exact ⟨ih _ _ (by unfold highCap at *; omega) hb (by omega) hsum, by omega, hsum⟩

/-- **Case 1**, for any bin that separates the ends and has room. -/
theorem step_bin (three : ThreeBinCycles ι) {a : ι → ℕ} {s : ℕ}
    (ih : ∀ (b : ι → ℕ) (t : ℕ), ∑ i, b i < ∑ i, a i → 4 ≤ bins b → 0 < t → t < ∑ i, b i → Pan b t)
    (h4 : 4 ≤ bins a) (hs : 0 < s) (hs' : s < ∑ i, a i) {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) {i : ι} (hi : u i ≠ v i) (hroom : 5 ≤ bins a ∨ 2 ≤ a i) {k : ℕ}
    (hk : delta u v + 1 ≤ k) (hk' : k ≤ order a s) : PathIn (Vert a s) Adj u v k := by
  have key : ∀ u v, Vert a s u → Vert a s v → u i < v i → delta u v + 1 ≤ k →
      PathIn (Vert a s) Adj u v k := by
    intro u v hu hv hi hk
    by_cases hr : 5 ≤ bins a ∨ u i + 2 ≤ a i
    · exact step_cut three ih h4 hs' hu hv hi hr hk hk'
    · -- the cut is at the top of the bin: exchange balls and empty places
      have hva := hv.1 i
      have hcu := vert_compl hu
      have hcv := vert_compl hv
      refine PathIn.compl hs'.le hu hv (PathIn.symm adj_symm ?_)
      refine step_cut (i := i) three ih h4 (by omega) hcv hcu (by simp only [compl]; omega)
        (Or.inr (by simp only [compl]; omega)) ?_ (by rw [order_compl hs'.le]; exact hk')
      rw [delta_compl hv hu]; exact hk
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · exact key u v hu hv h hk
  · exact (key v u hv hu h (by rwa [← delta_comm hu hv])).symm adj_symm

/-- **Case 2.** -/
theorem step_unit {a : ι → ℕ} {s : ℕ} (h4 : bins a = 4) {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) (hne : u ≠ v) (hone : ∀ i, u i ≠ v i → a i ≤ 1) {k : ℕ}
    (hk : delta u v + 1 ≤ k) (hk' : k ≤ order a s) : PathIn (Vert a s) Adj u v k := by
  obtain ⟨b1, h1⟩ := exists_lt_of_ne hv hu hne.symm
  obtain ⟨b2, h2⟩ := exists_lt_of_ne hu hv hne
  have hb12 : b1 ≠ b2 := by rintro rfl; omega
  have a1 := hone b1 (by omega); have a2 := hone b2 (by omega)
  have u1 := hu.1 b1; have u2 := hu.1 b2; have v1 := hv.1 b1; have v2 := hv.1 b2
  -- the other two bins
  obtain ⟨b3, b4, hb34, hset⟩ := card_eq_two.mp (show
      (((univ.filter fun i => 0 < a i).erase b1).erase b2).card = 2 by
    rw [card_erase_of_mem (by simp [hb12.symm]; omega), card_erase_of_mem (by simp; omega)]
    unfold bins at h4; omega)
  have hmem : ∀ i, (i ≠ b2 ∧ i ≠ b1 ∧ 0 < a i) ↔ (i = b3 ∨ i = b4) := by
    intro i
    have := Finset.ext_iff.mp hset i
    simpa using this
  obtain ⟨h32, h31, a3⟩ := (hmem b3).mpr (Or.inl rfl)
  obtain ⟨h42, h41, a4⟩ := (hmem b4).mpr (Or.inr rfl)
  -- the main computation, for the last two bins in either order
  have main : ∀ b3 b4, b3 ≠ b4 → b3 ≠ b1 → b3 ≠ b2 → b4 ≠ b1 → b4 ≠ b2 → 0 < a b3 → 0 < a b4 →
      (∀ i, i ≠ b1 → i ≠ b2 → i ≠ b3 → i ≠ b4 → a i = 0) → v b3 ≤ u b3 →
      PathIn (Vert a s) Adj u v k := by
    intro b3 b4 hb34 h31 h32 h41 h42 a3 a4 hoff hle
    let b : Fin 4 → ι := ![b1, b2, b3, b4]
    have hb : Function.Injective b := by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp [b] at h ⊢ <;> first | exact absurd h (by assumption) |
        exact absurd h.symm (by assumption)
    have ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0 := by
      intro i hi
      push Not at hi
      exact hoff i (hi 0).symm (hi 1).symm (hi 2).symm (hi 3).symm
    have hu' : Vert (a ∘ b) s (u ∘ b) := (vert_ext hb).mpr (by rw [ext_comp hb ha hu]; exact hu)
    have hv' : Vert (a ∘ b) s (v ∘ b) := (vert_ext hb).mpr (by rw [ext_comp hb ha hv]; exact hv)
    have su : u b1 + u b2 + u b3 + u b4 = s := by
      have := hu'.2; simpa [Fin.sum_univ_succ, b, add_assoc] using this
    have sv : v b1 + v b2 + v b3 + v b4 = s := by
      have := hv'.2; simpa [Fin.sum_univ_succ, b, add_assoc] using this
    refine PathIn.ext hb ha hu hv ?_
    rw [← order_ext hb ha s] at hk'
    have ea : a ∘ b = ![1, 1, a b3, a b4] := by
      funext i; fin_cases i <;> simp [b] <;> omega
    have u3 := hu.1 b3; have u4 := hu.1 b4
    rcases Nat.eq_or_lt_of_le hle with h3 | h3
    · have eu : u ∘ b = ![1, 0, u b3, u b4] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have ev : v ∘ b = ![0, 1, u b3, u b4] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have es : s = 1 + u b3 + u b4 := by omega
      rw [ea, es] at hk' ⊢
      rw [eu, ev]
      exact path_unit_two a3 a4 u3 u4 (by have := delta_pos hu hv hne; omega) hk'
    · have o3 := hone b3 (by omega)
      have o4 := hone b4 (by omega)
      have v4 := hv.1 b4
      have ea' : a ∘ b = ![1, 1, 1, 1] := by
        rw [ea, show a b3 = 1 by omega, show a b4 = 1 by omega]
      have eu : u ∘ b = ![1, 0, 1, 0] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have ev : v ∘ b = ![0, 1, 0, 1] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have es : s = 2 := by omega
      rw [ea', es] at hk' ⊢
      rw [eu, ev]
      refine path_unit_four ?_ hk'
      have hd : 2 ≤ delta u v := by
        have h : (u b1 - v b1) + (u b3 - v b3) ≤ delta u v := by
          unfold delta
          rw [← sum_pair (f := fun i => u i - v i) h31.symm]
          exact sum_le_sum_of_subset (subset_univ _)
        omega
      omega
  have hoff : ∀ i, i ≠ b1 → i ≠ b2 → i ≠ b3 → i ≠ b4 → a i = 0 := by
    intro i h1 h2 h3 h4
    by_contra h0
    rcases (hmem i).mp ⟨h2, h1, Nat.pos_of_ne_zero h0⟩ with h | h
    · exact h3 h
    · exact h4 h
  by_cases h : v b3 ≤ u b3
  · exact main b3 b4 hb34 h31 h32 h41 h42 a3 a4 hoff h
  · refine main b4 b3 hb34.symm h41 h42 h31 h32 a4 a3
      (fun i h1 h2 h3 h4 => hoff i h1 h2 h4 h3) ?_
    -- the sums agree, so the other bin has no more balls in `v`
    by_contra h'
    have hlt : ∑ i, u i < ∑ i, v i := by
      have split : ∀ x : ι → ℕ, Vert a s x → x b1 + x b2 + x b3 + x b4 = ∑ i, x i := by
        intro x hx
        have hz : ∀ i ∈ (univ : Finset ι), i ∉ ({b1, b2, b3, b4} : Finset ι) → x i = 0 := by
          intro i _ hi
          simp only [mem_insert, mem_singleton, not_or] at hi
          have := hx.1 i
          rw [hoff i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2] at this
          omega
        rw [← sum_subset (subset_univ _) hz,
          sum_insert (by simp [hb12, h31.symm, h41.symm]),
          sum_insert (by simp [h32.symm, h42.symm]), sum_pair hb34]
        omega
      rw [← split u hu, ← split v hv]
      omega
    rw [hu.2, hv.2] at hlt
    omega

/-- **Theorem B**, for capacities given as a function. -/
theorem pan_of_three (three : ThreeBinCycles ι) : ∀ (N : ℕ) (a : ι → ℕ) (s : ℕ), ∑ i, a i = N →
    4 ≤ bins a → 0 < s → s < ∑ i, a i → Pan a s := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a s hN h4 hs hs' u v hu hv hne k hk hk'
    have ih : ∀ (b : ι → ℕ) (t : ℕ), ∑ i, b i < ∑ i, a i → 4 ≤ bins b → 0 < t → t < ∑ i, b i →
        Pan b t := fun b t hb => IH _ (hN ▸ hb) b t rfl
    by_cases h5 : 5 ≤ bins a
    · obtain ⟨i, hi⟩ := exists_lt_of_ne hu hv hne
      exact step_bin three ih h4 hs hs' hu hv (Nat.ne_of_lt hi) (Or.inl h5) hk hk'
    · by_cases hbig : ∃ i, u i ≠ v i ∧ 2 ≤ a i
      · obtain ⟨i, hi, h2⟩ := hbig
        exact step_bin three ih h4 hs hs' hu hv hi (Or.inr h2) hk hk'
      · push Not at hbig
        exact step_unit (by omega) hu hv hne (fun i hi => by have := hbig i hi; omega) hk hk'

end BrualdiInterchange.Panconnected
