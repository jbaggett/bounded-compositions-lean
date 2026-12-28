/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.NaturalCut.Trav

/-!
# Contingency tables, moves, and three ways to make a class smaller

`Cls R S` is the set of tables of natural numbers with row sums `R` and column sums `S`; sums may be zero.
`Mv` is the move `+1` at `(i, j), (i', j')`, `-1` at `(i, j'), (i', j)`.

* `trav_raise`: a path of a class becomes a path of the tables with `t ≤ T i j` of the class with `t` more
  units in row `i` and column `j`.
* `trav_peel`: a path of a class whose column `j` is empty becomes a path of the tables with column `j`
  equal to `z`.
* `trav_transpose`.
-/

namespace NaturalCut

open Function

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The class of the tables with row sums `R` and column sums `S`. -/
def Cls (R : ι → ℕ) (S : κ → ℕ) : Set (ι → κ → ℕ) :=
  {T | (∀ i, ∑ j, T i j = R i) ∧ ∀ j, ∑ i, T i j = S j}

/-- The unit table: one unit at `(i, j)`. -/
def unit (i : ι) (j : κ) : ι → κ → ℕ := fun x y => if x = i ∧ y = j then 1 else 0

/-- A move. -/
def Mv (T T' : ι → κ → ℕ) : Prop :=
  ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
    ∀ x y, T' x y + unit i j' x y + unit i' j x y = T x y + unit i j x y + unit i' j' x y

omit [Fintype ι] [Fintype κ] in
theorem Mv.symm {T T' : ι → κ → ℕ} (h : Mv T T') : Mv T' T := by
  obtain ⟨i, i', j, j', h1, h2, h3⟩ := h
  exact ⟨i, i', j', j, h1, h2.symm, fun x y => by have := h3 x y; omega⟩

omit [Fintype ι] in
theorem sum_unit_row (i : ι) (j : κ) (x : ι) : ∑ y, unit i j x y = if x = i then 1 else 0 := by
  unfold unit; by_cases h : x = i <;> simp [h]

omit [Fintype κ] in
theorem sum_unit_col (i : ι) (j : κ) (y : κ) : ∑ x, unit i j x y = if y = j then 1 else 0 := by
  unfold unit; by_cases h : y = j <;> simp [h]

theorem Mv.mem {R : ι → ℕ} {S : κ → ℕ} {T T' : ι → κ → ℕ} (h : Mv T T') (hT : T ∈ Cls R S) :
    T' ∈ Cls R S := by
  obtain ⟨i, i', j, j', h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => h3 x y
    simp only [Finset.sum_add_distrib, sum_unit_row, hT.1 x] at this
    omega
  · have := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => h3 x y
    simp only [Finset.sum_add_distrib, sum_unit_col, hT.2 y] at this
    omega

/-- `t` more units at one cell -/
def raise (t : ℕ) (i : ι) (j : κ) (T : ι → κ → ℕ) : ι → κ → ℕ := fun x y =>
  if x = i ∧ y = j then T x y + t else T x y

omit [Fintype ι] [Fintype κ] in
theorem raise_injective (t : ℕ) (i : ι) (j : κ) : Injective (raise (ι := ι) (κ := κ) t i j) := by
  intro T T' h
  funext x y
  have := congrFun (congrFun h x) y
  unfold raise at this; split_ifs at this <;> omega

omit [Fintype ι] [Fintype κ] in
theorem Mv.raise {T T' : ι → κ → ℕ} (h : Mv T T') (t : ℕ) (i : ι) (j : κ) :
    Mv (raise t i j T) (raise t i j T') := by
  obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
  refine ⟨a, a', b, b', h1, h2, fun x y => ?_⟩
  have := h3 x y
  unfold NaturalCut.raise; split_ifs <;> omega

omit [Fintype ι] in
theorem raise_row (t : ℕ) (i : ι) (j : κ) (T : ι → κ → ℕ) (x : ι) :
    ∑ y, raise t i j T x y = ∑ y, T x y + if x = i then t else 0 := by
  have : ∀ y, raise t i j T x y = T x y + if x = i ∧ y = j then t else 0 := fun y => by
    unfold raise; split_ifs <;> rfl
  simp only [this, Finset.sum_add_distrib]
  by_cases h : x = i <;> simp [h]

omit [Fintype κ] in
theorem raise_col (t : ℕ) (i : ι) (j : κ) (T : ι → κ → ℕ) (y : κ) :
    ∑ x, raise t i j T x y = ∑ x, T x y + if y = j then t else 0 := by
  have : ∀ x, raise t i j T x y = T x y + if x = i ∧ y = j then t else 0 := fun x => by
    unfold raise; split_ifs <;> rfl
  simp only [this, Finset.sum_add_distrib]
  by_cases h : y = j <;> simp [h]

/-- `t` more units in one line -/
def bump {γ : Type*} [DecidableEq γ] (R : γ → ℕ) (i : γ) (t : ℕ) : γ → ℕ := fun x =>
  R x + if x = i then t else 0

theorem raise_image (R : ι → ℕ) (S : κ → ℕ) (t : ℕ) (i : ι) (j : κ) :
    raise t i j '' Cls R S = {T | T ∈ Cls (bump R i t) (bump S j t) ∧ t ≤ T i j} := by
  ext T
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨fun x => ?_, fun y => ?_⟩, ?_⟩
    · rw [raise_row, hT.1]; rfl
    · rw [raise_col, hT.2]; rfl
    · simp [raise]
  · rintro ⟨hT, ht⟩
    have e : raise t i j (fun x y => if x = i ∧ y = j then T x y - t else T x y) = T := by
      funext x y; unfold raise
      by_cases h : x = i ∧ y = j
      · obtain ⟨rfl, rfl⟩ := h; simp; omega
      · simp [h]
    refine ⟨_, ⟨fun x => ?_, fun y => ?_⟩, e⟩
    · have h1 := raise_row t i j (fun x y => if x = i ∧ y = j then T x y - t else T x y) x
      rw [e, hT.1] at h1; unfold bump at h1; omega
    · have h1 := raise_col t i j (fun x y => if x = i ∧ y = j then T x y - t else T x y) y
      rw [e, hT.2] at h1; unfold bump at h1; omega

/-- **Raising a cell.** -/
theorem trav_raise {R : ι → ℕ} {S : κ → ℕ} {A B : ι → κ → ℕ} (h : Trav Mv (Cls R S) A B) (t : ℕ) (i : ι)
    (j : κ) : Trav Mv {T | T ∈ Cls (bump R i t) (bump S j t) ∧ t ≤ T i j} (raise t i j A) (raise t i j B) :=
  (h.image (raise t i j) (raise_injective t i j).injOn fun _ _ _ _ hxy => hxy.raise t i j).congr
    (raise_image R S t i j)

/-- column `j` replaced by `z` -/
def putCol (j : κ) (z : ι → ℕ) (T : ι → κ → ℕ) : ι → κ → ℕ := fun x y => if y = j then z x else T x y

omit [Fintype ι] [DecidableEq ι] in
theorem putCol_row (j : κ) (z : ι → ℕ) {T : ι → κ → ℕ} {x : ι} (h : T x j = 0) :
    ∑ y, putCol j z T x y = z x + ∑ y, T x y := by
  have : ∀ y, putCol j z T x y = (if y = j then z x else 0) + T x y := fun y => by
    unfold putCol; split_ifs with e
    · subst e; omega
    · omega
  simp [this, Finset.sum_add_distrib]

theorem putCol_image {R : ι → ℕ} {S : κ → ℕ} {j : κ} {z : ι → ℕ} (hz : ∀ x, z x ≤ R x) (hs : ∑ x, z x = S j) :
    putCol j z '' Cls (fun x => R x - z x) (update S j 0) = {T | T ∈ Cls R S ∧ ∀ x, T x j = z x} := by
  ext T
  constructor
  · rintro ⟨T, hT, rfl⟩
    have h0 : ∀ x, T x j = 0 := fun x => by
      have := hT.2 j
      simp only [update_self, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at this
      exact this x
    refine ⟨⟨fun x => ?_, fun y => ?_⟩, fun x => by simp [putCol]⟩
    · rw [putCol_row j z (h0 x), hT.1]; have := hz x; show z x + (R x - z x) = R x; omega
    · by_cases e : y = j
      · subst e; simp [putCol, hs]
      · have := hT.2 y
        simp only [putCol, e, if_false]; rw [this, update_of_ne e]
  · rintro ⟨hT, hj⟩
    have e : putCol j z (putCol j 0 T) = T := by
      funext x y; unfold putCol; split_ifs with h
      · subst h; exact (hj x).symm
      · rfl
    have h0 : ∀ x, putCol j 0 T x j = 0 := fun x => by simp [putCol]
    refine ⟨putCol j 0 T, ⟨fun x => ?_, fun y => ?_⟩, e⟩
    · have h1 := putCol_row j z (h0 x)
      rw [e, hT.1] at h1; show _ = R x - z x; omega
    · by_cases h : y = j
      · subst h; simp [putCol]
      · simp only [putCol, h, if_false, update_of_ne h]; exact hT.2 y

omit [Fintype ι] [Fintype κ] in
theorem Mv.putCol {T T' : ι → κ → ℕ} (h : Mv T T') {j : κ} (h0 : ∀ x, T x j = 0) (h0' : ∀ x, T' x j = 0)
    (z : ι → ℕ) : Mv (putCol j z T) (putCol j z T') := by
  obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
  have hb : b ≠ j := by
    rintro rfl
    have := h3 a b; have h4 := h0 a; have h5 := h0' a
    unfold unit at this; simp [h1, h2] at this; omega
  have hb' : b' ≠ j := by
    rintro rfl
    have := h3 a b'; have h4 := h0 a; have h5 := h0' a
    unfold unit at this; simp [h1, h2.symm] at this; omega
  refine ⟨a, a', b, b', h1, h2, fun x y => ?_⟩
  have := h3 x y
  unfold NaturalCut.putCol
  by_cases e : y = j
  · subst e; unfold unit; simp [hb.symm, hb'.symm]
  · simp only [e, if_false]; exact this

/-- **Putting back a column.** -/
theorem trav_peel {R : ι → ℕ} {S : κ → ℕ} {j : κ} {z : ι → ℕ} (hz : ∀ x, z x ≤ R x) (hs : ∑ x, z x = S j)
    {A B : ι → κ → ℕ} (h : Trav Mv (Cls (fun x => R x - z x) (update S j 0)) A B) :
    Trav Mv {T | T ∈ Cls R S ∧ ∀ x, T x j = z x} (putCol j z A) (putCol j z B) := by
  have h0 : ∀ T ∈ Cls (fun x => R x - z x) (update S j 0), ∀ x, T x j = 0 := fun T hT x => by
    have := hT.2 j
    simp only [update_self, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at this
    exact this x
  refine (h.image (putCol j z) (fun T hT T' hT' e => ?_) fun T hT T' hT' hm =>
    hm.putCol (h0 T hT) (h0 T' hT') z).congr (putCol_image hz hs)
  funext x y
  by_cases c : y = j
  · subst c; rw [h0 T hT, h0 T' hT']
  · have := congrFun (congrFun e x) y
    simpa [putCol, c] using this

omit [Fintype ι] [Fintype κ] in
theorem Mv.swap {T T' : ι → κ → ℕ} (h : Mv T T') : Mv (fun y x => T x y) (fun y x => T' x y) := by
  obtain ⟨a, a', b, b', h1, h2, h3⟩ := h
  refine ⟨b, b', a, a', h2, h1, fun x y => ?_⟩
  have := h3 y x
  unfold unit at *
  simp only [and_comm (a := x = _)] at *
  omega

/-- **Exchanging rows and columns.** -/
theorem trav_transpose {R : ι → ℕ} {S : κ → ℕ} {A B : ι → κ → ℕ} (h : Trav Mv (Cls R S) A B) :
    Trav Mv (Cls S R) (fun y x => A x y) (fun y x => B x y) := by
  refine (h.image (fun T y x => T x y) (fun T _ T' _ e => ?_) fun _ _ _ _ hm => hm.swap).congr ?_
  · funext x y; exact congrFun (congrFun e y) x
  · ext T; constructor
    · rintro ⟨T, hT, rfl⟩; exact ⟨hT.2, hT.1⟩
    · intro hT; exact ⟨fun x y => T y x, ⟨hT.2, hT.1⟩, rfl⟩

end NaturalCut
