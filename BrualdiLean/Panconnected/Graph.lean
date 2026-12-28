/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Paths

/-! # Bounded compositions as functions, and the cut along one bin

Bins of capacity zero are allowed, so a cut never deletes a bin; the number of bins of the printed
statement is the number `bins a` of bins of positive capacity. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BrualdiInterchange.Panconnected

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One ball moves from bin `i` to bin `j`. -/
def Adj (x y : ι → ℕ) : Prop := ∃ i j, i ≠ j ∧ x + Pi.single j 1 = y + Pi.single i 1

/-- The placements of `s` balls within the capacities `a`. -/
def Vert (a : ι → ℕ) (s : ℕ) (x : ι → ℕ) : Prop := (∀ i, x i ≤ a i) ∧ ∑ i, x i = s

/-- Half of the total difference of two placements with the same sum. -/
def delta (x y : ι → ℕ) : ℕ := ∑ i, (x i - y i)

/-- The finite set of placements. -/
def verts (a : ι → ℕ) (s : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i => range (a i + 1)).filter fun x => ∑ i, x i = s

@[simp] theorem mem_verts {a : ι → ℕ} {s : ℕ} {x : ι → ℕ} : x ∈ verts a s ↔ Vert a s x := by
  simp [verts, Vert, Fintype.mem_piFinset]

/-- The number of placements. -/
def order (a : ι → ℕ) (s : ℕ) : ℕ := (verts a s).card

/-- The number of bins of positive capacity. -/
def bins (a : ι → ℕ) : ℕ := (univ.filter fun i => 0 < a i).card

/-- Every two placements are joined by a path with any number of vertices from the least possible
number to all of them. -/
def Pan (a : ι → ℕ) (s : ℕ) : Prop :=
  ∀ u v, Vert a s u → Vert a s v → u ≠ v → ∀ k, delta u v + 1 ≤ k → k ≤ order a s →
    PathIn (Vert a s) Adj u v k

/-! ## Moves -/

theorem adj_symm (x y : ι → ℕ) (h : Adj x y) : Adj y x := by
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨j, i, hij.symm, h.symm⟩

theorem Adj.apply {x y : ι → ℕ} {i j : ι} (h : x + Pi.single j 1 = y + Pi.single i 1) (l : ι) :
    x l + (if l = j then 1 else 0) = y l + (if l = i then 1 else 0) := by
  have := congrFun h l
  simpa [Pi.single_apply] using this

theorem Adj.ne {x y : ι → ℕ} (h : Adj x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, j, hij, h⟩ := h
  have := Adj.apply h i
  simp [hij] at this

/-- Move one ball from bin `i` to bin `j`. -/
def mv (x : ι → ℕ) (i j : ι) : ι → ℕ :=
  fun l => if l = i then x i - 1 else if l = j then x j + 1 else x l

theorem mv_eq {x : ι → ℕ} {i j : ι} (hij : i ≠ j) (hi : 0 < x i) :
    x + Pi.single j 1 = mv x i j + Pi.single i 1 := by
  funext l
  simp only [Pi.add_apply, Pi.single_apply, mv]
  split_ifs <;> simp_all <;> omega

theorem adj_mv {x : ι → ℕ} {i j : ι} (hij : i ≠ j) (hi : 0 < x i) : Adj x (mv x i j) :=
  ⟨i, j, hij, mv_eq hij hi⟩

theorem sum_eq_of_adj {x y : ι → ℕ} (h : Adj x y) : ∑ i, x i = ∑ i, y i := by
  obtain ⟨i, j, hij, h⟩ := h
  have := congrArg (fun f => ∑ l, f l) h
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true] at this
  simpa using this

theorem vert_mv {a : ι → ℕ} {s : ℕ} {x : ι → ℕ} (hx : Vert a s x) {i j : ι} (hij : i ≠ j)
    (hi : 0 < x i) (hj : x j < a j) : Vert a s (mv x i j) := by
  refine ⟨fun l => ?_, ?_⟩
  · have := hx.1 l
    simp only [mv]
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact this
  · rw [← sum_eq_of_adj (adj_mv hij hi)]; exact hx.2

/-- Every neighbor is reached by a move. -/
theorem Adj.eq_mv {x y : ι → ℕ} {i j : ι} (hij : i ≠ j)
    (h : x + Pi.single j 1 = y + Pi.single i 1) : 0 < x i ∧ y = mv x i j := by
  have hi : 0 < x i := by
    have := Adj.apply h i
    simp [hij] at this; omega
  refine ⟨hi, ?_⟩
  have h2 := (mv_eq hij hi).symm.trans h
  funext l
  have := congrFun h2 l
  simp only [Pi.add_apply] at this
  omega

/-- Two moves into the same bin give neighbors. -/
theorem adj_mv_mv {x : ι → ℕ} {i l l' : ι} (hl : l ≠ i) (hl' : l' ≠ i) (hll : l ≠ l')
    (h : 0 < x l) (h' : 0 < x l') : Adj (mv x l i) (mv x l' i) := by
  refine ⟨l', l, hll.symm, ?_⟩
  rw [← mv_eq hl h, ← mv_eq hl' h']

theorem delta_triangle (x y z : ι → ℕ) : delta x z ≤ delta x y + delta y z := by
  unfold delta
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by omega

theorem delta_adj {x y : ι → ℕ} (h : Adj x y) : delta x y = 1 := by
  obtain ⟨i, j, hij, h⟩ := h
  obtain ⟨hi, rfl⟩ := Adj.eq_mv hij h
  unfold delta
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [mv]; omega
  · intro l _ hl
    simp only [mv, if_neg hl]
    split_ifs with h2
    · subst h2; omega
    · omega

theorem delta_self (x : ι → ℕ) : delta x x = 0 := by simp [delta]

theorem delta_pos {a : ι → ℕ} {s : ℕ} {x y : ι → ℕ} (hx : Vert a s x) (hy : Vert a s y)
    (h : x ≠ y) : 0 < delta x y := by
  by_contra h0
  have h1 : ∀ i, x i ≤ y i := by
    intro i
    have h2 : ∑ i, (x i - y i) = 0 := by unfold delta at h0; omega
    have := (sum_eq_zero_iff.mp h2) i (mem_univ i)
    omega
  apply h
  funext i
  have h3 : ∑ i, x i = ∑ i, y i := hx.2.trans hy.2.symm
  exact ((sum_eq_sum_iff_of_le fun i _ => h1 i).mp h3) i (mem_univ i)

theorem delta_comm {a : ι → ℕ} {s : ℕ} {x y : ι → ℕ} (hx : Vert a s x) (hy : Vert a s y) :
    delta x y = delta y x := by
  have h : delta x y + ∑ i, y i = delta y x + ∑ i, x i := by
    unfold delta
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by omega
  rw [hx.2, hy.2] at h
  omega

private theorem eq_one_of_sum {f : ι → ℕ} (h : ∑ i, f i = 1) :
    ∃ i, f i = 1 ∧ ∀ l, l ≠ i → f l = 0 := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset ι), f i ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [sum_eq_zero hno] at h
    omega
  rw [← add_sum_erase univ f (mem_univ i)] at h
  refine ⟨i, by omega, fun l hl => ?_⟩
  exact (sum_eq_zero_iff.mp (by omega : ∑ x ∈ univ.erase i, f x = 0)) l
    (mem_erase.mpr ⟨hl, mem_univ l⟩)

/-- Two placements at distance one are neighbors. -/
theorem adj_of_delta_one {a : ι → ℕ} {s : ℕ} {x y : ι → ℕ} (hx : Vert a s x) (hy : Vert a s y)
    (h : delta x y = 1) : Adj x y := by
  have h' : delta y x = 1 := by rw [← delta_comm hx hy]; exact h
  obtain ⟨i, hi, hi'⟩ := eq_one_of_sum h
  obtain ⟨j, hj, hj'⟩ := eq_one_of_sum h'
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨i, j, hij, ?_⟩
  funext l
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases h1 : l = i
  · subst h1; simp [hij]; omega
  · by_cases h2 : l = j
    · subst h2; simp [h1]; omega
    · have h3 := hi' l h1
      have h4 := hj' l h2
      simp [h1, h2]; omega

/-- On three or more bins that are neither all empty nor all full there are two moves. -/
theorem exists_two_moves {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (hu : Vert a s u) {S : Finset ι}
    (hS : 3 ≤ S.card) (ha : ∀ i ∈ S, 0 < a i) (hj : ∃ j ∈ S, 0 < u j) (hl : ∃ l ∈ S, u l < a l) :
    ∃ y y', y ≠ y' ∧ Vert a s y ∧ Vert a s y' ∧ Adj u y ∧ Adj u y' ∧
      (∀ i, i ∉ S → y i = u i) ∧ ∀ i, i ∉ S → y' i = u i := by
  -- two sources and one target, or one source and two targets
  have key1 : ∀ j j' l, j ∈ S → j' ∈ S → l ∈ S → j ≠ j' → j ≠ l → j' ≠ l → 0 < u j → 0 < u j' →
      u l < a l → ∃ y y', y ≠ y' ∧ Vert a s y ∧ Vert a s y' ∧ Adj u y ∧ Adj u y' ∧
      (∀ i, i ∉ S → y i = u i) ∧ ∀ i, i ∉ S → y' i = u i := by
    intro j j' l hjS hj'S hlS h1 h2 h3 h4 h5 h6
    refine ⟨mv u j l, mv u j' l, ?_, vert_mv hu h2 h4 h6, vert_mv hu h3 h5 h6, adj_mv h2 h4,
      adj_mv h3 h5, ?_, ?_⟩
    · intro h
      have := congrFun h j
      simp only [mv, if_true, if_neg h1, if_neg h2] at this
      omega
    · intro i hi
      simp only [mv]
      rw [if_neg (by rintro rfl; exact hi hjS), if_neg (by rintro rfl; exact hi hlS)]
    · intro i hi
      simp only [mv]
      rw [if_neg (by rintro rfl; exact hi hj'S), if_neg (by rintro rfl; exact hi hlS)]
  have key2 : ∀ j l l', j ∈ S → l ∈ S → l' ∈ S → l ≠ l' → j ≠ l → j ≠ l' → 0 < u j →
      u l < a l → u l' < a l' → ∃ y y', y ≠ y' ∧ Vert a s y ∧ Vert a s y' ∧ Adj u y ∧ Adj u y' ∧
      (∀ i, i ∉ S → y i = u i) ∧ ∀ i, i ∉ S → y' i = u i := by
    intro j l l' hjS hlS hl'S h1 h2 h3 h4 h5 h6
    refine ⟨mv u j l, mv u j l', ?_, vert_mv hu h2 h4 h5, vert_mv hu h3 h4 h6, adj_mv h2 h4,
      adj_mv h3 h4, ?_, ?_⟩
    · intro h
      have := congrFun h l
      simp only [mv, if_true, if_neg h1, if_neg h2.symm] at this
      omega
    · intro i hi
      simp only [mv]
      rw [if_neg (by rintro rfl; exact hi hjS), if_neg (by rintro rfl; exact hi hlS)]
    · intro i hi
      simp only [mv]
      rw [if_neg (by rintro rfl; exact hi hjS), if_neg (by rintro rfl; exact hi hl'S)]
  obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := two_lt_card.mp hS
  obtain ⟨j, hjS, hj⟩ := hj
  obtain ⟨l, hlS, hl⟩ := hl
  have pb := ha b hb; have pc := ha c hc; have pd := ha d hd
  by_cases ub : 0 < u b <;> by_cases uc : 0 < u c <;> by_cases ud : 0 < u d
  · -- all three nonempty
    by_cases fb : u b < a b
    · exact key1 c d b hc hd hb hcd hbc.symm hbd.symm uc ud fb
    by_cases fc : u c < a c
    · exact key1 b d c hb hd hc hbd hbc hcd.symm ub ud fc
    by_cases fd : u d < a d
    · exact key1 b c d hb hc hd hbc hbd hcd ub uc fd
    exact key1 b c l hb hc hlS hbc (by rintro rfl; exact fb hl) (by rintro rfl; exact fc hl) ub uc hl
  · exact key1 b c d hb hc hd hbc hbd hcd ub uc (by omega)
  · exact key1 b d c hb hd hc hbd hbc hcd.symm ub ud (by omega)
  · exact key2 b c d hb hc hd hcd hbc hbd ub (by omega) (by omega)
  · exact key1 c d b hc hd hb hcd hbc.symm hbd.symm uc ud (by omega)
  · exact key2 c b d hc hb hd hbd hbc.symm hcd uc (by omega) (by omega)
  · exact key2 d b c hd hb hc hbc hbd.symm hcd.symm ud (by omega) (by omega)
  · exact key2 j b c hjS hb hc hbc (by rintro rfl; exact ub hj) (by rintro rfl; exact uc hj) hj
      (by omega) (by omega)

/-! ## The two halves of a cut -/

/-- The lower half `x i ≤ p`. -/
def lowCap (a : ι → ℕ) (i : ι) (p : ℕ) : ι → ℕ := Function.update a i p

/-- The upper half `p + 1 ≤ x i`, after subtracting `p + 1` in bin `i`. -/
def highCap (a : ι → ℕ) (i : ι) (p : ℕ) : ι → ℕ := Function.update a i (a i - (p + 1))

/-- Put `p + 1` balls back into bin `i`. -/
def lift (i : ι) (p : ℕ) (x : ι → ℕ) : ι → ℕ := x + Pi.single i (p + 1)

theorem vert_low {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p ≤ a i) {x : ι → ℕ} :
    Vert (lowCap a i p) s x ↔ Vert a s x ∧ x i ≤ p := by
  constructor
  · rintro ⟨h1, h2⟩
    have hi := h1 i
    simp only [lowCap, Function.update_self] at hi
    refine ⟨⟨fun l => ?_, h2⟩, hi⟩
    by_cases h : l = i
    · subst h; omega
    · have := h1 l; rwa [lowCap, Function.update_of_ne h] at this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l => ?_, h2⟩
    by_cases h : l = i
    · subst h; simpa [lowCap] using h3
    · rw [lowCap, Function.update_of_ne h]; exact h1 l

theorem lift_apply_self (i : ι) (p : ℕ) (x : ι → ℕ) : lift i p x i = x i + (p + 1) := by
  simp [lift]

theorem lift_apply_ne {i l : ι} (h : l ≠ i) (p : ℕ) (x : ι → ℕ) : lift i p x l = x l := by
  simp [lift, h]

theorem vert_lift {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p + 1 ≤ a i) (hs : p + 1 ≤ s)
    {x : ι → ℕ} : Vert (highCap a i p) (s - (p + 1)) x ↔ Vert a s (lift i p x) := by
  have hsum : ∑ l, lift i p x l = ∑ l, x l + (p + 1) := by
    simp [lift, sum_add_distrib]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, by omega⟩
    by_cases h : l = i
    · subst h; have := h1 l; simp only [highCap, Function.update_self] at this
      rw [lift_apply_self]; omega
    · have := h1 l; rw [highCap, Function.update_of_ne h] at this
      rwa [lift_apply_ne h]
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, by omega⟩
    by_cases h : l = i
    · subst h; have := h1 l; rw [lift_apply_self] at this
      simp only [highCap, Function.update_self]; omega
    · have := h1 l; rw [lift_apply_ne h] at this
      rwa [highCap, Function.update_of_ne h]

theorem exists_lift {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p + 1 ≤ a i) (hs : p + 1 ≤ s)
    {x : ι → ℕ} (hx : Vert a s x) (hxi : p + 1 ≤ x i) :
    ∃ z, Vert (highCap a i p) (s - (p + 1)) z ∧ lift i p z = x := by
  have h : lift i p (Function.update x i (x i - (p + 1))) = x := by
    funext l
    by_cases h : l = i
    · subst h; rw [lift_apply_self]; simp; omega
    · rw [lift_apply_ne h, Function.update_of_ne h]
  exact ⟨_, (vert_lift hp hs).mpr (by rw [h]; exact hx), h⟩

theorem lift_injective (i : ι) (p : ℕ) : Function.Injective (lift i p) := by
  intro x y h
  exact add_right_cancel h

theorem adj_lift {i : ι} {p : ℕ} {x y : ι → ℕ} : Adj (lift i p x) (lift i p y) ↔ Adj x y := by
  unfold Adj lift
  constructor
  · rintro ⟨j, l, h, h'⟩
    refine ⟨j, l, h, ?_⟩
    funext t
    have := congrFun h' t
    simp only [Pi.add_apply] at this ⊢
    omega
  · rintro ⟨j, l, h, h'⟩
    refine ⟨j, l, h, ?_⟩
    funext t
    have := congrFun h' t
    simp only [Pi.add_apply] at this ⊢
    omega

theorem delta_lift (i : ι) (p : ℕ) (x y : ι → ℕ) : delta (lift i p x) (lift i p y) = delta x y := by
  unfold delta lift
  exact sum_congr rfl fun l _ => by simp only [Pi.add_apply]; omega

/-- The two halves partition the placements. -/
theorem order_eq {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p + 1 ≤ a i) (hs : p + 1 ≤ s) :
    order a s = order (lowCap a i p) s + order (highCap a i p) (s - (p + 1)) := by
  unfold order
  rw [← card_image_of_injective (verts (highCap a i p) (s - (p + 1))) (lift_injective i p),
    ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_image, mem_verts]
    constructor
    · intro hx
      rcases Nat.lt_or_ge (x i) (p + 1) with h | h
      · exact Or.inl ((vert_low (by omega)).mpr ⟨hx, by omega⟩)
      · obtain ⟨z, hz, rfl⟩ := exists_lift hp hs hx h
        exact Or.inr ⟨z, hz, rfl⟩
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact ((vert_low (by omega)).mp hx).1
      · exact (vert_lift hp hs).mp hz
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
    have := ((vert_low (by omega)).mp (mem_verts.mp hx)).2
    rw [lift_apply_self] at this
    omega

theorem order_pos {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (hu : Vert a s u) : 0 < order a s :=
  card_pos.mpr ⟨u, mem_verts.mpr hu⟩

/-- A full or an empty box has one placement. -/
theorem order_eq_one {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (hu : Vert a s u)
    (h : s = 0 ∨ s = ∑ i, a i) : order a s = 1 := by
  refine card_eq_one.mpr ⟨u, ?_⟩
  ext x
  simp only [mem_verts, mem_singleton]
  constructor
  · intro hx
    funext l
    rcases h with rfl | h
    · have h1 := (sum_eq_zero_iff.mp hx.2) l (mem_univ l)
      have h2 := (sum_eq_zero_iff.mp hu.2) l (mem_univ l)
      omega
    · have h1 := (sum_eq_sum_iff_of_le fun i _ => hx.1 i).mp (hx.2.trans h) l (mem_univ l)
      have h2 := (sum_eq_sum_iff_of_le fun i _ => hu.1 i).mp (hu.2.trans h) l (mem_univ l)
      omega
  · rintro rfl; exact hu

theorem sum_le_of_vert {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (hu : Vert a s u) : s ≤ ∑ i, a i := by
  rw [← hu.2]; exact sum_le_sum fun i _ => hu.1 i

theorem sum_update (a : ι → ℕ) (i : ι) (b : ℕ) :
    ∑ l, Function.update a i b l + a i = ∑ l, a l + b := by
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ a (mem_univ i),
    Function.update_self, sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) b a]
  change b + ∑ x ∈ univ.erase i, a x + a i = a i + ∑ x ∈ univ.erase i, a x + b
  omega

theorem bins_update_pos {a : ι → ℕ} {i : ι} {b : ℕ} (hi : 0 < a i) (hb : 0 < b) :
    bins (Function.update a i b) = bins a := by
  unfold bins
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and]
  by_cases h : l = i
  · subst h; simp [hi, hb]
  · rw [Function.update_of_ne h]

theorem bins_update_zero {a : ι → ℕ} {i : ι} (hi : 0 < a i) :
    bins (Function.update a i 0) + 1 = bins a := by
  unfold bins
  rw [← card_erase_add_one (s := univ.filter fun l => 0 < a l) (a := i) (by simpa using hi)]
  congr 2
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  by_cases h : l = i
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [h]

end BrualdiInterchange.Panconnected
