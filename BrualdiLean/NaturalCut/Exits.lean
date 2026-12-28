/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.NaturalCut.Fiber

/-!
# Three rows: edges, paths and strips

Boxes of vectors with three coordinates `a, b, e`.
-/

namespace NaturalCut

open Finset

/-! ### The square of a path -/

section square
variable {α : Type*} {r : α → α → Prop} {f : ℕ → α}

theorem Trav.congr_set {P Q : Set α} {a b : α} (h : Trav r P a b) (e : ∀ x, x ∈ P ↔ x ∈ Q) : Trav r Q a b :=
  h.congr (Set.ext e)

/-- from `f (i + 1)` down and back to `f i` -/
theorem sq_back (hr : ∀ x y, r x y → r y x) {L : ℕ} (hinj : ∀ i j, i < L → j < L → f i = f j → i = j)
    (h1 : ∀ i, i + 1 < L → r (f i) (f (i + 1))) (h2 : ∀ i, i + 2 < L → r (f i) (f (i + 2))) :
    ∀ i, i + 1 < L → Trav r {x | ∃ n, n ≤ i + 1 ∧ x = f n} (f (i + 1)) (f i) := by
  intro i
  induction i with
  | zero =>
    intro h
    refine ((Trav.single r (f 1)).append (hr _ _ (h1 0 h)) (Trav.single r (f 0)) ?_).congr_set fun x => ?_
    · simp only [Set.disjoint_singleton]; exact fun e => by have := hinj 1 0 h (by omega) e; omega
    · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩]
      · rintro ⟨n, hn, rfl⟩
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
  | succ i ih =>
    intro h
    refine ((Trav.single r (f (i + 2))).append (hr _ _ (h2 i h)) ((ih (by omega)).symm hr) ?_).congr_set
      fun x => ?_
    · rw [Set.disjoint_singleton_left]; rintro ⟨n, hn, e⟩
      have := hinj _ _ h (by omega) e; omega
    · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro (rfl | ⟨n, hn, rfl⟩)
        exacts [⟨i + 2, by omega, rfl⟩, ⟨n, by omega, rfl⟩]
      · rintro ⟨n, hn, rfl⟩
        by_cases c : n = i + 2
        · left; rw [c]
        · right; exact ⟨n, by omega, rfl⟩

/-- the first `n + 1` elements in order -/
theorem sq_up {L : ℕ} (hinj : ∀ i j, i < L → j < L → f i = f j → i = j)
    (h1 : ∀ i, i + 1 < L → r (f i) (f (i + 1))) (i : ℕ) :
    ∀ n, i + n < L → Trav r {x | ∃ k, i ≤ k ∧ k ≤ i + n ∧ x = f k} (f i) (f (i + n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine (Trav.single r (f i)).congr_set fun x => ?_
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨i, le_rfl, le_rfl, h⟩, fun ⟨k, a1, a2, a3⟩ => by rw [a3, show k = i by omega]⟩
  | succ n ih =>
    intro h
    refine ((ih (by omega)).append (h1 (i + n) h) (Trav.single r (f (i + n + 1))) ?_).congr_set fun x => ?_
    · rw [Set.disjoint_singleton_right]; rintro ⟨k, a1, a2, e⟩
      have := hinj _ _ h (by omega) e; omega
    · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro (⟨k, a1, a2, rfl⟩ | rfl)
        exacts [⟨k, a1, by omega, rfl⟩, ⟨i + n + 1, by omega, by omega, rfl⟩]
      · rintro ⟨k, a1, a2, rfl⟩
        by_cases c : k = i + n + 1
        · right; rw [c]
        · left; exact ⟨k, a1, by omega, rfl⟩

/-- **From any element to the last one.** -/
theorem sq_last (hr : ∀ x y, r x y → r y x) {L : ℕ} (hinj : ∀ i j, i < L → j < L → f i = f j → i = j)
    (h1 : ∀ i, i + 1 < L → r (f i) (f (i + 1))) (h2 : ∀ i, i + 2 < L → r (f i) (f (i + 2))) {i : ℕ}
    (hi : i + 1 < L) : Trav r {x | ∃ n, n < L ∧ x = f n} (f i) (f (L - 1)) := by
  have up := fun j (hj : j < L) => sq_up hinj h1 j (L - 1 - j) (by omega)
  cases i with
  | zero =>
    have := up 0 (by omega)
    simp only [Nat.zero_add, Nat.sub_zero] at this
    exact this.congr_set fun x => ⟨fun ⟨k, _, a2, a3⟩ => ⟨k, by omega, a3⟩, fun ⟨k, a1, a2⟩ => ⟨k, by omega, by omega, a2⟩⟩
  | succ i =>
    have t1 := sq_back hr hinj h1 h2 i (by omega)
    have t2 := up (i + 2) (by omega)
    rw [show i + 2 + (L - 1 - (i + 2)) = L - 1 by omega] at t2
    refine (t1.append (h2 i (by omega)) t2 ?_).congr_set fun x => ?_
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨n, a1, rfl⟩ ⟨k, b1, b2, e⟩
      have := hinj _ _ (by omega) (by omega) e; omega
    · simp only [Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨n, a1, rfl⟩ | ⟨n, a1, a2, rfl⟩) <;> exact ⟨n, by omega, rfl⟩
      · rintro ⟨n, a1, rfl⟩
        by_cases c : n ≤ i + 1
        · left; exact ⟨n, c, rfl⟩
        · right; exact ⟨n, by omega, by omega, rfl⟩

/-- **From any element to the first one.** -/
theorem sq_first (hr : ∀ x y, r x y → r y x) {L : ℕ} (hinj : ∀ i j, i < L → j < L → f i = f j → i = j)
    (h1 : ∀ i, i + 1 < L → r (f i) (f (i + 1))) (h2 : ∀ i, i + 2 < L → r (f i) (f (i + 2))) {i : ℕ}
    (hi : 0 < i) (hL : i < L) : Trav r {x | ∃ n, n < L ∧ x = f n} (f i) (f 0) := by
  have := sq_last (f := fun n => f (L - 1 - n)) (r := r) (L := L) hr
    (fun a b ha hb e => by have := hinj _ _ (by omega) (by omega) e; omega)
    (fun a ha => by
      have := h1 (L - 1 - (a + 1)) (by omega)
      rw [show L - 1 - (a + 1) + 1 = L - 1 - a by omega] at this; exact hr _ _ this)
    (fun a ha => by
      have := h2 (L - 1 - (a + 2)) (by omega)
      rw [show L - 1 - (a + 2) + 2 = L - 1 - a by omega] at this; exact hr _ _ this)
    (i := L - 1 - i) (by omega)
  simp only [show L - 1 - (L - 1 - i) = i by omega, show L - 1 - (L - 1) = 0 by omega] at this
  exact this.congr_set fun x => ⟨fun ⟨n, a1, a2⟩ => ⟨L - 1 - n, by omega, a2⟩, fun ⟨n, a1, a2⟩ =>
    ⟨L - 1 - n, by omega, by rw [a2, show L - 1 - (L - 1 - n) = n by omega]⟩⟩

end square

/-! ### Vectors with three coordinates -/

/-- the vector with entries `x, y, z` at `a, b, e` -/
def v3 (a b : Fin 3) (x y z : ℕ) : Fin 3 → ℕ := fun c => if c = a then x else if c = b then y else z

variable {a b e : Fin 3}

theorem v3_a (x y z : ℕ) : v3 a b x y z a = x := by simp [v3]
theorem v3_b (h : Dist a b e) (x y z : ℕ) : v3 a b x y z b = y := by simp [v3, h.jl.symm]
theorem v3_e (h : Dist a b e) (x y z : ℕ) : v3 a b x y z e = z := by simp [v3, h.jk.symm, h.lk.symm]

theorem ext3 (h : Dist a b e) {f g : Fin 3 → ℕ} (h1 : f a = g a) (h2 : f b = g b) (h3 : f e = g e) : f = g := by
  funext c; rcases h.all c with rfl | rfl | rfl <;> assumption

theorem all3 (h : Dist a b e) {P : Fin 3 → Prop} : (∀ c, P c) ↔ P a ∧ P b ∧ P e :=
  ⟨fun k => ⟨k a, k b, k e⟩, fun ⟨h1, h2, h3⟩ c => by rcases h.all c with rfl | rfl | rfl <;> assumption⟩

theorem mem_Bx3 (h : Dist a b e) {lo hi y : Fin 3 → ℕ} {s : ℕ} : y ∈ Bx lo hi s ↔
    (lo a ≤ y a ∧ y a ≤ hi a) ∧ (lo b ≤ y b ∧ y b ≤ hi b) ∧ (lo e ≤ y e ∧ y e ≤ hi e) ∧ y a + y b + y e = s := by
  show ((∀ c, lo c ≤ y c ∧ y c ≤ hi c) ∧ ∑ c, y c = s) ↔ _
  rw [all3 h, h.sum]; tauto

theorem mv_a {y : Fin 3 → ℕ} : mv y a b a = y a + 1 := by simp [mv]
theorem mv_b (h : a ≠ b) {y : Fin 3 → ℕ} : mv y a b b = y b - 1 := by simp [mv, h.symm]
theorem mv_e {c : Fin 3} (h1 : c ≠ a) (h2 : c ≠ b) {y : Fin 3 → ℕ} : mv y a b c = y c := by simp [mv, h1, h2]

/-- condition (G) for the edge that raises `a` and lowers `b`; `lo, hi` are the bounds, `y` the vector -/
def G3 (lo hi y : Fin 3 → ℕ) (a b e : Fin 3) : Prop :=
  y e = hi e ∨ y e = lo e ∨ (y a + 2 ≤ hi a ∧ lo a + 1 ≤ y a ∧ (y b + 1 ≤ hi b ∨ lo b + 2 ≤ y b)) ∨
  (lo b + 2 ≤ y b ∧ y b + 1 ≤ hi b ∧ (lo a + 1 ≤ y a ∨ y a + 2 ≤ hi a)) ∨
  (y a + 1 = hi a ∧ lo a + 1 = y a ∧ y b + 1 = hi b ∧ lo b + 1 = y b ∧ y e + 1 = hi e ∧ lo e + 1 = y e)

/-- a step in the coordinates `a, b` -/
theorem St.of3 (h : Dist a b e) {y y' : Fin 3 → ℕ} (h1 : y' a = y a + 1) (h2 : y b = y' b + 1) (h3 : y' e = y e) :
    St y y' := by
  refine ⟨a, b, h.jl, by omega, ext3 h ?_ ?_ ?_⟩
  · rw [mv_a, h1]
  · rw [mv_b h.jl]; omega
  · rw [mv_e h.jk.symm h.lk.symm, h3]

/-- **Up along a path**: the third coordinate stays. -/
theorem path3 (h : Dist a b e) {lo hi : Fin 3 → ℕ} : ∀ (n : ℕ) (y y' : Fin 3 → ℕ),
    (∀ c, lo c ≤ y c ∧ y c ≤ hi c) → y' a = y a + n → y b = y' b + n → y' e = y e → lo b ≤ y' b → y' a ≤ hi a →
    (y' a = hi a ∨ y' b = lo b) →
    Trav St {z | z ∈ Bx lo hi (∑ c, y c) ∧ z e = y e ∧ y a ≤ z a} y y' := by
  intro n
  induction n with
  | zero =>
    intro y y' hy h1 h2 h3 h4 h5 h6
    obtain rfl : y' = y := ext3 h (by omega) (by omega) h3
    refine (Trav.single St y').congr_set fun z => ?_
    rw [Set.mem_singleton_iff, Set.mem_setOf_eq, mem_Bx3 h, h.sum]
    constructor
    · rintro rfl; have ya := hy a; have yb := hy b; have ye := hy e; omega
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩; exact ext3 h (by omega) (by omega) a5
  | succ n ih =>
    intro y y' hy h1 h2 h3 h4 h5 h6
    have ya := hy a; have yb := hy b; have ye := hy e
    set w := v3 a b (y a + 1) (y b - 1) (y e) with hw
    have wa : w a = y a + 1 := v3_a _ _ _
    have wb : w b = y b - 1 := v3_b h _ _ _
    have we : w e = y e := v3_e h _ _ _
    have hs : ∑ c, w c = ∑ c, y c := by rw [h.sum, h.sum, wa, wb, we]; omega
    have t := ih w y' ((all3 h).2 ⟨by omega, by omega, by omega⟩) (by omega) (by omega) (by omega) h4 h5 h6
    rw [hs] at t
    refine ((Trav.single St y).append (St.of3 h wa (by omega) we) t ?_).congr_set fun z => ?_
    · rw [Set.disjoint_singleton_left]; rintro ⟨-, -, a3⟩; omega
    · rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_setOf_eq, mem_Bx3 h, h.sum]
      constructor
      · rintro (rfl | ⟨a1, a2, a3⟩)
        · omega
        · exact ⟨a1, by omega, by omega⟩
      · rintro ⟨a1, a2, a3⟩
        by_cases c : z a = y a
        · left; exact ext3 h c (by omega) a2
        · right; exact ⟨a1, by omega, by omega⟩

/-- **A box in which coordinate `e` is fixed is a path.** -/
theorem path_box (h : Dist a b e) {lo hi y y' : Fin 3 → ℕ} (hy : ∀ c, lo c ≤ y c ∧ y c ≤ hi c)
    (hy' : ∀ c, lo c ≤ y' c ∧ y' c ≤ hi c) (hs : ∑ c, y c = ∑ c, y' c) (he : lo e = hi e)
    (h1 : y a = lo a ∨ y b = hi b) (h2 : y' a = hi a ∨ y' b = lo b) :
    Trav St (Bx lo hi (∑ c, y c)) y y' := by
  have ya := hy a; have yb := hy b; have ye := hy e; have ya' := hy' a; have yb' := hy' b; have ye' := hy' e
  rw [h.sum, h.sum] at hs
  refine (path3 h (lo := lo) (hi := hi) (y' a - y a) y y' hy (by omega) (by omega) (by omega) (by omega) (by omega)
    h2).congr_set fun z => ?_
  rw [Set.mem_setOf_eq, mem_Bx3 h, h.sum]
  constructor
  · exact fun a1 => a1.1
  · intro a1; exact ⟨a1, by omega, by omega⟩

/-! ### Strips: coordinate `a` has the capacity 1 -/

/-- the vectors in the order of `2 y_b + y_a` -/
def stripV (a b : Fin 3) (s n : ℕ) : Fin 3 → ℕ := v3 a b (n % 2) (n / 2) (s - n % 2 - n / 2)

theorem strip_all (h : Dist a b e) {c y y' : Fin 3 → ℕ} (hc : c a = 1) (hy : ∀ x, y x ≤ c x) (hy' : ∀ x, y' x ≤ c x)
    (hs : ∑ x, y x = ∑ x, y' x) (hne : y ≠ y')
    (hend : (y' b = 0 ∧ y' a = 0) ∨ (y' e = c e ∧ (y' a = 1 ∨ (y' b = 0 ∧ y' a = 0))) ∨
      (y' b = c b ∧ y' a = 1) ∨ (y' e = 0 ∧ (y' a = 0 ∨ (y' b = c b ∧ y' a = 1)))) : Ex c y y' := by
  have ya := hy a; have yb := hy b; have ye := hy e; have ya' := hy' a; have yb' := hy' b; have ye' := hy' e
  have hs0 := hs; rw [h.sum, h.sum] at hs
  set s := ∑ x, y x with hsd
  have hsv : s = y a + y b + y e := h.sum y
  -- the numbers of the vectors
  set n0 := 2 * (s - c e) - 1 with hn0
  set n1 := min (2 * c b + 1) (2 * s) with hn1
  have hf : ∀ z : Fin 3 → ℕ, z ∈ Ly c s ↔ ∃ n, n < n1 + 1 - n0 ∧ z = stripV a b s (n0 + n) := by
    intro z
    rw [mem_Bx3 h]
    constructor
    · rintro ⟨a1, a2, a3, a4⟩
      refine ⟨2 * z b + z a - n0, by omega, ext3 h ?_ ?_ ?_⟩
      · rw [stripV, v3_a]; omega
      · rw [stripV, v3_b h]; omega
      · rw [stripV, v3_e h]; omega
    · rintro ⟨n, hn, rfl⟩
      rw [stripV, v3_a, v3_b h, v3_e h]; omega
  have hinj : ∀ i j, i < n1 + 1 - n0 → j < n1 + 1 - n0 → stripV a b s (n0 + i) = stripV a b s (n0 + j) → i = j := by
    intro i j _ _ e1
    have k1 := congrFun e1 a; have k2 := congrFun e1 b
    rw [stripV, stripV, v3_a, v3_a] at k1; rw [stripV, stripV, v3_b h, v3_b h] at k2; omega
  have step1 : ∀ i, i + 1 < n1 + 1 - n0 → St (stripV a b s (n0 + i)) (stripV a b s (n0 + (i + 1))) := by
    intro i hi
    by_cases c1 : (n0 + i) % 2 = 0
    · refine St.of3 (a := a) (b := e) (e := b) ⟨h.jk, h.jl, h.lk.symm⟩ ?_ ?_ ?_ <;>
        simp only [stripV, v3_a, v3_b h, v3_e h] <;> omega
    · refine St.of3 (a := b) (b := a) (e := e) ⟨h.jl.symm, h.lk, h.jk⟩ ?_ ?_ ?_ <;>
        simp only [stripV, v3_a, v3_b h, v3_e h] <;> omega
  have step2 : ∀ i, i + 2 < n1 + 1 - n0 → St (stripV a b s (n0 + i)) (stripV a b s (n0 + (i + 2))) := by
    intro i hi
    refine St.of3 (a := b) (b := e) (e := a) ⟨h.lk, h.jl.symm, h.jk.symm⟩ ?_ ?_ ?_ <;>
        simp only [stripV, v3_a, v3_b h, v3_e h] <;> omega
  have hyL : y ∈ Ly c s := ⟨fun x => ⟨Nat.zero_le _, hy x⟩, rfl⟩
  have hyL' : y' ∈ Ly c s := ⟨fun x => ⟨Nat.zero_le _, hy' x⟩, hs0.symm⟩
  obtain ⟨i, hi, ei⟩ := (hf y).1 hyL
  obtain ⟨i', hi', ei'⟩ := (hf y').1 hyL'
  have hii : i ≠ i' := fun e1 => hne (by rw [ei, ei', e1])
  have k1 : y' a = (n0 + i') % 2 := by rw [ei', stripV, v3_a]
  have k2 : y' b = (n0 + i') / 2 := by rw [ei', stripV, v3_b h]
  have hor : i' = 0 ∨ i' = n1 + 1 - n0 - 1 := by omega
  unfold Ex
  rw [← hsd, ei, ei']
  rcases hor with e1 | e1
  · rw [e1]
    exact (sq_first (f := fun n => stripV a b s (n0 + n)) (fun _ _ => St.symm) hinj step1 step2 (by omega) hi).congr_set
      fun x => (hf x).symm
  · rw [e1]
    exact (sq_last (f := fun n => stripV a b s (n0 + n)) (fun _ _ => St.symm) hinj step1 step2 (by omega)).congr_set
      fun x => (hf x).symm

/-- the last but one vector of a strip, if the last one has `y a = 0` -/
theorem strip_snd (h : Dist a b e) {c y : Fin 3 → ℕ} (hc : c a = 1) (hy : ∀ x, y x ≤ c x) (h0 : y a = 0)
    (h2 : 2 ≤ y e) (hb : y a + y b + y e ≤ c b) : Ex c y (v3 a b 1 (y a + y b + y e - 1) 0) := by
  have ya := hy a; have yb := hy b; have ye := hy e
  set s := y a + y b + y e with hsv
  have hs : ∑ x, y x = s := h.sum y
  set y1 := v3 a b 1 (s - 2) 1 with hy1
  have t1 : Trav St (Ly (v3 a b 1 (s - 2) (c e)) s) y y1 := by
    have := strip_all h (c := v3 a b 1 (s - 2) (c e)) (y := y) (y' := y1) (v3_a _ _ _)
      ((all3 h).2 ⟨by rw [v3_a]; omega, by rw [v3_b h]; omega, by rw [v3_e h]; omega⟩)
      ((all3 h).2 ⟨by rw [hy1, v3_a, v3_a], by rw [hy1, v3_b h, v3_b h], by rw [hy1, v3_e h, v3_e h]; omega⟩)
      (by rw [h.sum, h.sum, hy1, v3_a, v3_b h, v3_e h]; omega)
      (fun hh => by have := congrFun hh a; rw [hy1, v3_a] at this; omega)
      (Or.inr (Or.inr (Or.inl ⟨by rw [hy1, v3_b h, v3_b h], by rw [hy1, v3_a]⟩)))
    unfold Ex at this; rwa [hs] at this
  have s1 : St y1 (v3 a b 0 (s - 1) 1) := St.of3 (a := b) (b := a) (e := e) ⟨h.jl.symm, h.lk, h.jk⟩
    (by rw [hy1, v3_b h, v3_b h]; omega) (by rw [hy1, v3_a, v3_a]) (by rw [hy1, v3_e h, v3_e h])
  have s2 : St (v3 a b 0 (s - 1) 1) (v3 a b 0 s 0) := St.of3 (a := b) (b := e) (e := a) ⟨h.lk, h.jl.symm, h.jk.symm⟩
    (by rw [v3_b h, v3_b h]; omega) (by rw [v3_e h, v3_e h]) (by rw [v3_a, v3_a])
  have s3 : St (v3 a b 0 s 0) (v3 a b 1 (s - 1) 0) := St.of3 h
    (by rw [v3_a, v3_a]) (by rw [v3_b h, v3_b h]; omega) (by rw [v3_e h, v3_e h])
  have d1 : v3 a b 0 (s - 1) 1 ≠ v3 a b 0 s 0 := fun hh => by
    have := congrFun hh e; rw [v3_e h, v3_e h] at this; omega
  have d2 : v3 a b 0 (s - 1) 1 ≠ v3 a b 1 (s - 1) 0 := fun hh => by
    have := congrFun hh e; rw [v3_e h, v3_e h] at this; omega
  have d3 : v3 a b 0 s 0 ≠ v3 a b 1 (s - 1) 0 := fun hh => by
    have := congrFun hh a; rw [v3_a, v3_a] at this; omega
  have t2 := (Trav.single St (v3 a b 0 (s - 1) 1)).append s2 ((Trav.single St (v3 a b 0 s 0)).append s3
    (Trav.single St (v3 a b 1 (s - 1) 0)) (by simpa using d3)) (by
      rw [Set.disjoint_singleton_left]; rintro (hh | hh); exacts [d1 hh, d2 hh])
  unfold Ex; rw [hs]
  refine (t1.append s1 t2 ?_).congr_set fun z => ?_
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    have := (hz.1 b).2; rw [v3_b h] at this
    rcases hz' with hh | hh | hh <;> rw [hh, v3_b h] at this <;> omega
  · rw [Set.mem_union, mem_Bx3 h, mem_Bx3 h, v3_a, v3_b h, v3_e h]
    simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (hh | hh | hh | hh)
      · omega
      · rw [hh, v3_a, v3_b h, v3_e h]; omega
      · rw [hh, v3_a, v3_b h, v3_e h]; omega
      · rw [hh, v3_a, v3_b h, v3_e h]; omega
    · intro hz
      by_cases c1 : z b ≤ s - 2
      · left; omega
      · right
        by_cases c2 : z b = s
        · right; left; exact ext3 h (by rw [v3_a]; omega) (by rw [v3_b h]; omega) (by rw [v3_e h]; omega)
        · by_cases c3 : z a = 0
          · left; exact ext3 h (by rw [v3_a]; omega) (by rw [v3_b h]; omega) (by rw [v3_e h]; omega)
          · right; right; exact ext3 h (by rw [v3_a]; omega) (by rw [v3_b h]; omega) (by rw [v3_e h]; omega)

end NaturalCut
