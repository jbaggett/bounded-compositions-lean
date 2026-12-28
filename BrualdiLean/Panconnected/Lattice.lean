/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regions of the triangular lattice, counted modulo two

The points of the triangular lattice are the pairs of integers, with six unit steps in cyclic order.
A set of triangles is a function to `ZMod 2`.  A closed walk is the boundary of a set of triangles
(`IsPolygon.bd_region`), and a set of triangles whose boundary edges lie inside a simple closed polygon is
contained in the polygon's region (`IsPolygon.mono`).  These two facts replace the Jordan curve theorem in
the proof of Theorem C (`topics/flipgraphs/pancyclicity/panconnected/THREE_BINS.md`). -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected.Lattice

open Finset

/-- A point of the triangular lattice. -/
abbrev Pt := ℤ × ℤ

/-- First coordinate of the unit step in direction `k`; directions are numbered in cyclic order. -/
def dx : Fin 6 → ℤ := ![1, 0, -1, -1, 0, 1]

/-- Second coordinate of the unit step in direction `k`. -/
def dy : Fin 6 → ℤ := ![0, 1, 1, 0, -1, -1]

/-- The point `q` steps from `x` in direction `k`. -/
def ray (x : Pt) (k : Fin 6) (q : ℕ) : Pt := (x.1 + q * dx k, x.2 + q * dy k)

/-- The neighbor of `x` in direction `k`. -/
def step (x : Pt) (k : Fin 6) : Pt := (x.1 + dx k, x.2 + dy k)

/-- The triangle with corners `x`, `step x k`, `step x (k + 1)`.  Triangles are numbered by the pair
(column strip, position in the strip). -/
def tri (x : Pt) (k : Fin 6) : ℤ × ℤ :=
  (x.1 + (![0, -1, -1, -1, 0, 0] : Fin 6 → ℤ) k, 2 * x.2 + (![0, 1, 0, -1, -2, -1] : Fin 6 → ℤ) k)

/-- The boundary of a set of triangles, at the edge that leaves `x` in direction `k`. -/
def bd (f : ℤ × ℤ → ZMod 2) (x : Pt) (k : Fin 6) : ZMod 2 := f (tri x k) + f (tri x (k + 5))

/-- One if the two directions agree. -/
def dl (j k : Fin 6) : ZMod 2 := if j = k then 1 else 0

theorem ray_zero (x : Pt) (k : Fin 6) : ray x k 0 = x := by simp [ray]

theorem ray_one (x : Pt) (k : Fin 6) : ray x k 1 = step x k := by simp [ray, step]

theorem ray_succ (x : Pt) (k : Fin 6) (q : ℕ) : ray x k (q + 1) = step (ray x k q) k := by
  refine Prod.ext ?_ ?_ <;> simp only [ray, step] <;> push_cast <;> ring

theorem ray_ray (x : Pt) (k : Fin 6) (q r : ℕ) : ray (ray x k q) k r = ray x k (q + r) := by
  refine Prod.ext ?_ ?_ <;> simp only [ray] <;> push_cast <;> ring

theorem step_inj {x : Pt} {j k : Fin 6} (h : step x j = step x k) : j = k := by
  revert h; fin_cases j <;> fin_cases k <;> simp [step, dx, dy]

theorem step_back (x : Pt) (k : Fin 6) : step (step x k) (k + 3) = x := by
  fin_cases k <;> simp [step, dx, dy]

theorem add_three_three (k : Fin 6) : k + 3 + 3 = k := by revert k; decide

theorem step_eq_iff {x y : Pt} {k : Fin 6} : step x k = y ↔ step y (k + 3) = x := by
  constructor
  · rintro rfl; exact step_back x k
  · rintro rfl
    have := step_back y (k + 3)
    rwa [add_three_three] at this

theorem tri_step (x : Pt) (k : Fin 6) : tri (step x k) (k + 3) = tri x (k + 5) ∧
    tri (step x k) (k + 2) = tri x k := by
  fin_cases k <;> simp [step, dx, dy, tri] <;> omega

/-- An edge has the same boundary value from both ends. -/
theorem bd_step (f : ℤ × ℤ → ZMod 2) (x : Pt) (k : Fin 6) :
    bd f (step x k) (k + 3) = bd f x k := by
  unfold bd
  rw [(tri_step x k).1, show k + 3 + 5 = k + 2 by decide +revert, (tri_step x k).2, add_comm]

/-- Around a point the boundary is even. -/
theorem sum_bd (f : ℤ × ℤ → ZMod 2) (x : Pt) : ∑ k, bd f x k = 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  simp only [bd, sum_add_distrib]
  rw [show ∑ k : Fin 6, f (tri x (k + 5)) = ∑ k : Fin 6, f (tri x k) from
    Equiv.sum_comp (Equiv.addRight (5 : Fin 6)) fun k => f (tri x k)]
  exact h2 _

/-- A function without boundary that vanishes somewhere is zero. -/
theorem eq_zero_of_bd {f : ℤ × ℤ → ZMod 2} (h : ∀ x k, bd f x k = 0) {t : ℤ × ℤ} (ht : f t = 0) :
    ∀ s, f s = 0 := by
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hs : ∀ i s, f (i, s + 1) = f (i, s) := by
    intro i s
    obtain ⟨j, rfl | rfl⟩ : ∃ j, s = 2 * j ∨ s = 2 * j + 1 := ⟨s / 2, by omega⟩
    · have := h2 _ _ (h (i + 1, j) 2)
      simpa [tri] using this.symm
    · have := h2 _ _ (h (i, j + 1) 0)
      have e1 : tri (i, j + 1) 0 = (i, 2 * j + 1 + 1) := by simp [tri]; ring
      have e2 : tri (i, j + 1) (0 + 5) = (i, 2 * j + 1) := by simp [tri]; ring
      rwa [e1, e2] at this
  have hi : ∀ i s, f (i, s) = f (i, 0) := by
    intro i s
    induction s using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hs, ih]
    | pred n ih =>
        have := hs i (-(n : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [← this, ih]
  have hc : ∀ i, f (i + 1, 0) = f (i, 0) := by
    intro i
    have := h2 _ _ (h (i + 1, 0) 1)
    simp only [tri] at this
    rw [← hi i 1]
    simpa using this.symm
  have hall : ∀ i, f (i, 0) = f (0, 0) := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hc, ih]
    | pred n ih =>
        have := hc (-(n : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [← this, ih]
  intro s
  rw [show s = (s.1, s.2) from rfl, hi, hall, ← hall t.1, ← hi t.1 t.2]
  exact ht

/-! ## The region of a closed walk -/

/-- The triangles below the edge from `c` in direction `e`, inside its column strip. -/
def below (c : Pt) (e : Fin 6) (t : ℤ × ℤ) : ZMod 2 :=
  if (e ≠ 1 ∧ e ≠ 4) ∧ t.1 = c.1 + (![0, 0, -1, -1, 0, 0] : Fin 6 → ℤ) e ∧
    t.2 < 2 * c.2 + (![0, 0, 1, 0, 0, -1] : Fin 6 → ℤ) e then 1 else 0

/-- One if the edge from `x` in direction `k` is the edge from `c` in direction `e`. -/
def same (c : Pt) (e : Fin 6) (x : Pt) (k : Fin 6) : ZMod 2 :=
  (if x = c then dl k e else 0) + if x = step c e then dl k (e + 3) else 0

/-- The points above a vertical edge. -/
def above (x : Pt) (k : Fin 6) (c : Pt) : ZMod 2 :=
  if (k = 1 ∧ c.1 = x.1 ∧ x.2 < c.2) ∨ (k = 4 ∧ c.1 = x.1 ∧ x.2 ≤ c.2) then 1 else 0

set_option linter.flexible false in
theorem bd_below (c : Pt) (e : Fin 6) (x : Pt) (k : Fin 6) :
    bd (below c e) x k = same c e x k + (above x k c + above x k (step c e)) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨x1, x2⟩ := x
  fin_cases e <;> fin_cases k <;>
    simp [bd, below, same, above, step, dx, dy, tri, dl] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- A simple closed polygon with `m` edges: vertices `c t`, directions `e t`. -/
structure IsPolygon (c : ℕ → Pt) (e : ℕ → Fin 6) (m : ℕ) : Prop where
  three : 3 ≤ m
  next : ∀ t < m, c (t + 1) = step (c t) (e t)
  close : c m = c 0
  inj : ∀ s < m, ∀ t < m, c s = c t → s = t

/-- The edges of a polygon, modulo two. -/
def edges (c : ℕ → Pt) (e : ℕ → Fin 6) (m : ℕ) (x : Pt) (k : Fin 6) : ZMod 2 :=
  ∑ t ∈ range m, same (c t) (e t) x k

/-- The region of a polygon. -/
def region (c : ℕ → Pt) (e : ℕ → Fin 6) (m : ℕ) (t : ℤ × ℤ) : ZMod 2 :=
  ∑ s ∈ range m, below (c s) (e s) t

theorem sum_pairs (g : ℕ → ZMod 2) (m : ℕ) : ∑ t ∈ range m, (g t + g (t + 1)) = g 0 + g m := by
  have h2 : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
  induction m with
  | zero => simpa using (show ∀ a : ZMod 2, 0 = a + a by decide) (g 0)
  | succ m ih => rw [sum_range_succ, ih, h2]

namespace IsPolygon

variable {c : ℕ → Pt} {e : ℕ → Fin 6} {m : ℕ}

theorem bd_region (h : IsPolygon c e m) (x : Pt) (k : Fin 6) :
    bd (region c e m) x k = edges c e m x k := by
  have h0 : ∑ t ∈ range m, (above x k (c t) + above x k (c (t + 1))) = 0 := by
    rw [sum_pairs (fun t => above x k (c t)), h.close]
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  unfold bd region edges
  rw [← sum_add_distrib, ← add_zero (∑ t ∈ range m, same _ _ _ _), ← h0, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [h.next t (mem_range.mp ht)]
  exact bd_below _ _ _ _

theorem edges_off (h : IsPolygon c e m) {x : Pt} (hx : ∀ t < m, x ≠ c t) (k : Fin 6) :
    edges c e m x k = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have ht := mem_range.mp ht
  have h1 : x ≠ step (c t) (e t) := by
    rw [← h.next t ht]
    rcases Nat.lt_or_ge (t + 1) m with h2 | h2
    · exact hx _ h2
    · rw [show t + 1 = m by omega, h.close]; exact hx 0 (by have := h.three; omega)
  simp [same, hx t ht, h1]

theorem edges_on (h : IsPolygon c e m) {t u : ℕ} (ht : t < m) (hu : u < m) (hut : c (u + 1) = c t)
    (k : Fin 6) : edges c e m (c t) k = dl k (e t) + dl k (e u + 3) := by
  have hm := h.three
  unfold edges same
  rw [sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem t (mem_range.mpr ht)
      fun s hs hst => if_neg fun h' => hst (h.inj s (mem_range.mp hs) t ht h'.symm), if_pos rfl]
  · rw [sum_eq_single_of_mem u (mem_range.mpr hu), if_pos (by rw [← h.next u hu, hut])]
    intro s hs hsu
    have hs := mem_range.mp hs
    refine if_neg fun h' => hsu ?_
    rw [← h.next s hs, ← hut] at h'
    have key : ∀ i < m, ∀ j < m, c (i + 1) = c (j + 1) → i ≤ j → i = j := by
      intro i hi j hj hij hle
      by_contra hne
      rcases Nat.lt_or_ge (j + 1) m with h2 | h2
      · have := h.inj _ (by omega) _ h2 hij; omega
      · rw [show j + 1 = m by omega, h.close] at hij
        have := h.inj _ (by omega) _ (by omega) hij; omega
    rcases Nat.le_total s u with h2 | h2
    · exact key s hs u hu h'.symm h2
    · exact (key u hu s hs h' h2).symm

/-- A polygon never turns back. -/
theorem turn_ne (h : IsPolygon c e m) {t u : ℕ} (ht : t < m) (hu : u < m) (hut : c (u + 1) = c t) :
    e t ≠ e u + 3 := by
  have hm := h.three
  intro h'
  have h1 : c (t + 1) = c u := by
    rw [h.next t ht, h', ← hut, h.next u hu, step_back]
  rcases Nat.lt_or_ge (t + 1) m with h2 | h2
  · have h3 := h.inj _ h2 _ hu h1
    have h4 : c (t + 1 + 1) = c t := by rw [h3, hut]
    rcases Nat.lt_or_ge (t + 1 + 1) m with h5 | h5
    · have := h.inj _ h5 _ ht h4; omega
    · rw [show t + 1 + 1 = m by omega, h.close] at h4
      have := h.inj _ (by omega) _ ht h4; omega
  · rw [show t + 1 = m by omega, h.close] at h1
    have h3 := h.inj _ (by omega) _ hu h1
    have h4 : c (0 + 1) = c t := by rw [h3, hut]
    have := h.inj _ (by omega) _ ht h4; omega

theorem exists_prev (h : IsPolygon c e m) {t : ℕ} (ht : t < m) : ∃ u < m, c (u + 1) = c t := by
  have hm := h.three
  rcases Nat.eq_zero_or_pos t with rfl | h1
  · exact ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega, h.close]⟩
  · exact ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega]⟩

theorem edges_self (h : IsPolygon c e m) {t : ℕ} (ht : t < m) : edges c e m (c t) (e t) = 1 := by
  obtain ⟨u, hu, hut⟩ := h.exists_prev ht
  rw [h.edges_on ht hu hut]
  simp [dl, h.turn_ne ht hu hut]

theorem bounded (c : ℕ → Pt) (m : ℕ) : ∃ N : ℕ, ∀ t ≤ m, |(c t).1| ≤ N ∧ |(c t).2| ≤ N := by
  induction m with
  | zero =>
      refine ⟨(|(c 0).1| + |(c 0).2|).toNat, fun t ht => ?_⟩
      obtain rfl : t = 0 := by omega
      have h1 := abs_nonneg (c 0).1
      have h2 := abs_nonneg (c 0).2
      constructor <;> omega
  | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + (|(c (m + 1)).1| + |(c (m + 1)).2|).toNat, fun t ht => ?_⟩
      have h1 := abs_nonneg (c (m + 1)).1
      have h2 := abs_nonneg (c (m + 1)).2
      rcases Nat.lt_or_ge m t with h3 | h3
      · obtain rfl : t = m + 1 := by omega
        constructor <;> omega
      · have := hN t h3
        constructor <;> omega

/-- The region of a polygon is bounded. -/
theorem far (h : IsPolygon c e m) : ∃ N : ℕ, ∀ t : ℤ × ℤ, (N ≤ |t.1| ∨ N ≤ |t.2|) →
    region c e m t = 0 := by
  obtain ⟨N, hN⟩ := bounded c m
  refine ⟨2 * N + 5, fun t ht => ?_⟩
  by_cases hlow : t.2 ≤ -(2 * N + 5)
  · have h0 : ∑ s ∈ range m, ((fun s => if (c s).1 ≤ t.1 then (1 : ZMod 2) else 0) s +
        (fun s => if (c s).1 ≤ t.1 then (1 : ZMod 2) else 0) (s + 1)) = 0 := by
      rw [sum_pairs, h.close]
      exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
    rw [← h0]
    refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.mp hs
    have h1 := (abs_le.mp (hN s hs.le).2).1
    beta_reduce
    rw [h.next s hs]
    generalize e s = k at *
    fin_cases k <;> simp [below, step, dx] <;> split_ifs <;> first | rfl | (exfalso; omega)
  · refine sum_eq_zero fun s hs => if_neg fun h' => ?_
    have hs := mem_range.mp hs
    obtain ⟨-, h1, h2⟩ := h'
    have h3 := abs_le.mp (hN s hs.le).1
    have h4 := abs_le.mp (hN s hs.le).2
    have h5 : |t.1| ≤ N + 1 := by
      rw [h1, abs_le]; generalize e s = k; fin_cases k <;> simp <;> omega
    have h6 : t.2 < 2 * N + 2 := by
      refine h2.trans_le ?_; generalize e s = k; fin_cases k <;> simp <;> omega
    have h7 : |t.2| < 2 * N + 5 := by rw [abs_lt]; omega
    push_cast at ht
    omega

/-- **Comparison of regions.**  Let `g` be a bounded set of triangles.  If every boundary edge of `g`
that is not an edge of the polygon lies inside the polygon, then `g` is contained in the region. -/
theorem mono (h : IsPolygon c e m) {g : ℤ × ℤ → ZMod 2}
    (hg : ∃ N : ℕ, ∀ t : ℤ × ℤ, (N ≤ |t.1| ∨ N ≤ |t.2|) → g t = 0)
    (hin : ∀ x k, bd g x k ≠ 0 → edges c e m x k = 0 → region c e m (tri x k) = 1)
    (t : ℤ × ℤ) (ht : region c e m t = 0) : g t = 0 := by
  have hm := h.three
  set f := region c e m with hf
  have hbf : ∀ x k, bd f x k = edges c e m x k := h.bd_region
  -- the part of `g` outside the polygon
  let X : ℤ × ℤ → ZMod 2 := fun t => g t * (1 + f t)
  have hX0 : ∀ x k, edges c e m x k = 0 → bd X x k = 0 := by
    intro x k h0
    have h1 := hbf x k
    rw [h0] at h1
    have h2 := hin x k
    simp only [bd] at h1 h2
    simp only [bd, X]
    generalize f (tri x k) = a at *
    generalize f (tri x (k + 5)) = b at *
    generalize g (tri x k) = a' at *
    generalize g (tri x (k + 5)) = b' at *
    have h3 := fun h' => h2 h' h0
    clear h2 ht hin
    revert a b a' b'
    decide
  -- at every vertex of the polygon its two edges have the same boundary value
  have hturn : ∀ t < m, ∀ u < m, c (u + 1) = c t → bd X (c t) (e t) = bd X (c u) (e u) := by
    intro t ht u hu hut
    have hne := h.turn_ne ht hu hut
    have hsum := sum_bd X (c t)
    rw [← sum_subset (subset_univ {e t, e u + 3}), sum_pair hne] at hsum
    · rw [← bd_step X (c u), ← h.next u hu, hut]
      exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ hsum
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      exact hX0 _ _ (by rw [h.edges_on ht hu hut]; simp [dl, hk.1, hk.2])
  have hconst : ∀ t < m, bd X (c t) (e t) = bd X (c 0) (e 0) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro ht; rw [hturn (t + 1) ht t (by omega) rfl, ih (by omega)]
  -- hence the boundary of that part is nothing or the whole polygon
  have hX : ∀ x k, bd X x k = bd X (c 0) (e 0) * edges c e m x k := by
    intro x k
    by_cases h0 : edges c e m x k = 0
    · rw [h0, hX0 x k h0, mul_zero]
    · rw [(show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h0, mul_one]
      by_cases hx : ∀ t < m, x ≠ c t
      · exact absurd (h.edges_off hx k) h0
      · push Not at hx
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨u, hu, hut⟩ := h.exists_prev ht
        rw [h.edges_on ht hu hut] at h0
        by_cases h1 : k = e t
        · rw [h1, hconst t ht]
        · by_cases h2 : k = e u + 3
          · rw [h2, ← hut, h.next u hu, bd_step, hconst u hu]
          · exact absurd (by simp [dl, h1, h2]) h0
  obtain ⟨N, hN⟩ := hg
  obtain ⟨M, hM⟩ := h.far
  have hlarge : ∀ K : ℕ, K ≤ N + M → (K : ℤ) ≤ |((N + M : ℕ) : ℤ)| := by
    intro K hK; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hK
  have hz : ∀ s, X s + bd X (c 0) (e 0) * f s = 0 := by
    refine eq_zero_of_bd (f := fun s => X s + bd X (c 0) (e 0) * f s) (t := (0, ((N + M : ℕ) : ℤ)))
      (fun x k => ?_) ?_
    · have h1 := hX x k
      rw [← hbf x k] at h1
      revert h1
      generalize bd X (c 0) (e 0) = z
      simp only [bd]
      generalize X (tri x k) = a
      generalize X (tri x (k + 5)) = b
      generalize f (tri x k) = a'
      generalize f (tri x (k + 5)) = b'
      revert z a b a' b'
      decide
    · have h1 : f (0, ((N + M : ℕ) : ℤ)) = 0 := hM _ (Or.inr (hlarge M (by omega)))
      have h2 : g (0, ((N + M : ℕ) : ℤ)) = 0 := hN _ (Or.inr (hlarge N (by omega)))
      change g _ * (1 + f _) + _ * f _ = 0
      rw [h1, h2, zero_mul, mul_zero, add_zero]
  have := hz t
  simpa [X, ht] using this

end IsPolygon

end BrualdiInterchange.Panconnected.Lattice
