/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Lattice

/-! # Short-cuts of a path in the triangular lattice

A short-cut of a path is a straight segment between two of its vertices that meets the path nowhere
else and is not part of it.  Together with the part of the path between its ends it encloses a region.
If that region is not a strip of height one with the path on its other side, there is a short-cut with
a smaller region (`descend`, `bump_or_smaller`).  So a path with a short-cut has a *bump*
(`exists_bump`): a short-cut that is shorter by exactly one than the part of the path it replaces. -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected.Lattice

open Finset

/-! ## Rays -/

theorem ray_back {x : Pt} {k : Fin 6} {q r : ℕ} (h : q ≤ r) :
    ray (ray x k r) (k + 3) q = ray x k (r - q) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  fin_cases k <;> simp [ray, dx, dy] <;> omega

theorem ray_dir {x : Pt} {j k : Fin 6} {q i : ℕ} (h : ray x j q = ray x k i) (hq : 0 < q) :
    j = k := by
  revert h
  fin_cases j <;> fin_cases k <;> simp [ray, dx, dy] <;> omega

theorem ray_inj {x : Pt} {k : Fin 6} {q i : ℕ} (h : ray x k q = ray x k i) : q = i := by
  revert h
  fin_cases k <;> simp [ray, dx, dy]

theorem ray_ne {x : Pt} {k : Fin 6} {q : ℕ} (hq : 0 < q) : ray x k q ≠ x := by
  intro h
  rw [← ray_zero x k, ray_ray] at h
  have := ray_inj h
  omega

/-- Every ray leaves every bounded region. -/
theorem ray_far (x : Pt) (k : Fin 6) (N : ℕ) :
    ∃ q, (N : ℤ) ≤ |(tri (ray x k q) k).1| ∨ (N : ℤ) ≤ |(tri (ray x k q) k).2| := by
  refine ⟨N + 2 * x.1.natAbs + 2 * x.2.natAbs + 5, ?_⟩
  have h1 := le_abs_self x.1
  have h2 := le_abs_self x.2
  have h3 := neg_abs_le x.1
  have h4 := neg_abs_le x.2
  simp only [le_abs]
  fin_cases k <;> simp [tri, ray, dx, dy] <;> omega

/-- If no boundary edge meets a point, the six triangles around it are together in or out. -/
theorem around {f : ℤ × ℤ → ZMod 2} {x : Pt} (h : ∀ k, bd f x k = 0) (i j : Fin 6) :
    f (tri x i) = f (tri x j) := by
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hs : ∀ k : Fin 6, f (tri x (k + 1)) = f (tri x k) := fun k => by
    have := h2 _ _ (h (k + 1))
    rwa [(show ∀ k : Fin 6, k + 1 + 5 = k by decide) k] at this
  have h0 : ∀ k : Fin 6, f (tri x k) = f (tri x 0) := by
    intro k
    fin_cases k
    · rfl
    · exact hs 0
    · exact (hs 1).trans (hs 0)
    · exact (hs 2).trans ((hs 1).trans (hs 0))
    · exact (hs 3).trans ((hs 2).trans ((hs 1).trans (hs 0)))
    · exact (hs 4).trans ((hs 3).trans ((hs 2).trans ((hs 1).trans (hs 0))))
  rw [h0 i, h0 j]

/-! ## Paths and short-cuts -/

/-- A path with `n` edges: vertices `p t`, directions `e t`. -/
structure IsPath (p : ℕ → Pt) (e : ℕ → Fin 6) (n : ℕ) : Prop where
  next : ∀ t < n, p (t + 1) = step (p t) (e t)
  inj : ∀ s ≤ n, ∀ t ≤ n, p s = p t → s = t

/-- A segment with `r` edges in direction `k` from `p a` to `p b`, with no other vertex on the path,
that is not an edge of the path. -/
structure ShortCut (p : ℕ → Pt) (n a b : ℕ) (k : Fin 6) (r : ℕ) : Prop where
  lt : a + 2 ≤ b
  le : b ≤ n
  pos : 1 ≤ r
  last : p b = ray (p a) k r
  free : ∀ q, 0 < q → q < r → ∀ t ≤ n, p t ≠ ray (p a) k q

/-- `f` is the region between a short-cut and the path. -/
structure Fills (p : ℕ → Pt) (e : ℕ → Fin 6) (a b : ℕ) (k : Fin 6) (r : ℕ)
    (f : ℤ × ℤ → ZMod 2) : Prop where
  path : ∀ t, a < t → t < b → ∀ j, bd f (p t) j = dl j (e t) + dl j (e (t - 1) + 3)
  first : ∀ j, bd f (p a) j = dl j (e a) + dl j k
  seg : ∀ q, 0 < q → q < r → ∀ j, bd f (ray (p a) k q) j = dl j (k + 3) + dl j k
  off : ∀ x, (∀ t, a ≤ t → t ≤ b → x ≠ p t) → (∀ q, 0 < q → q < r → x ≠ ray (p a) k q) →
    ∀ j, bd f x j = 0
  path_on : ∀ t, a ≤ t → t < b → bd f (p t) (e t) = 1
  seg_first : bd f (p a) k = 1
  seg_last : bd f (p b) (k + 3) = 1
  cases : ∀ x j, bd f x j ≠ 0 →
    (∃ t, a ≤ t ∧ t < b ∧ (x = p t ∧ j = e t ∨ x = step (p t) (e t) ∧ j = e t + 3)) ∨
    ∃ q < r, x = ray (p a) k q ∧ j = k ∨ x = step (ray (p a) k q) k ∧ j = k + 3
  far : ∃ N : ℕ, ∀ t : ℤ × ℤ, ((N : ℤ) ≤ |t.1| ∨ (N : ℤ) ≤ |t.2|) → f t = 0
  mono : ∀ g : ℤ × ℤ → ZMod 2, (∃ N : ℕ, ∀ t : ℤ × ℤ, ((N : ℤ) ≤ |t.1| ∨ (N : ℤ) ≤ |t.2|) → g t = 0) →
    (∀ x j, bd g x j ≠ 0 → bd f x j = 0 → f (tri x j) = 1) → ∀ t, f t = 0 → g t = 0

theorem exists_fills {p : ℕ → Pt} {e : ℕ → Fin 6} {n a b r : ℕ} {k : Fin 6} (P : IsPath p e n)
    (S : ShortCut p n a b k r) : ∃ f, Fills p e a b k r f := by
  obtain ⟨hlt, hle, hpos, hlast, hfree⟩ := S
  let c : ℕ → Pt := fun t => if t ≤ b - a then p (a + t) else ray (p a) k (r - (t - (b - a)))
  let e' : ℕ → Fin 6 := fun t => if t < b - a then e (a + t) else k + 3
  have c1 : ∀ t, a ≤ t → t ≤ b → c (t - a) = p t := fun t h1 h2 => by
    simp only [c]; rw [if_pos (by omega), show a + (t - a) = t by omega]
  have e1 : ∀ t, a ≤ t → t < b → e' (t - a) = e t := fun t h1 h2 => by
    simp only [e']; rw [if_pos (by omega), show a + (t - a) = t by omega]
  have c2 : ∀ q ≤ r, c (b - a + (r - q)) = ray (p a) k q := fun q h1 => by
    simp only [c]
    split_ifs with h2
    · obtain rfl : q = r := by omega
      rw [← hlast]; congr 1; omega
    · congr 1; omega
  have e2 : ∀ t, b - a ≤ t → e' t = k + 3 := fun t h1 => if_neg (by omega)
  have hC : IsPolygon c e' (b - a + r) := by
    refine ⟨by omega, fun t ht => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge t (b - a) with h1 | h1
      · have h2 := c1 (a + t + 1) (by omega) (by omega)
        have h3 := c1 (a + t) (by omega) (by omega)
        have h4 := e1 (a + t) (by omega) (by omega)
        rw [show a + t + 1 - a = t + 1 by omega] at h2
        rw [show a + t - a = t by omega] at h3 h4
        rw [h2, h3, h4]; exact P.next _ (by omega)
      · have h2 := c2 (r - (t - (b - a))) (by omega)
        have h3 := c2 (r - (t - (b - a)) - 1) (by omega)
        rw [show b - a + (r - (r - (t - (b - a)))) = t by omega] at h2
        rw [show b - a + (r - (r - (t - (b - a)) - 1)) = t + 1 by omega] at h3
        rw [h2, h3, e2 t h1, ← ray_one, ray_back (by omega)]
    · have h1 := c2 0 (by omega)
      have h2 := c1 a le_rfl (by omega)
      rw [Nat.sub_zero, ray_zero] at h1
      rw [Nat.sub_self] at h2
      rw [h1, h2]
    · -- every index is one on the path or one on the segment
      have key : ∀ t < b - a + r, (∃ s, a ≤ s ∧ s ≤ b ∧ t = s - a ∧ c t = p s) ∨
          ∃ q, 0 < q ∧ q < r ∧ t = b - a + (r - q) ∧ c t = ray (p a) k q := by
        intro t ht
        rcases Nat.lt_or_ge (b - a) t with h1 | h1
        · refine Or.inr ⟨r - (t - (b - a)), by omega, by omega, by omega, ?_⟩
          have := c2 (r - (t - (b - a))) (by omega)
          rwa [show b - a + (r - (r - (t - (b - a)))) = t by omega] at this
        · refine Or.inl ⟨a + t, by omega, by omega, by omega, ?_⟩
          have := c1 (a + t) (by omega) (by omega)
          rwa [show a + t - a = t by omega] at this
      intro s hs t ht hst
      rcases key s hs with ⟨i, h1, h2, h3, h4⟩ | ⟨i, h1, h2, h3, h4⟩ <;>
        rcases key t ht with ⟨j, g1, g2, g3, g4⟩ | ⟨j, g1, g2, g3, g4⟩ <;> rw [h4, g4] at hst
      · have := P.inj i (by omega) j (by omega) hst; omega
      · exact absurd hst (hfree j g1 g2 i (by omega))
      · exact absurd hst.symm (hfree i h1 h2 j (by omega))
      · have := ray_inj hst; omega
  have hb := hC.bd_region
  refine ⟨region c e' (b - a + r), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hC.far, ?_⟩
  · intro t h1 h2 j
    have h := hC.edges_on (t := t - a) (u := t - 1 - a) (by omega) (by omega)
      (by congr 1; omega) j
    rwa [← hb, c1 t (by omega) (by omega), e1 t (by omega) h2,
      e1 (t - 1) (by omega) (by omega)] at h
  · intro j
    have h := hC.edges_on (t := a - a) (u := b - a + r - 1) (by omega) (by omega)
      (by rw [show b - a + r - 1 + 1 = b - a + r by omega, hC.close, Nat.sub_self]) j
    rwa [← hb, c1 a le_rfl (by omega), e1 a le_rfl (by omega), e2 _ (by omega),
      add_three_three] at h
  · intro q h1 h2 j
    have h := hC.edges_on (t := b - a + (r - q)) (u := b - a + (r - q) - 1) (by omega) (by omega)
      (by congr 1; omega) j
    rwa [← hb, c2 q h2.le, e2 _ (by omega), e2 _ (by omega), add_three_three] at h
  · intro x h1 h2 j
    rw [hb]
    refine hC.edges_off (fun t ht => ?_) j
    rcases Nat.lt_or_ge (b - a) t with h3 | h3
    · have := c2 (r - (t - (b - a))) (by omega)
      rw [show b - a + (r - (r - (t - (b - a)))) = t by omega] at this
      rw [this]; exact h2 _ (by omega) (by omega)
    · have := c1 (a + t) (by omega) (by omega)
      rw [show a + t - a = t by omega] at this
      rw [this]; exact h1 _ (by omega) (by omega)
  · intro t h1 h2
    have h := hC.edges_self (t := t - a) (by omega)
    rwa [← hb, c1 t h1 h2.le, e1 t h1 h2] at h
  · have h := hC.edges_self (t := b - a + (r - 1)) (by omega)
    rw [← hb, c2 1 hpos, e2 _ (by omega), ray_one, bd_step] at h
    exact h
  · have h := hC.edges_self (t := b - a) (by omega)
    rwa [← hb, c1 b (by omega) le_rfl, e2 _ le_rfl] at h
  · intro x j h
    rw [hb] at h
    obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero h
    have ht := mem_range.mp ht
    have h' : x = c t ∧ j = e' t ∨ x = step (c t) (e' t) ∧ j = e' t + 3 := by
      by_contra hcon
      push Not at hcon
      refine h ?_
      simp only [same, dl]
      split_ifs with g1 g2 g3 g4 g5 <;> simp_all
    rcases Nat.lt_or_ge t (b - a) with h3 | h3
    · left
      refine ⟨a + t, by omega, by omega, ?_⟩
      have h4 := c1 (a + t) (by omega) (by omega)
      have h5 := e1 (a + t) (by omega) (by omega)
      rw [show a + t - a = t by omega] at h4 h5
      rwa [h4, h5] at h'
    · right
      have h4 := c2 (r - (t - (b - a))) (by omega)
      rw [show b - a + (r - (r - (t - (b - a)))) = t by omega] at h4
      refine ⟨r - (t - (b - a)) - 1, by omega, ?_⟩
      have h5 : ray (p a) k (r - (t - (b - a))) = step (ray (p a) k (r - (t - (b - a)) - 1)) k := by
        rw [← ray_succ]; congr 1; omega
      rw [h4, e2 t h3, add_three_three, h5, step_back] at h'
      exact h'.symm
  · intro g hg h t ht
    exact hC.mono hg (fun x j h1 h2 => h x j h1 (by rw [hb]; exact h2)) t ht

/-! ## The two sides of an edge -/

/-- Turn by sixty degrees, to the left or to the right. -/
def rt : Bool → Fin 6 → Fin 6
  | true, k => k + 1
  | false, k => k + 5

/-- The triangle on the left or on the right of the edge from `x` in direction `k`. -/
def sd : Bool → Pt → Fin 6 → ℤ × ℤ
  | true, x, k => tri x k
  | false, x, k => tri x (k + 5)

theorem sd_rt (s : Bool) (x : Pt) (k : Fin 6) : sd (!s) x (rt s k) = sd s x k := by
  cases s <;> simp only [sd, rt, Bool.not_true, Bool.not_false]
  congr 1; revert k; decide

/-- An edge off the boundary has the same value on both sides. -/
theorem sd_eq {f : ℤ × ℤ → ZMod 2} {x : Pt} {k : Fin 6} (h : bd f x k = 0) (s : Bool) :
    f (sd s x k) = f (tri x k) := by
  have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  cases s
  · exact h2 _ _ h
  · rfl

theorem sd_step (s : Bool) (x : Pt) (k : Fin 6) :
    sd s (step x k) (rt s (rt s k)) = sd s x k := by
  cases s <;> fin_cases k <;> simp [sd, rt, tri, step, dx, dy] <;> omega

theorem sd_apex (s : Bool) (x : Pt) (k : Fin 6) :
    sd (!s) (step x (rt s k)) k = sd s (step x k) (rt s k) := by
  cases s <;> fin_cases k <;> simp [sd, rt, tri, step, dx, dy] <;> omega

theorem sd_last (s : Bool) (x : Pt) (k : Fin 6) :
    sd (!s) (step x (rt s k)) (rt (!s) k) = sd s x k := by
  cases s <;> fin_cases k <;> simp [sd, rt, tri, step, dx, dy] <;> omega

/-! ## The first vertex of the path on a ray -/

/-- A ray from a vertex of the path that meets the path again gives a short-cut, unless it starts along
the path. -/
theorem shortCut_of_ray {p : ℕ → Pt} {e : ℕ → Fin 6} {n c : ℕ} {ψ : Fin 6} (P : IsPath p e n)
    (hc : c ≤ n) (hnext : c < n → e c ≠ ψ) (hprev : 0 < c → e (c - 1) + 3 ≠ ψ)
    (hit : ∃ q, 0 < q ∧ ∃ t ≤ n, p t = ray (p c) ψ q) :
    ∃ r c', 0 < r ∧ c' ≤ n ∧ p c' = ray (p c) ψ r ∧
      (∀ q, 0 < q → q < r → ∀ t ≤ n, p t ≠ ray (p c) ψ q) ∧
      (c + 2 ≤ c' ∧ ShortCut p n c c' ψ r ∨ c' + 2 ≤ c ∧ ShortCut p n c' c (ψ + 3) r) := by
  classical
  obtain ⟨hr, c', hc', hz⟩ := Nat.find_spec hit
  have hmin : ∀ q, 0 < q → q < Nat.find hit → ∀ t ≤ n, p t ≠ ray (p c) ψ q :=
    fun q h1 h2 t h3 h4 => Nat.find_min hit h2 ⟨h1, t, h3, h4⟩
  generalize Nat.find hit = r at *
  refine ⟨r, c', hr, hc', hz, hmin, ?_⟩
  have h1 : c' ≠ c := by rintro rfl; exact ray_ne hr hz.symm
  have h2 : c' ≠ c + 1 := by
    rintro rfl
    rw [P.next c (by omega), ← ray_one] at hz
    exact hnext (by omega) (ray_dir hz (by omega))
  have h3 : c' + 1 ≠ c := by
    rintro rfl
    have h4 := P.next c' (by omega)
    rw [← step_eq_iff.mp h4.symm, ← ray_one] at hz
    exact hprev (by omega) (ray_dir hz (by omega))
  rcases Nat.lt_or_ge c c' with h | h
  · exact Or.inl ⟨by omega, by omega, hc', hr, hz, hmin⟩
  · refine Or.inr ⟨by omega, by omega, hc, hr, ?_, fun q g1 g2 t g3 => ?_⟩
    · rw [hz, ray_back le_rfl, Nat.sub_self, ray_zero]
    · rw [hz, ray_back g2.le]; exact hmin _ (by omega) (by omega) t g3

/-- The outcome of a descent: a short-cut whose region is strictly smaller. -/
def Smaller (p : ℕ → Pt) (e : ℕ → Fin 6) (n : ℕ) (f : ℤ × ℤ → ZMod 2) : Prop :=
  ∃ a b k r g, ShortCut p n a b k r ∧ Fills p e a b k r g ∧ (∀ t, f t = 0 → g t = 0) ∧
    ∃ c ≤ n, ∃ j, f (tri (p c) j) = 1 ∧ g (tri (p c) j) = 0

/-- **The descent.**  A ray that enters the region of a short-cut from a vertex `p c` of its boundary,
and does not meet the short-cut itself, gives a short-cut with a smaller region. -/
theorem descend {p : ℕ → Pt} {e : ℕ → Fin 6} {n a b r c : ℕ} {k ψ : Fin 6} {f : ℤ × ℤ → ZMod 2}
    (P : IsPath p e n) (S : ShortCut p n a b k r) (F : Fills p e a b k r f) (hac : a ≤ c)
    (hcb : c ≤ b) (hoff : bd f (p c) ψ = 0) (hin : f (tri (p c) ψ) = 1)
    (hray : ∀ q, 0 < q → ∀ j, 0 < j → j < r → ray (p c) ψ q ≠ ray (p a) k j)
    (hnext : c < n → e c ≠ ψ) (hprev : 0 < c → e (c - 1) + 3 ≠ ψ) : Smaller p e n f := by
  have hbn := S.le
  -- as long as the ray does not meet the path, it stays inside
  have hstay : ∀ q, (∀ i, 0 < i → i ≤ q → ∀ t ≤ n, p t ≠ ray (p c) ψ i) →
      ∀ j, 0 < q → f (tri (ray (p c) ψ q) j) = 1 := by
    intro q
    induction q with
    | zero => intro _ _ h; omega
    | succ q ih =>
        intro h j _
        have h1 : f (tri (ray (p c) ψ q) ψ) = 1 := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · rw [ray_zero]; exact hin
          · exact ih (fun i h1 h2 => h i h1 (by omega)) ψ hq
        rw [← (tri_step _ _).2, ← ray_succ] at h1
        rw [← h1]
        exact around (F.off _ (fun t _ g2 g3 => h (q + 1) (by omega) le_rfl t (by omega) g3.symm)
          (hray (q + 1) (by omega))) _ _
  have hit : ∃ q, 0 < q ∧ ∃ t ≤ n, p t = ray (p c) ψ q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := F.far
    obtain ⟨q, hq⟩ := ray_far (p c) ψ N
    have h0 := hN _ hq
    rcases Nat.eq_zero_or_pos q with rfl | h1
    · rw [ray_zero, hin] at h0; exact absurd h0 (by decide)
    · rw [hstay q (fun i h2 _ => hcon i h2) ψ h1] at h0; exact absurd h0 (by decide)
  obtain ⟨r', c', hr, hc', hz, hmin, hS⟩ := shortCut_of_ray P (by omega) hnext hprev hit
  -- the edges of the ray lie inside
  have hrayin : ∀ q < r', f (tri (ray (p c) ψ q) ψ) = 1 := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | h1
    · rw [ray_zero]; exact hin
    · exact hstay q (fun i h2 h3 => hmin i h2 (by omega)) ψ h1
  have hzin : f (tri (p c') (ψ + 2)) = 1 := by
    have h1 := hrayin (r' - 1) (by omega)
    rwa [← (tri_step _ _).2, ← ray_succ, show r' - 1 + 1 = r' by omega, ← hz] at h1
  -- the vertices of the path outside the short-cut are off the polygon
  have hpoff : ∀ t ≤ n, (t < a ∨ b < t) → ∀ j, bd f (p t) j = 0 := by
    intro t h1 h2
    refine F.off _ (fun s h3 h4 h5 => ?_) (fun q h3 h4 => S.free q h3 h4 t h1)
    have := P.inj t h1 s (by omega) h5
    omega
  have hafter : ∀ i t, b < t → t + i = c' → ∀ j, f (tri (p t) j) = 1 := by
    intro i
    induction i with
    | zero =>
        intro t h1 h2 j
        obtain rfl : t = c' := by omega
        rw [← hzin]; exact around (hpoff _ hc' (Or.inr h1)) _ _
    | succ i ih =>
        intro t h1 h2 j
        have h3 := ih (t + 1) (by omega) (by omega) (e t + 2)
        rw [P.next t (by omega), (tri_step _ _).2] at h3
        rw [← h3]; exact around (hpoff _ (by omega) (Or.inr h1)) _ _
  have hbefore : ∀ i, c' + i < a → ∀ j, f (tri (p (c' + i)) j) = 1 := by
    intro i
    induction i with
    | zero =>
        intro h1 j
        rw [← hzin]; exact around (hpoff _ hc' (Or.inl h1)) _ _
    | succ i ih =>
        intro h1 j
        have h3 := ih (by omega) (e (c' + i))
        rw [← (tri_step _ _).2, ← P.next _ (by omega)] at h3
        rw [← h3]; exact around (hpoff _ (by omega) (Or.inl h1)) _ _
  have hpath : ∀ t < n, (c ≤ t ∧ t < c' ∨ c' ≤ t ∧ t < c) → bd f (p t) (e t) = 0 →
      f (tri (p t) (e t)) = 1 := by
    intro t h1 h2 h3
    rcases Nat.lt_or_ge t a with h4 | h4
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show c' ≤ t by omega)
      exact hbefore i h4 _
    · rcases Nat.lt_or_ge t b with h5 | h5
      · rw [F.path_on t h4 h5] at h3; exact absurd h3 (by decide)
      · have h6 := hafter (c' - (t + 1)) (t + 1) (by omega) (by omega) (e t + 2)
        rwa [P.next t h1, (tri_step _ _).2] at h6
  -- an edge read backwards
  have hflip : ∀ x j, bd f (step x j) (j + 3) = 0 → (bd f x j = 0 → f (tri x j) = 1) →
      f (tri (step x j) (j + 3)) = 1 := by
    intro x j h1 h2
    rw [bd_step] at h1
    rw [(tri_step _ _).1, ← h2 h1]
    exact sd_eq h1 false
  have h01 : ∀ x y : ZMod 2, x + y = 1 → x = 0 ∨ y = 0 := by decide
  have finish : ∀ a' b' k' g, ShortCut p n a' b' k' r' → Fills p e a' b' k' r' g →
      (∀ x j, bd g x j ≠ 0 → bd f x j = 0 → f (tri x j) = 1) → bd g (p c) ψ = 1 →
      Smaller p e n f := by
    intro a' b' k' g S' G h1 h2
    refine ⟨a', b', k', r', g, S', G, F.mono g G.far h1, c, by omega, ?_⟩
    rcases h01 _ _ h2 with h3 | h3
    · exact ⟨ψ, hin, h3⟩
    · exact ⟨ψ + 5, by rw [← hin]; exact sd_eq hoff false, h3⟩
  rcases hS with ⟨h1, S'⟩ | ⟨h1, S'⟩
  · obtain ⟨g, G⟩ := exists_fills P S'
    refine finish _ _ _ g S' G (fun x j h2 h3 => ?_) G.seg_first
    rcases G.cases x j h2 with ⟨t, g1, g2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨q, g1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hpath t (by omega) (Or.inl ⟨g1, g2⟩) h3
    · exact hflip _ _ h3 (hpath t (by omega) (Or.inl ⟨g1, g2⟩))
    · exact hrayin q g1
    · exact hflip _ _ h3 fun _ => hrayin q g1
  · obtain ⟨g, G⟩ := exists_fills P S'
    have hrev : ∀ q, q < r' → ray (p c') (ψ + 3) q = step (ray (p c) ψ (r' - q - 1)) ψ := by
      intro q hq
      rw [hz, ray_back hq.le, ← ray_succ]; congr 1; omega
    refine finish _ _ _ g S' G (fun x j h2 h3 => ?_) (by
      have := G.seg_last; rwa [add_three_three] at this)
    rcases G.cases x j h2 with ⟨t, g1, g2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨q, g1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hpath t (by omega) (Or.inr ⟨g1, g2⟩) h3
    · exact hflip _ _ h3 (hpath t (by omega) (Or.inr ⟨g1, g2⟩))
    · rw [hrev q g1] at h3 ⊢
      exact hflip _ _ h3 fun _ => hrayin _ (by omega)
    · rw [hrev q g1, step_back, add_three_three]
      exact hrayin _ (by omega)

/-! ## A short-cut is a bump, or there is a smaller one -/

/-- The path has no sharp turn. -/
def Smooth (e : ℕ → Fin 6) (n : ℕ) : Prop := ∀ t, t + 1 < n → e (t + 1) ≠ e t + 2 ∧ e (t + 1) ≠ e t + 4

theorem directions : ∀ (s : Bool) (k : Fin 6), rt s k ≠ k ∧ rt s (rt s k) ≠ k ∧
    rt s (rt s k) ≠ rt s k ∧ rt s k ≠ k + 3 ∧ rt s (rt s k) ≠ k + 3 ∧ rt s k + 3 ≠ k ∧
    rt (!s) k ≠ rt s k + 3 ∧ rt (!s) k ≠ k + 3 := by decide

theorem sharp : ∀ (s : Bool) (k i : Fin 6), i + 3 = rt s k →
    ¬(rt s (rt s k) ≠ i + 2 ∧ rt s (rt s k) ≠ i + 4) := by decide

theorem add_three_ne : ∀ k : Fin 6, k + 3 ≠ k := by decide

theorem bump_or_smaller {p : ℕ → Pt} {e : ℕ → Fin 6} {n a b r : ℕ} {k : Fin 6}
    {f : ℤ × ℤ → ZMod 2} (P : IsPath p e n) (hsm : Smooth e n) (S : ShortCut p n a b k r)
    (F : Fills p e a b k r f) : b = a + r + 1 ∨ Smaller p e n f := by
  have hbn := S.le
  have hab := S.lt
  have hrpos := S.pos
  -- the side on which the region lies
  obtain ⟨s, hs⟩ : ∃ s, f (sd s (p a) k) = 1 := by
    have h01 : ∀ x y : ZMod 2, x + y = 1 → x = 1 ∨ y = 1 := by decide
    rcases h01 _ _ F.seg_first with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := directions s k
  by_cases hD : Smaller p e n f
  · exact Or.inr hD
  left
  -- the path does not start along the short-cut
  have hek : e a ≠ k := by
    intro h
    have h1 := P.next a (by omega)
    rw [h, ← ray_one] at h1
    rcases Nat.lt_or_ge 1 r with h2 | h2
    · exact S.free 1 (by omega) h2 _ (by omega) h1
    · have h3 := S.last
      rw [show r = 1 by omega, ← h1] at h3
      have := P.inj _ (by omega) _ (by omega) h3
      omega
  -- it starts at an angle of sixty degrees with the short-cut
  have hstart : e a = rt s k := by
    by_contra hne
    have h1 : bd f (p a) (rt s k) = 0 := by
      rw [F.first]; simp [dl, n1, Ne.symm hne]
    have h2 : f (tri (p a) (rt s k)) = 1 := by rw [← sd_eq h1 (!s), sd_rt, hs]
    have hr : ∀ ψ, ψ ≠ k → ∀ q, 0 < q → ∀ j, 0 < j → j < r → ray (p a) ψ q ≠ ray (p a) k j :=
      fun ψ hψ q hq j _ _ h => hψ (ray_dir h hq)
    by_cases hp : 0 < a ∧ e (a - 1) + 3 = rt s k
    · obtain ⟨hp, hp'⟩ := hp
      have h3 := hsm (a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega] at h3
      have h4 : e a ≠ rt s (rt s k) := by
        intro h
        rw [h] at h3
        exact sharp s k _ hp' h3
      have h5 : bd f (p a) (rt s (rt s k)) = 0 := by
        rw [F.first]; simp [dl, n2, Ne.symm h4]
      refine hD (descend P S F le_rfl (by omega) h5 ?_ (hr _ n2) (fun _ => h4) fun _ => ?_)
      · rw [← sd_eq h5 (!s), sd_rt, sd_eq h1, h2]
      · rw [hp']; exact n3.symm
    · exact hD (descend P S F le_rfl (by omega) h1 h2 (hr _ n1) (fun _ => hne)
        fun h3 h4 => hp ⟨h3, h4⟩)
  -- the triangles that stand on the short-cut are inside
  have hbase : ∀ i < r, f (sd s (ray (p a) k i) k) = 1 ∧
      (0 < i → f (sd s (ray (p a) k i) (rt s k)) = 1) := by
    intro i
    induction i with
    | zero => intro _; rw [ray_zero]; exact ⟨hs, fun h => absurd h (by omega)⟩
    | succ i ih =>
        intro hi
        have h1 := (ih (by omega)).1
        have h2 := F.seg (i + 1) (by omega) hi
        have h3 : bd f (ray (p a) k (i + 1)) (rt s (rt s k)) = 0 := by rw [h2]; simp [dl, n2, n5]
        have h4 : bd f (ray (p a) k (i + 1)) (rt s k) = 0 := by rw [h2]; simp [dl, n1, n4]
        rw [← sd_step, ← ray_succ, sd_eq h3, ← sd_eq h3 (!s), sd_rt] at h1
        refine ⟨?_, fun _ => h1⟩
        rw [← sd_rt, sd_eq h4, ← sd_eq h4 s, h1]
  -- the path runs parallel to the short-cut
  have hrun : ∀ i < r, a + 1 + i < b ∧ p (a + 1 + i) = step (ray (p a) k i) (rt s k) ∧
      (e (a + i) = rt s k ∨ e (a + i) = k) := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨by omega, by rw [ray_zero, ← hstart]; exact P.next a (by omega), Or.inl hstart⟩
    | succ i ih =>
        intro hi
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        have hcomm : ∀ x : Pt, step (step x (rt s k)) k = step (step x k) (rt s k) := by
          intro x; simp only [step, Prod.mk.injEq]; constructor <;> ring
        have h4 : e (a + 1 + i) = k := by
          by_contra hne
          have h5 : e (a + 1 + i - 1) + 3 ≠ k := by
            rw [show a + 1 + i - 1 = a + i by omega]
            rcases h3 with h3 | h3 <;> rw [h3]
            · exact n6
            · exact add_three_ne k
          have h6 : bd f (p (a + 1 + i)) k = 0 := by
            rw [F.path _ (by omega) h1, dl, dl, if_neg (Ne.symm hne), if_neg (Ne.symm h5), add_zero]
          refine hD (descend P S F (by omega) h1.le h6 ?_ ?_ (fun _ => hne) fun _ => h5)
          · rw [← sd_eq h6 (!s), h2, sd_apex, ← ray_succ]
            exact (hbase (i + 1) hi).2 (by omega)
          · intro q _ j _ _ h
            rw [h2] at h
            clear * - h
            revert h
            cases s <;> fin_cases k <;> simp [ray, step, rt, dx, dy] <;> omega
        have h7 : p (a + 1 + (i + 1)) = step (ray (p a) k (i + 1)) (rt s k) := by
          rw [show a + 1 + (i + 1) = a + 1 + i + 1 by omega, P.next _ (by omega), h4, h2, hcomm,
            ← ray_succ]
        refine ⟨?_, h7, Or.inr (by rw [← h4]; congr 1; omega)⟩
        by_contra h8
        rw [show a + 1 + (i + 1) = b by omega, S.last] at h7
        clear * - h7
        revert h7
        cases s <;> fin_cases k <;> simp [ray, step, rt, dx, dy] <;> omega
  -- and comes down at its end
  obtain ⟨h1, h2, h3⟩ := hrun (r - 1) (by omega)
  have hdown : ∀ x : Pt, step (step x (rt s k)) (rt (!s) k) = step x k := by
    intro x
    cases s <;> fin_cases k <;> simp [step, rt, dx, dy]
  have h4 : e (a + 1 + (r - 1)) = rt (!s) k := by
    by_contra hne
    have h5 : e (a + 1 + (r - 1) - 1) + 3 ≠ rt (!s) k := by
      rw [show a + 1 + (r - 1) - 1 = a + (r - 1) by omega]
      rcases h3 with h3 | h3 <;> rw [h3]
      · exact n7.symm
      · exact n8.symm
    have h6 : bd f (p (a + 1 + (r - 1))) (rt (!s) k) = 0 := by
      rw [F.path _ (by omega) h1, dl, dl, if_neg (Ne.symm hne), if_neg (Ne.symm h5), add_zero]
    refine hD (descend P S F (by omega) h1.le h6 ?_ ?_ (fun _ => hne) fun _ => h5)
    · rw [← sd_eq h6 (!s), h2, sd_last]
      exact (hbase (r - 1) (by omega)).1
    · intro q hq j _ hj h
      rw [h2] at h
      clear * - h hq hj
      revert h
      cases s <;> fin_cases k <;> simp [ray, step, rt, dx, dy] <;> omega
  have h5 : p (a + 1 + (r - 1) + 1) = p b := by
    rw [P.next _ (by omega), h4, h2, hdown, ← ray_succ, show r - 1 + 1 = r by omega, S.last]
  have := P.inj _ (by omega) _ (by omega) h5
  omega

/-- **A path with a short-cut has a bump**: a short-cut that saves exactly one edge. -/
theorem exists_bump {p : ℕ → Pt} {e : ℕ → Fin 6} {n a b r : ℕ} {k : Fin 6} (P : IsPath p e n)
    (hsm : Smooth e n) (S : ShortCut p n a b k r) :
    ∃ a b k r, ShortCut p n a b k r ∧ b = a + r + 1 := by
  classical
  -- the triangles at the vertices of the path
  let B : Finset (ℤ × ℤ) := (range (n + 1) ×ˢ (univ : Finset (Fin 6))).image fun x => tri (p x.1) x.2
  have key : ∀ N a b k r f, ShortCut p n a b k r → Fills p e a b k r f →
      (B.filter fun t => f t ≠ 0).card = N → ∃ a b k r, ShortCut p n a b k r ∧ b = a + r + 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        intro a b k r f S F hN
        rcases bump_or_smaller P hsm S F with h | ⟨a', b', k', r', g, S', G, h1, c, h2, j, h3, h4⟩
        · exact ⟨a, b, k, r, S, h⟩
        · refine ih _ ?_ a' b' k' r' g S' G rfl
          rw [← hN]
          refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨tri (p c) j, ?_, ?_⟩)
          · intro t ht
            rw [mem_filter] at ht ⊢
            exact ⟨ht.1, fun h => ht.2 (h1 t h)⟩
          · refine mem_filter.mpr ⟨mem_image.mpr ⟨(c, j), ?_, rfl⟩, by rw [h3]; decide⟩
            exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩
          · intro h; exact (mem_filter.mp h).2 h4
  obtain ⟨f, F⟩ := exists_fills P S
  exact key _ a b k r f S F rfl

end BrualdiInterchange.Panconnected.Lattice
