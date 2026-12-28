/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.ShortCut

/-! # A path in the lattice that is not shortest can be shortened by one

A path without sharp turns and without short-cuts uses at most two neighboring directions, so it is
shortest (`exists_shortCut`).  With `exists_bump` this gives `shorten`, and `all_lengths`. -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected.Lattice

/-- The distance of two points of the lattice. -/
def hexDist (x y : Pt) : ℤ :=
  max (max |y.1 - x.1| |y.2 - x.2|) |y.1 - x.1 + (y.2 - x.2)|

/-! ## Two neighboring directions -/

/-- The linear form that is one on the directions `k` and `k + 1`. -/
def form (k : Fin 6) (x : Pt) : ℤ :=
  (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) k * x.1 + (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) k * x.2

theorem form_step (k j : Fin 6) (h : j = k ∨ j = k + 1) (x : Pt) :
    form k (step x j) = form k x + 1 := by
  rcases h with rfl | rfl
  · fin_cases j <;> simp [form, step, dx, dy] <;> omega
  · fin_cases k <;> simp [form, step, dx, dy] <;> omega

theorem form_le (k : Fin 6) (x y : Pt) : form k y - form k x ≤ hexDist x y := by
  have h1 := le_abs_self (y.1 - x.1)
  have h2 := le_abs_self (y.2 - x.2)
  have h3 := le_abs_self (y.1 - x.1 + (y.2 - x.2))
  have h4 := neg_abs_le (y.1 - x.1)
  have h5 := neg_abs_le (y.2 - x.2)
  have h6 := neg_abs_le (y.1 - x.1 + (y.2 - x.2))
  simp only [hexDist, le_max_iff]
  fin_cases k <;> simp [form] <;> omega

/-- A path that uses only two neighboring directions is shortest. -/
theorem le_hexDist {p : ℕ → Pt} {e : ℕ → Fin 6} {n : ℕ} (hp : ∀ t < n, p (t + 1) = step (p t) (e t))
    {k : Fin 6} (he : ∀ t < n, e t = k ∨ e t = k + 1) : (n : ℤ) ≤ hexDist (p 0) (p n) := by
  have key : ∀ t ≤ n, form k (p t) = form k (p 0) + t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        rw [hp t (by omega), form_step k _ (he t (by omega)), ih (by omega)]
        push_cast; ring
  have := form_le k (p 0) (p n)
  rw [key n le_rfl] at this
  omega

/-! ## A path without short-cuts is shortest -/

theorem step_step (x : Pt) : ∀ k d : Fin 6, (d = 1 ∨ d = 5) →
    ∀ i, step (ray (step x (k - d)) k i) (k + d) = ray x k (i + 1) := by
  intro k d hd i
  rcases hd with rfl | rfl <;> fin_cases k <;> simp [ray, step, dx, dy] <;> omega

/-- Two turns to the same side with a straight part between them give a short-cut. -/
theorem shortCut_of_turns {p : ℕ → Pt} {e : ℕ → Fin 6} {n s t : ℕ} {d : Fin 6} (P : IsPath p e n)
    (hsm : Smooth e n) (hd : d = 1 ∨ d = 5) (hst : s < t) (ht : t + 1 < n)
    (h1 : e s + d = e t) (h2 : ∀ i, s < i → i ≤ t → e i = e t) (h3 : e (t + 1) = e t + d) :
    ∃ a b k r, ShortCut p n a b k r := by
  have hrow : ∀ i, s + 1 + i ≤ t + 1 → p (s + 1 + i) = ray (step (p s) (e s)) (e t) i := by
    intro i
    induction i with
    | zero => intro _; rw [ray_zero]; exact P.next s (by omega)
    | succ i ih =>
        intro hi
        rw [show s + 1 + (i + 1) = s + 1 + i + 1 by omega, P.next _ (by omega), ih (by omega),
          h2 (s + 1 + i) (by omega) (by omega), ray_succ]
  have hes : e s = e t - d := eq_sub_of_add_eq h1
  have hend : p (t + 2) = ray (p s) (e t) (t - s + 1) := by
    have h4 := hrow (t - s) (by omega)
    rw [show s + 1 + (t - s) = t + 1 by omega] at h4
    rw [show t + 2 = t + 1 + 1 by omega, P.next _ (by omega), h4, h3, hes, step_step _ _ _ hd]
  have hne : ∀ d k : Fin 6, (d = 1 ∨ d = 5) → k - d ≠ k := by decide
  have hback : ∀ d k i : Fin 6, (d = 1 ∨ d = 5) → i + 3 = k → k - d = i + 2 ∨ k - d = i + 4 := by
    decide
  obtain ⟨r, c, -, -, -, -, h | h⟩ := shortCut_of_ray (ψ := e t) P (show s ≤ n by omega)
    (fun _ => by rw [hes]; exact hne _ _ hd)
    (fun h0 h' => by
      have h5 := hsm (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, hes] at h5
      rcases hback _ _ _ hd h' with h6 | h6
      · exact h5.1 h6
      · exact h5.2 h6)
    ⟨t - s + 1, by omega, t + 2, by omega, hend⟩
  · exact ⟨_, _, _, _, h.2⟩
  · exact ⟨_, _, _, _, h.2⟩

/-- **Lemma 1.** A path without sharp turns that is not shortest has a short-cut. -/
theorem exists_shortCut {p : ℕ → Pt} {e : ℕ → Fin 6} {n : ℕ} (P : IsPath p e n)
    (hsm : Smooth e n) (hn : hexDist (p 0) (p n) < n) : ∃ a b k r, ShortCut p n a b k r := by
  by_contra hno
  -- up to any time the path uses one direction, or two neighboring ones and the last turn was
  -- from the first of them to the second
  have key : ∀ t < n, (∀ s ≤ t, e s = e t) ∨ ∃ d : Fin 6, (d = 1 ∨ d = 5) ∧ ∃ s < t,
      e s + d = e t ∧ (∀ i, s < i → i ≤ t → e i = e t) ∧ ∀ i ≤ t, e i = e t ∨ e i + d = e t := by
    intro t
    induction t with
    | zero => intro _; left; intro s hs; rw [show s = 0 by omega]
    | succ t ih =>
        intro ht
        have h3 : e (t + 1) ≠ e t + 3 := by
          intro h
          have h4 := P.next (t + 1) ht
          rw [h, P.next t (by omega), step_back] at h4
          have := P.inj _ (by omega) _ (by omega) h4
          omega
        have hturn : ∀ i j : Fin 6, j ≠ i + 2 ∧ j ≠ i + 4 → j ≠ i + 3 →
            j = i ∨ ∃ d : Fin 6, (d = 1 ∨ d = 5) ∧ j = i + d := by decide
        rcases hturn _ _ (hsm t ht) h3 with h4 | ⟨d, hd, h4⟩
        · rw [h4]
          rcases ih (by omega) with h5 | ⟨d, hd, s, hs, h5, h6, h7⟩
          · left; intro s hs
            rcases Nat.lt_or_ge t s with h | h
            · rw [show s = t + 1 by omega, h4]
            · exact h5 s h
          · right
            refine ⟨d, hd, s, by omega, h5, fun i h8 h9 => ?_, fun i h9 => ?_⟩
            · rcases Nat.lt_or_ge t i with h | h
              · rw [show i = t + 1 by omega, h4]
              · exact h6 i h8 h
            · rcases Nat.lt_or_ge t i with h | h
              · left; rw [show i = t + 1 by omega, h4]
              · exact h7 i h
        · right
          refine ⟨d, hd, t, by omega, h4.symm, fun i h8 h9 => by rw [show i = t + 1 by omega],
            fun i h9 => ?_⟩
          rcases Nat.lt_or_ge t i with h | h
          · left; rw [show i = t + 1 by omega]
          · rcases ih (by omega) with h5 | ⟨d', hd', s, hs, h5, h6, h7⟩
            · right; rw [h5 i h, h4]
            · have hdd : d' ≠ d := by
                rintro rfl
                exact hno (shortCut_of_turns P hsm hd' hs ht h5 h6 h4)
              rcases h7 i h with h8 | h8
              · right; rw [h8, h4]
              · left
                have : ∀ d d' x : Fin 6, (d = 1 ∨ d = 5) → (d' = 1 ∨ d' = 5) → d' ≠ d →
                    x = x + d' + d := by decide
                rw [h4, ← h8]; exact this _ _ _ hd hd' hdd
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [hexDist] at hn
    · exact h
  have htwo : ∃ k, ∀ t < n, e t = k ∨ e t = k + 1 := by
    rcases key (n - 1) (by omega) with h | ⟨d, hd, s, hs, h5, h6, h7⟩
    · exact ⟨e (n - 1), fun t ht => Or.inl (h t (by omega))⟩
    · have h1 : ∀ x y : Fin 6, x = y ∨ x + 1 = y → x = y + 5 ∨ x = y + 5 + 1 := by decide
      have h2 : ∀ x y : Fin 6, x = y ∨ x + 5 = y → x = y ∨ x = y + 1 := by decide
      rcases hd with rfl | rfl
      · exact ⟨e (n - 1) + 5, fun t ht => h1 _ _ (h7 t (by omega))⟩
      · exact ⟨e (n - 1), fun t ht => h2 _ _ (h7 t (by omega))⟩
  obtain ⟨k, hk⟩ := htwo
  have := le_hexDist P.next hk
  omega

/-! ## Shortening by one -/

/-- There is a path with `n` edges from `u` to `v` inside `K`. -/
def Linked (K : Pt → Prop) (u v : Pt) (n : ℕ) : Prop :=
  ∃ p e, IsPath p e n ∧ p 0 = u ∧ p n = v ∧ ∀ t ≤ n, K (p t)

/-- A set that contains the lattice segment between any two of its points on a lattice line. -/
def Convex (K : Pt → Prop) : Prop := ∀ x k r, K x → K (ray x k r) → ∀ q ≤ r, K (ray x k q)

/-- Replace a bump by its base. -/
theorem linked_of_bump {K : Pt → Prop} (hK : Convex K) {p : ℕ → Pt} {e : ℕ → Fin 6} {n a r : ℕ}
    {k : Fin 6} (P : IsPath p e (n + 1)) (S : ShortCut p (n + 1) a (a + r + 1) k r)
    (hp : ∀ t ≤ n + 1, K (p t)) : Linked K (p 0) (p (n + 1)) n := by
  have hr := S.pos
  have hle := S.le
  let p' : ℕ → Pt := fun t =>
    if t ≤ a then p t else if t < a + r then ray (p a) k (t - a) else p (t + 1)
  let e' : ℕ → Fin 6 := fun t => if t < a then e t else if t < a + r then k else e (t + 1)
  have h1 : ∀ t ≤ a, p' t = p t := fun t h => if_pos h
  have h2 : ∀ q ≤ r, p' (a + q) = ray (p a) k q := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | h
    · rw [ray_zero]; exact h1 _ le_rfl
    · rcases Nat.lt_or_ge q r with h' | h'
      · simp only [p']; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      · obtain rfl : q = r := by omega
        simp only [p']; rw [if_neg (by omega), if_neg (by omega)]; exact S.last
  have h3 : ∀ t, a + r ≤ t → p' t = p (t + 1) := fun t h => by
    simp only [p']; rw [if_neg (by omega), if_neg (by omega)]
  have cls : ∀ t ≤ n, (t ≤ a ∧ p' t = p t) ∨ (∃ q, 0 < q ∧ q < r ∧ t = a + q ∧
      p' t = ray (p a) k q) ∨ (a + r ≤ t ∧ p' t = p (t + 1)) := by
    intro t _
    rcases Nat.lt_or_ge a t with g | g
    · rcases Nat.lt_or_ge t (a + r) with g' | g'
      · refine Or.inr (Or.inl ⟨t - a, by omega, by omega, by omega, ?_⟩)
        rw [← h2 (t - a) (by omega)]; congr 1; omega
      · exact Or.inr (Or.inr ⟨g', h3 t g'⟩)
    · exact Or.inl ⟨g, h1 t g⟩
  refine ⟨p', e', ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩, h1 0 (by omega), h3 n (by omega),
    fun t ht => ?_⟩
  · rcases Nat.lt_or_ge t a with g | g
    · rw [h1 _ (by omega), h1 _ (by omega), show e' t = e t from if_pos g]
      exact P.next t (by omega)
    · rcases Nat.lt_or_ge t (a + r) with g' | g'
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le g
        rw [show a + q + 1 = a + (q + 1) by omega, h2 _ (by omega), h2 _ (by omega),
          show e' (a + q) = k by simp only [e']; rw [if_neg (by omega), if_pos g'], ray_succ]
      · rw [h3 _ (by omega), h3 _ g',
          show e' t = e (t + 1) by simp only [e']; rw [if_neg (by omega), if_neg (by omega)]]
        exact P.next (t + 1) (by omega)
  · rcases cls s hs with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩ | ⟨g1, g2⟩ <;>
      rcases cls t ht with ⟨f1, f2⟩ | ⟨j, f1, f2, f3, f4⟩ | ⟨f1, f2⟩
    · rw [g2, f2] at hst; exact P.inj _ (by omega) _ (by omega) hst
    · rw [g2, f4] at hst; exact absurd hst (S.free j f1 f2 _ (by omega))
    · rw [g2, f2] at hst; have := P.inj _ (by omega) _ (by omega) hst; omega
    · rw [g4, f2] at hst; exact absurd hst.symm (S.free i g1 g2 _ (by omega))
    · rw [g4, f4] at hst; have := ray_inj hst; omega
    · rw [g4, f2] at hst; exact absurd hst.symm (S.free i g1 g2 _ (by omega))
    · rw [g2, f2] at hst; have := P.inj _ (by omega) _ (by omega) hst; omega
    · rw [g2, f4] at hst; exact absurd hst (S.free j f1 f2 _ (by omega))
    · rw [g2, f2] at hst; have := P.inj _ (by omega) _ (by omega) hst; omega
  · rcases cls t ht with ⟨g1, g2⟩ | ⟨q, g1, g2, g3, g4⟩ | ⟨g1, g2⟩
    · rw [g2]; exact hp _ (by omega)
    · rw [g4]
      exact hK _ _ r (hp a (by omega)) (by rw [← S.last]; exact hp _ hle) q g2.le
    · rw [g2]; exact hp _ (by omega)

/-- **A path that is not shortest can be shortened by one.** -/
theorem shorten {K : Pt → Prop} (hK : Convex K) {u v : Pt} {n : ℕ} (h : Linked K u v (n + 1))
    (hn : hexDist u v ≤ n) : Linked K u v n := by
  obtain ⟨p, e, P, rfl, rfl, hp⟩ := h
  by_cases hsm : Smooth e (n + 1)
  · obtain ⟨a, b, k, r, S⟩ := exists_shortCut P hsm (by push_cast; omega)
    obtain ⟨a, b, k, r, S, rfl⟩ := exists_bump P hsm S
    exact linked_of_bump hK P S hp
  · -- a sharp turn is a bump of height one and width one
    simp only [Smooth, not_forall] at hsm
    obtain ⟨t, ht, h⟩ := hsm
    have h1 : ∃ k, p (t + 2) = ray (p t) k 1 := by
      have h2 := P.next (t + 1) ht
      rw [P.next t (by omega)] at h2
      have h3 : ∀ i j : Fin 6, ¬(j ≠ i + 2 ∧ j ≠ i + 4) → j = i + 2 ∨ j = i + 4 := by decide
      rcases h3 _ _ h with h4 | h4
      · refine ⟨e t + 1, ?_⟩
        rw [show t + 2 = t + 1 + 1 by omega, h2, h4]
        generalize e t = i
        fin_cases i <;> simp [step, ray, dx, dy]
      · refine ⟨e t + 5, ?_⟩
        rw [show t + 2 = t + 1 + 1 by omega, h2, h4]
        generalize e t = i
        fin_cases i <;> simp [step, ray, dx, dy]
    obtain ⟨k, hk⟩ := h1
    exact linked_of_bump (r := 1) hK P
      ⟨by omega, by omega, le_rfl, hk, fun q h1 h2 => absurd h2 (by omega)⟩ hp

/-- All lengths between the distance and the length of a given path. -/
theorem all_lengths {K : Pt → Prop} (hK : Convex K) {u v : Pt} {n : ℕ} (h : Linked K u v n) :
    ∀ m ≤ n, hexDist u v ≤ m → Linked K u v m := by
  induction n with
  | zero => intro m hm _; rwa [show m = 0 by omega]
  | succ n ih =>
      intro m hm hd
      rcases Nat.lt_or_ge n m with h1 | h1
      · rwa [show m = n + 1 by omega]
      · exact ih (shorten hK h (by omega)) m h1 hd

end BrualdiInterchange.Panconnected.Lattice
