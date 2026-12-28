/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.Shift

/-!
# Three bins by rows, part 1: extreme rows (THREE_BINS_v2.md, Sections 0 and 1)

A view is `Dist a b e`: `a` is the row coordinate, `b` the column.  `Q a b A0 A1 B0 B1 E0 E1 s` is the set of the vectors with sum `s`
and with entries between the bounds.

* `row`: a row is a path.
* `refl_box`: the complement map.
* `ext_aux`: Lemma 2, by induction on the size of the box, with the path of the text; `top`, `bot`: for the last and for the first row.
-/

namespace ThreeBins

open Finset NaturalCut TableCuts

variable {a b e : Fin 3} {A0 A1 B0 B1 E0 E1 s : ℕ}

/-- the vectors with sum `s` between the bounds -/
def Q (a b : Fin 3) (A0 A1 B0 B1 E0 E1 s : ℕ) : Set (Fin 3 → ℕ) := Bx (v3 a b A0 B0 E0) (v3 a b A1 B1 E1) s

theorem mem_Q (h : Dist a b e) {z : Fin 3 → ℕ} : z ∈ Q a b A0 A1 B0 B1 E0 E1 s ↔
    (A0 ≤ z a ∧ z a ≤ A1) ∧ (B0 ≤ z b ∧ z b ≤ B1) ∧ (E0 ≤ z e ∧ z e ≤ E1) ∧ z a + z b + z e = s := by
  unfold Q; rw [mem_Bx3 h]; simp only [v3_a, v3_b h, v3_e h]

theorem eq3 (h : Dist a b e) {x y : Fin 3 → ℕ} : x = y ↔ x a = y a ∧ x b = y b ∧ x e = y e :=
  ⟨fun k => by rw [k]; simp, fun k => ext3 h k.1 k.2.1 k.2.2⟩

/-- a step in numbers -/
theorem st3 (h : Dist a b e) {x y : Fin 3 → ℕ} (hs : x a + x b + x e = y a + y b + y e)
    (k : (y a = x a + 1 ∧ (x b = y b + 1 ∨ x e = y e + 1)) ∨ (y b = x b + 1 ∧ (x a = y a + 1 ∨ x e = y e + 1)) ∨
      (y e = x e + 1 ∧ (x a = y a + 1 ∨ x b = y b + 1)))
    (l : (x a = y a ∨ x b = y b ∨ x e = y e)) : St x y := by
  have h1 := h.jl; have h2 := h.jk; have h3 := h.lk
  by_cases c1 : x a = y a
  · by_cases c2 : y b = x b + 1
    · exact St.of3 (a := b) (b := e) (e := a) ⟨h3, h1.symm, h2.symm⟩ c2 (by omega) c1.symm
    · exact St.of3 (a := e) (b := b) (e := a) ⟨h3.symm, h2.symm, h1.symm⟩ (by omega) (by omega) c1.symm
  by_cases c2 : x b = y b
  · by_cases c3 : y a = x a + 1
    · exact St.of3 (a := a) (b := e) (e := b) ⟨h2, h1, h3.symm⟩ c3 (by omega) c2.symm
    · exact St.of3 (a := e) (b := a) (e := b) ⟨h2.symm, h3.symm, h1⟩ (by omega) (by omega) c2.symm
  · by_cases c3 : y a = x a + 1
    · exact St.of3 h c3 (by omega) (by omega)
    · exact St.of3 (a := b) (b := a) (e := e) ⟨h1.symm, h3, h2⟩ (by omega) (by omega) (by omega)

/-- two parts and a step between them -/
theorem glue {P P1 P2 : Set (Fin 3 → ℕ)} {x p q y : Fin 3 → ℕ} (t1 : Trav St P1 x p) (st : St p q) (t2 : Trav St P2 q y)
    (hd : ∀ z ∈ P1, z ∉ P2) (hu : ∀ z, z ∈ P ↔ z ∈ P1 ∨ z ∈ P2) : Trav St P x y :=
  Trav.congr_iff (t1.append st t2 (Set.disjoint_left.2 hd)) fun z => by rw [Set.mem_union, hu]

/-- `Q` in another order of the coordinates -/
theorem Q_bea (h : Dist a b e) : Q b e B0 B1 E0 E1 A0 A1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
  ext z; rw [mem_Q h, mem_Q (a := b) (b := e) (e := a) ⟨h.lk, h.jl.symm, h.jk.symm⟩]; omega
theorem Q_aeb (h : Dist a b e) : Q a e A0 A1 E0 E1 B0 B1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
  ext z; rw [mem_Q h, mem_Q (a := a) (b := e) (e := b) ⟨h.jk, h.jl, h.lk.symm⟩]; omega
theorem Q_bae (h : Dist a b e) : Q b a B0 B1 A0 A1 E0 E1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
  ext z; rw [mem_Q h, mem_Q (a := b) (b := a) (e := e) ⟨h.jl.symm, h.lk, h.jk⟩]; omega

/-- a row, from its first to its last vertex -/
theorem row (h : Dist a b e) {t : ℕ} {x y : Fin 3 → ℕ} (hx : x ∈ Q a b t t B0 B1 E0 E1 s) (hy : y ∈ Q a b t t B0 B1 E0 E1 s)
    (h1 : x b = B0 ∨ x e = E1) (h2 : y b = B1 ∨ y e = E0) : Trav St (Q a b t t B0 B1 E0 E1 s) x y := by
  have hb : Dist b e a := ⟨h.lk, h.jl.symm, h.jk.symm⟩
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  have k := path_box hb (lo := v3 a b t B0 E0) (hi := v3 a b t B1 E1) (y := x) (y' := y)
    ((all3 h).2 (by simp only [v3_a, v3_b h, v3_e h]; omega)) ((all3 h).2 (by simp only [v3_a, v3_b h, v3_e h]; omega))
    (by rw [h.sum, h.sum]; omega) (by rw [v3_a, v3_a]) (by rw [v3_b h, v3_e h]; exact h1) (by rw [v3_b h, v3_e h]; exact h2)
  rw [h.sum, show x a + x b + x e = s by omega] at k
  exact k

/-- a step in numbers -/
theorem st_num (h : Dist a b e) {x y : Fin 3 → ℕ} (k : St x y) :
    (y a = x a + 1 ∧ x b = y b + 1 ∧ y e = x e) ∨ (y a = x a + 1 ∧ x e = y e + 1 ∧ y b = x b) ∨ (y b = x b + 1 ∧ x a = y a + 1 ∧ y e = x e) ∨
    (y b = x b + 1 ∧ x e = y e + 1 ∧ y a = x a) ∨ (y e = x e + 1 ∧ x a = y a + 1 ∧ y b = x b) ∨ (y e = x e + 1 ∧ x b = y b + 1 ∧ y a = x a) := by
  obtain ⟨i, j, hij, hj, rfl⟩ := k
  have h1 := h.jl; have h2 := h.jk; have h3 := h.lk
  rcases h.all i with rfl | rfl | rfl <;> rcases h.all j with rfl | rfl | rfl
  · exact absurd rfl hij
  · rw [mv_a, mv_b h1, mv_e h2.symm h3.symm]; omega
  · rw [mv_a, mv_b h2, mv_e h1.symm h3]; omega
  · rw [mv_a, mv_b h1.symm, mv_e h3.symm h2.symm]; omega
  · exact absurd rfl hij
  · rw [mv_a, mv_b h3, mv_e h1 h2]; omega
  · rw [mv_a, mv_b h2.symm, mv_e h3 h1.symm]; omega
  · rw [mv_a, mv_b h3.symm, mv_e h2 h1]; omega
  · exact absurd rfl hij

set_option maxHeartbeats 1600000 in
/-- **The complement map** for a box, in numbers: if every vector goes to the vector with the complementary entries, paths go to paths. -/
theorem refl_box (h : Dist a b e) {s' : ℕ} (hs : s + s' = A0 + A1 + (B0 + B1) + (E0 + E1)) {x y x' y' : Fin 3 → ℕ}
    (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) (hy : y ∈ Q a b A0 A1 B0 B1 E0 E1 s)
    (kx : x' a = A0 + A1 - x a ∧ x' b = B0 + B1 - x b ∧ x' e = E0 + E1 - x e) (ky : y' a = A0 + A1 - y a ∧ y' b = B0 + B1 - y b ∧ y' e = E0 + E1 - y e)
    (t : Trav St (Q a b A0 A1 B0 B1 E0 E1 s') x' y') : Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y := by
  let f : (Fin 3 → ℕ) → Fin 3 → ℕ := fun z => v3 a b (A0 + A1 - z a) (B0 + B1 - z b) (E0 + E1 - z e)
  have fn : ∀ z, f z a = A0 + A1 - z a ∧ f z b = B0 + B1 - z b ∧ f z e = E0 + E1 - z e := fun z => ⟨v3_a _ _ _, v3_b h _ _ _, v3_e h _ _ _⟩
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  have t' := t.image (s := St) f (fun z hz w hw k => ?_) (fun z hz w hw k => ?_)
  · have e1 : f x' = x := by have := fn x'; rw [eq3 h]; omega
    have e2 : f y' = y := by have := fn y'; rw [eq3 h]; omega
    rw [e1, e2] at t'
    refine t'.congr (Set.ext fun z => ?_)
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := (mem_Q h).1 hw; have := fn w; rw [mem_Q h]; omega
    · intro hz
      have hz' := (mem_Q h).1 hz; have k1 := fn z; have k2 := fn (f z)
      exact ⟨f z, (mem_Q h).2 (by omega), by rw [eq3 h]; omega⟩
  · have hz' := (mem_Q h).1 hz; have hw' := (mem_Q h).1 hw; have k1 := fn z; have k2 := fn w; have k' := (eq3 h).1 k
    rw [eq3 h]; omega
  · have hz' := (mem_Q h).1 hz; have hw' := (mem_Q h).1 hw; have k1 := fn z; have k2 := fn w; have k' := st_num h k
    have a1 : f z a + z a = A0 + A1 := by omega
    have a2 : f z b + z b = B0 + B1 := by omega
    have a3 : f z e + z e = E0 + E1 := by omega
    have b1 : f w a + w a = A0 + A1 := by omega
    have b2 : f w b + w b = B0 + B1 := by omega
    have b3 : f w e + w e = E0 + E1 := by omega
    clear k1 k2 hz' hw' hx' hy' kx ky hs
    exact st3 h (by omega) (by omega) (by omega)

/-- the first vertex of the row of `x` -/
theorem first_ex (h : Dist a b e) {x : Fin 3 → ℕ} (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) :
    ∃ p ∈ Q a b A0 A1 B0 B1 E0 E1 s, p a = x a ∧ p b ≤ x b ∧ (p b = B0 ∨ p e = E1) := by
  have hx' := (mem_Q h).1 hx
  by_cases c : x b - B0 ≤ E1 - x e
  · refine ⟨v3 a b (x a) B0 (x e + (x b - B0)), (mem_Q h).2 ?_, v3_a _ _ _, ?_, Or.inl (v3_b h _ _ _)⟩
    · rw [v3_a, v3_b h, v3_e h]; omega
    · rw [v3_b h]; omega
  · refine ⟨v3 a b (x a) (x b - (E1 - x e)) E1, (mem_Q h).2 ?_, v3_a _ _ _, ?_, Or.inr (v3_e h _ _ _)⟩
    · rw [v3_a, v3_b h, v3_e h]; omega
    · rw [v3_b h]; omega

/-- the last vertex of the row of `x` -/
theorem last_ex (h : Dist a b e) {x : Fin 3 → ℕ} (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) :
    ∃ p ∈ Q a b A0 A1 B0 B1 E0 E1 s, p a = x a ∧ x b ≤ p b ∧ (p b = B1 ∨ p e = E0) := by
  have hc : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
  have hx' := (mem_Q h).1 hx
  rw [← Q_aeb h] at hx
  obtain ⟨p, p1, p2, p3, p4⟩ := first_ex hc hx
  rw [Q_aeb h] at p1
  have p1' := (mem_Q h).1 p1
  exact ⟨p, p1, p2, by omega, by omega⟩

/-- the last row in two pieces, and the rows below -/
theorem split_row (h : Dist a b e) {c : ℕ} (h0 : A0 < A1) (h1 : B0 ≤ c) (h2 : c + 1 ≤ B1) (w : Fin 3 → ℕ) :
    w ∈ Q a b A0 A1 B0 B1 E0 E1 s ↔ w ∈ {w | w ∈ Q a b A1 A1 B0 c E0 E1 s ∨ w ∈ Q a b A0 (A1 - 1) B0 B1 E0 E1 s} ∨ w ∈ Q a b A1 A1 (c + 1) B1 E0 E1 s := by
  rw [Set.mem_setOf_eq, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega

/-- the first vertices of neighboring rows are adjacent -/
theorem first_st (h : Dist a b e) {t : ℕ} {p q : Fin 3 → ℕ} (hp : (B0 ≤ p b ∧ p b ≤ B1) ∧ (E0 ≤ p e ∧ p e ≤ E1) ∧ p a + p b + p e = s)
    (hq : (B0 ≤ q b ∧ q b ≤ B1) ∧ (E0 ≤ q e ∧ q e ≤ E1) ∧ q a + q b + q e = s) (pa : p a = t + 1) (qa : q a = t) (k1 : p b = B0 ∨ p e = E1)
    (k2 : q b = B0 ∨ q e = E1) (hr : p b + 1 ≤ B1 ∧ E0 + 1 ≤ p e) : St p q := by
  refine st3 h (by omega) ?_ ?_ <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> omega

/-- the last vertices of neighboring rows are adjacent -/
theorem last_st (h : Dist a b e) {t : ℕ} {p q : Fin 3 → ℕ} (hp : (B0 ≤ p b ∧ p b ≤ B1) ∧ (E0 ≤ p e ∧ p e ≤ E1) ∧ p a + p b + p e = s)
    (hq : (B0 ≤ q b ∧ q b ≤ B1) ∧ (E0 ≤ q e ∧ q e ≤ E1) ∧ q a + q b + q e = s) (pa : p a = t + 1) (qa : q a = t) (k1 : p b = B1 ∨ p e = E0)
    (k2 : q b = B1 ∨ q e = E0) (hr : B0 + 1 ≤ p b ∧ p e + 1 ≤ E1) : St q p := by
  refine st3 h (by omega) ?_ ?_ <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> omega

set_option maxHeartbeats 800000 in
/-- **Lemma 2, neighbors**: `x`, its row back to the first vertex, `D`, the row from its last vertex back to `y`. -/
theorem nbr_path (h : Dist a b e) {x y q1 q2 : Fin 3 → ℕ} (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) (hy : y ∈ Q a b A0 A1 B0 B1 E0 E1 s)
    (xa : x a = A1) (ya : y a = A1) (hxy : y b = x b + 1) (h0 : A0 < A1) (D : Trav St (Q a b A0 (A1 - 1) B0 B1 E0 E1 s) q1 q2)
    (k1 : q1 a = A1 - 1 ∧ (q1 b = B0 ∨ q1 e = E1)) (k2 : q2 a = A1 - 1 ∧ (q2 b = B1 ∨ q2 e = E0)) : Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y := by
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  have d1 := (mem_Q h).1 D.left_mem; have d2 := (mem_Q h).1 D.right_mem
  obtain ⟨p1, m1, a1, b1, c1⟩ := first_ex h hx
  obtain ⟨p2, m2, a2, b2, c2⟩ := last_ex h hy
  have m1' := (mem_Q h).1 m1; have m2' := (mem_Q h).1 m2
  have r1 := (row h (t := A1) (B0 := B0) (B1 := x b) (E0 := E0) (E1 := E1) (s := s) (x := p1) (y := x)
    ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) c1 (Or.inl rfl)).symm fun _ _ k => k.symm
  have r2 := (row h (t := A1) (B0 := x b + 1) (B1 := B1) (E0 := E0) (E1 := E1) (s := s) (x := y) (y := p2)
    ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (Or.inl hxy) c2).symm fun _ _ k => k.symm
  have s1 : St p1 q1 := first_st h (t := A1 - 1) m1'.2 d1.2 (by omega) k1.1 c1 k1.2 (by omega)
  have s2 : St q2 p2 := last_st h (t := A1 - 1) m2'.2 d2.2 (by omega) k2.1 c2 k2.2 (by omega)
  refine glue (glue (P := {w | w ∈ Q a b A1 A1 B0 (x b) E0 E1 s ∨ w ∈ Q a b A0 (A1 - 1) B0 B1 E0 E1 s}) r1 s1 D (fun w hw hw' => ?_) fun w => Iff.rfl) s2 r2
    (fun w hw hw' => ?_) (split_row h h0 (by omega) (by omega))
  · have l1 := ((mem_Q h).1 hw).1; have l2 := ((mem_Q h).1 hw').1; omega
  · have l2 := (mem_Q h).1 hw'
    rcases hw with hw | hw
    · have l1 := ((mem_Q h).1 hw).2.1; omega
    · have l1 := ((mem_Q h).1 hw).1; omega

set_option maxHeartbeats 1600000 in
/-- **Lemma 2**, `x` before `y`, with the bound `m` for the size of the box; first for the last row, and then for the first row. -/
theorem ext_aux : ∀ (m : ℕ) (a b e : Fin 3), Dist a b e → ∀ (A0 A1 B0 B1 E0 E1 s : ℕ) (x y : Fin 3 → ℕ),
    (A1 - A0) + (B1 - B0) + (E1 - E0) ≤ m → x ∈ Q a b A0 A1 B0 B1 E0 E1 s → y ∈ Q a b A0 A1 B0 B1 E0 E1 s → x b < y b →
    (x a = A1 → y a = A1 → (∃ z ∈ Q a b A0 A1 B0 B1 E0 E1 s, z a < A1) → Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y) ∧
    (x a = A0 → y a = A0 → (∃ z ∈ Q a b A0 A1 B0 B1 E0 E1 s, A0 < z a) → Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y) := by
  intro m
  induction m with
  | zero =>
    intro a b e h A0 A1 B0 B1 E0 E1 s x y hm hx hy hxy
    have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy; omega
  | succ m ih =>
    -- the last row
    have last : ∀ (a b e : Fin 3), Dist a b e → ∀ (A0 A1 B0 B1 E0 E1 s : ℕ) (x y : Fin 3 → ℕ), (A1 - A0) + (B1 - B0) + (E1 - E0) ≤ m + 1 →
        x ∈ Q a b A0 A1 B0 B1 E0 E1 s → y ∈ Q a b A0 A1 B0 B1 E0 E1 s → x b < y b → x a = A1 → y a = A1 →
        (∃ z ∈ Q a b A0 A1 B0 B1 E0 E1 s, z a < A1) → Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y := by
      intro a b e h A0 A1 B0 B1 E0 E1 s x y hm hx hy hxy xa ya ⟨z, hz, za⟩
      have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy; have hz' := (mem_Q h).1 hz
      have hc : Dist e b a := ⟨h.lk.symm, h.jk.symm, h.jl.symm⟩
      have eQ : ∀ {A0 A1 B0 B1 E0 E1 : ℕ}, Q e b E0 E1 B0 B1 A0 A1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
        intros; ext z; rw [mem_Q h, mem_Q hc]; omega
      -- the vertices with a given row and column
      obtain ⟨p, pn⟩ : ∃ p : ℕ → ℕ → Fin 3 → ℕ, ∀ t c, p t c a = t ∧ p t c b = c ∧ p t c e = s - t - c :=
        ⟨fun t c => v3 a b t c (s - t - c), fun t c => ⟨v3_a _ _ _, v3_b h _ _ _, v3_e h _ _ _⟩⟩
      by_cases c1 : y b = x b + 1
      · -- neighbors: `x` to the first vertex, `D`, and from the last vertex back to `y`
        have o := pn (A1 - 1) (x b + 1)
        obtain ⟨q1, m1, a1, b1, c1'⟩ := first_ex h (x := p (A1 - 1) (x b + 1)) (A0 := A0) (A1 := A1) (B0 := B0) (B1 := B1) (E0 := E0) (E1 := E1) (s := s) ((mem_Q h).2 (by omega))
        obtain ⟨q2, m2, a2, b2, c2'⟩ := last_ex h (x := p (A1 - 1) (x b + 1)) (A0 := A0) (A1 := A1) (B0 := B0) (B1 := B1) (E0 := E0) (E1 := E1) (s := s) ((mem_Q h).2 (by omega))
        have m1' := (mem_Q h).1 m1; have m2' := (mem_Q h).1 m2
        refine nbr_path h hx hy xa ya c1 (by omega) (q1 := q1) (q2 := q2) ?_ ⟨by omega, c1'⟩ ⟨by omega, c2'⟩
        by_cases c2 : ∃ w ∈ Q a b A0 A1 B0 B1 E0 E1 s, w a < A1 - 1
        · obtain ⟨w, hw, wa⟩ := c2
          have hw' := (mem_Q h).1 hw
          exact (ih a b e h _ _ _ _ _ _ s _ _ (by omega) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega)).1 (by omega) (by omega)
            ⟨w, (mem_Q h).2 (by omega), wa⟩
        · push Not at c2
          have r := row h (t := A1 - 1) (B0 := B0) (B1 := B1) (E0 := E0) (E1 := E1) (s := s) (x := q1) (y := q2) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) c1' c2'
          refine Trav.congr_iff r fun w => ⟨fun hw => ?_, fun hw => ?_⟩
          · have := (mem_Q h).1 hw; rw [mem_Q h]; omega
          · have := (mem_Q h).1 hw; have := c2 w ((mem_Q h).2 (by omega)); rw [mem_Q h]; omega
      -- not neighbors
      have u := pn A1 (x b + 1)
      by_cases c : x e = E1
      · -- `x` is the only vertex with its column or a smaller one
        refine glue (P1 := {x}) (P2 := Q a b A0 A1 (x b + 1) B1 E0 E1 s) (Trav.single St x) (st3 h (by omega) (by omega) (by omega))
          ((ih a b e h _ _ _ _ _ _ s (p A1 (x b + 1)) y (by omega) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega)).1 (by omega) ya
            ⟨z, (mem_Q h).2 (by omega), za⟩) ?_ ?_
        · rintro z rfl; rw [mem_Q h]; omega
        · intro z; rw [Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h]; omega
      · -- the cut at the value of `e`
        have w := pn (A1 - 1) (x b + 1); have w' := pn (A1 - 1) (x b); have w2 := pn (A1 - 1) (x b + 2)
        have t1 := (ih e b a hc (x e) E1 B0 B1 A0 A1 s x (p (A1 - 1) (x b + 1)) (by omega) ((mem_Q hc).2 (by omega)) ((mem_Q hc).2 (by omega)) (by omega)).2 rfl
          (by omega) ⟨p (A1 - 1) (x b), (mem_Q hc).2 (by omega), by omega⟩
        rw [eQ] at t1
        have t2 := (ih a b e h A0 A1 B0 B1 E0 (x e - 1) s (p A1 (x b + 1)) y (by omega) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega)).1 (by omega) ya
          ⟨p (A1 - 1) (x b + 2), (mem_Q h).2 (by omega), by omega⟩
        refine glue t1 (st3 h (by omega) (by omega) (by omega)) t2 ?_ ?_
        · intro z; rw [mem_Q h, mem_Q h]; omega
        · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega
    intro a b e h A0 A1 B0 B1 E0 E1 s x y hm hx hy hxy
    refine ⟨fun xa ya hz => last a b e h _ _ _ _ _ _ s x y hm hx hy hxy xa ya hz, fun xa ya ⟨z, hz, za⟩ => ?_⟩
    -- the first row, by the complement map
    have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy; have hz' := (mem_Q h).1 hz
    let f : (Fin 3 → ℕ) → Fin 3 → ℕ := fun z => v3 a b (A0 + A1 - z a) (B0 + B1 - z b) (E0 + E1 - z e)
    have fn : ∀ z, f z a = A0 + A1 - z a ∧ f z b = B0 + B1 - z b ∧ f z e = E0 + E1 - z e := fun z => ⟨v3_a _ _ _, v3_b h _ _ _, v3_e h _ _ _⟩
    have k1 := fn x; have k2 := fn y; have k3 := fn z
    refine refl_box h (s' := A0 + A1 + (B0 + B1) + (E0 + E1) - s) (by omega) hx hy k1 k2 ?_
    exact (last a b e h _ _ _ _ _ _ _ (f y) (f x) hm ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega) (by omega) (by omega)
      ⟨f z, (mem_Q h).2 (by omega), by omega⟩).symm fun _ _ k => k.symm

/-- **Lemma 2 (extreme rows)**: two different vertices of the last row, if there is another row. -/
theorem top (h : Dist a b e) {x y : Fin 3 → ℕ} (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) (hy : y ∈ Q a b A0 A1 B0 B1 E0 E1 s) (xa : x a = A1)
    (ya : y a = A1) (hne : x ≠ y) (hz : ∃ z ∈ Q a b A0 A1 B0 B1 E0 E1 s, z a < A1) : Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y := by
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  rw [Ne, eq3 h] at hne
  by_cases c : x b < y b
  · exact (ext_aux _ a b e h _ _ _ _ _ _ s x y le_rfl hx hy c).1 xa ya hz
  · exact ((ext_aux _ a b e h _ _ _ _ _ _ s y x le_rfl hy hx (by omega)).1 ya xa hz).symm fun _ _ k => k.symm

/-- **Lemma 2 (extreme rows)**: two different vertices of the first row, if there is another row. -/
theorem bot (h : Dist a b e) {x y : Fin 3 → ℕ} (hx : x ∈ Q a b A0 A1 B0 B1 E0 E1 s) (hy : y ∈ Q a b A0 A1 B0 B1 E0 E1 s) (xa : x a = A0)
    (ya : y a = A0) (hne : x ≠ y) (hz : ∃ z ∈ Q a b A0 A1 B0 B1 E0 E1 s, A0 < z a) : Trav St (Q a b A0 A1 B0 B1 E0 E1 s) x y := by
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  rw [Ne, eq3 h] at hne
  by_cases c : x b < y b
  · exact (ext_aux _ a b e h _ _ _ _ _ _ s x y le_rfl hx hy c).2 xa ya hz
  · exact ((ext_aux _ a b e h _ _ _ _ _ _ s y x le_rfl hy hx (by omega)).2 ya xa hz).symm fun _ _ k => k.symm

end ThreeBins
