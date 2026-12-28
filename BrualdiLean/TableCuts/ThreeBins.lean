/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.Special

/-!
# Three bins by rows, part 4: the theorem (THREE_BINS_v2.md, Section 4)

* `Corridor`, `Exceptional`: the two kinds of blocked pairs, for a normalized layer.
* `cap_one`: a capacity one.
* `w2`: the position (W2).
* `step_in`, `step_diff`: the use of Lemma 3.
* `suff`: **two vertices that are not a blocked pair are the ends of a Hamilton path.**
-/

namespace ThreeBins

open Finset NaturalCut TableCuts

variable {a b e : Fin 3} {A B E s : ℕ}

/-- a corridor pair: `u` and `v` are the only vertices with their value of `x i`, and there are vertices with smaller and with larger values -/
def Corridor (X : Set (Fin 3 → ℕ)) (u v : Fin 3 → ℕ) : Prop :=
  ∃ i, u i = v i ∧ (∃ z ∈ X, z i < u i) ∧ (∃ z ∈ X, u i < z i) ∧ ∀ z ∈ X, z i = u i → z = u ∨ z = v

/-- the coordinates of a vertex in a given order -/
def Is (a b e : Fin 3) (z : Fin 3 → ℕ) (x y w : ℕ) : Prop := z a = x ∧ z b = y ∧ z e = w

/-- the table of the exceptional pairs, on the layers `Γ((2,2,2),2)`, `Γ((4,2,2),4)`, `Γ((2,3,3),3)`, `Γ((3,3,3),3)` and their complements -/
def Table (a b e : Fin 3) (c : Fin 3 → ℕ) (s : ℕ) (u v : Fin 3 → ℕ) : Prop :=
  (Is a b e c 2 2 2 ∧ ((s = 2 ∧ Is a b e u 0 0 2 ∧ Is a b e v 1 1 0) ∨ (s = 4 ∧ Is a b e u 2 2 0 ∧ Is a b e v 1 1 2))) ∨
  (Is a b e c 4 2 2 ∧ s = 4 ∧ Is a b e u 1 1 2 ∧ Is a b e v 3 0 1) ∨
  (Is a b e c 2 3 3 ∧ ((s = 3 ∧ Is a b e u 1 0 2 ∧ Is a b e v 1 2 0) ∨ (s = 5 ∧ Is a b e u 1 3 1 ∧ Is a b e v 1 1 3))) ∨
  (Is a b e c 3 3 3 ∧ ((s = 3 ∧ Is a b e u 1 0 2 ∧ Is a b e v 1 2 0) ∨ (s = 6 ∧ Is a b e u 2 3 1 ∧ Is a b e v 2 1 3)))

/-- an exceptional pair of a normalized layer: a pair of the table, up to the order of the coordinates and of the pair -/
def Exceptional (c : Fin 3 → ℕ) (s : ℕ) (u v : Fin 3 → ℕ) : Prop :=
  ∃ a b e, Dist a b e ∧ (Table a b e c s u v ∨ Table a b e c s v u)

/-- normalized: every coordinate takes exactly the values from `0` to its capacity -/
def Norm (c : Fin 3 → ℕ) (s : ℕ) : Prop := ∀ i, 1 ≤ c i ∧ c i ≤ s ∧ s + c i ≤ ∑ x, c x

theorem Ly_Q (h : Dist a b e) (c : Fin 3 → ℕ) (s : ℕ) : Ly c s = Q a b 0 (c a) 0 (c b) 0 (c e) s := by
  ext z; rw [mem_Q h]; show z ∈ Bx _ _ _ ↔ _; rw [mem_Bx3 h]

/-! ### A capacity one -/

set_option maxHeartbeats 1600000 in
theorem cap_one_aux (h : Dist a b e) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 1 0 B 0 E s) (hv : v ∈ Q a b 0 1 0 B 0 E s)
    (huv : 2 * u b + u a < 2 * v b + v a) : Trav St (Q a b 0 1 0 B 0 E s) u v ∨ Corridor (Q a b 0 1 0 B 0 E s) u v := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have he : u ≠ v := fun k => by rw [k] at huv; omega
  -- the ends of the strip
  by_cases c1 : ¬ ∃ z ∈ Q a b 0 1 0 B 0 E s, 2 * z b + z a < 2 * u b + u a
  · have f1 : (u b = 0 ∧ u a = 0) ∨ (u e = E ∧ (u a = 0 + 1 ∨ (u b = 0 ∧ u a = 0))) := by
      by_contra k
      by_cases k1 : u a = 1
      · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 0 (u b); exact c1 ⟨P a b s 0 (u b), (mem_Q h).2 (by omega), by omega⟩
      · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 (u b - 1); exact c1 ⟨P a b s 1 (u b - 1), (mem_Q h).2 (by omega), by omega⟩
    exact Or.inl (sy (strip2 h (r := 0) hv hu he.symm (by omega)))
  by_cases c2 : ¬ ∃ z ∈ Q a b 0 1 0 B 0 E s, 2 * v b + v a < 2 * z b + z a
  · have f1 : (v b = B ∧ v a = 0 + 1) ∨ (v e = 0 ∧ (v a = 0 ∨ (v b = B ∧ v a = 0 + 1))) := by
      by_contra k
      by_cases k1 : v a = 1
      · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 0 (v b + 1); exact c2 ⟨P a b s 0 (v b + 1), (mem_Q h).2 (by omega), by omega⟩
      · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 (v b); exact c2 ⟨P a b s 1 (v b), (mem_Q h).2 (by omega), by omega⟩
    exact Or.inl (strip2 h (r := 0) hu hv he (by omega))
  push Not at c1 c2
  obtain ⟨z1, m1, l1⟩ := c1; obtain ⟨z2, m2, l2⟩ := c2
  have m1' := (mem_Q h).1 m1; have m2' := (mem_Q h).1 m2
  by_cases c3 : 2 * v b + v a = 2 * u b + u a + 1
  · -- a corridor pair
    refine Or.inr ?_
    by_cases k : u a = 0
    · exact ⟨b, by omega, ⟨z1, m1, by omega⟩, ⟨z2, m2, by omega⟩, fun z hz hz' => by
        have := (mem_Q h).1 hz; rw [eq3 h, eq3 h]; omega⟩
    · exact ⟨e, by omega, ⟨z2, m2, by omega⟩, ⟨z1, m1, by omega⟩, fun z hz hz' => by
        have := (mem_Q h).1 hz; rw [eq3 h, eq3 h]; omega⟩
  · -- two pieces of the strip
    refine Or.inl ?_
    by_cases k : u a = 0
    · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 (u b - 1); obtain ⟨q1, q2, q3⟩ := P_n (s := s) h 1 (u b)
      have t1 := sy (strip2 h (r := 0) (B0 := 0) (B1 := B) (E0 := u e) (E1 := E) (s := s) (x := P a b s 1 (u b - 1)) (y := u) ((mem_Q h).2 (by omega))
        ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega))
      have t2 := sy (strip2 h (r := 0) (B0 := 0) (B1 := B) (E0 := 0) (E1 := u e - 1) (s := s) (x := v) (y := P a b s 1 (u b)) ((mem_Q h).2 (by omega))
        ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega))
      refine glue t1 (P_st h (by omega) (by omega) (by omega)) t2 ?_ ?_
      · intro z; rw [mem_Q h, mem_Q h]; omega
      · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega
    · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 0 (u b); obtain ⟨q1, q2, q3⟩ := P_n (s := s) h 0 (u b + 1)
      have t1 := sy (strip2 h (r := 0) (B0 := 0) (B1 := u b) (E0 := 0) (E1 := E) (s := s) (x := P a b s 0 (u b)) (y := u) ((mem_Q h).2 (by omega))
        ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega))
      have t2 := sy (strip2 h (r := 0) (B0 := u b + 1) (B1 := B) (E0 := 0) (E1 := E) (s := s) (x := v) (y := P a b s 0 (u b + 1)) ((mem_Q h).2 (by omega))
        ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega))
      refine glue t1 (P_st h (by omega) (by omega) (by omega)) t2 ?_ ?_
      · intro z; rw [mem_Q h, mem_Q h]; omega
      · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega

theorem Corridor.symm {X : Set (Fin 3 → ℕ)} {u v : Fin 3 → ℕ} (k : Corridor X u v) : Corridor X v u := by
  obtain ⟨i, k1, k2, k3, k4⟩ := k
  exact ⟨i, k1.symm, by rwa [← k1], by rwa [← k1], fun z hz hz' => (k4 z hz (hz'.trans k1.symm)).symm⟩

theorem cap_one (h : Dist a b e) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 1 0 B 0 E s) (hv : v ∈ Q a b 0 1 0 B 0 E s) (hne : u ≠ v) :
    Trav St (Q a b 0 1 0 B 0 E s) u v ∨ Corridor (Q a b 0 1 0 B 0 E s) u v := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  rw [Ne, eq3 h] at hne
  by_cases c : 2 * u b + u a < 2 * v b + v a
  · exact cap_one_aux h hu hv c
  · rcases cap_one_aux h hv hu (by omega) with k | k
    · exact Or.inl (sy k)
    · exact Or.inr k.symm

/-! ### (W2) -/

/-- **(W2)**: another view helps, or the pair is exceptional. -/
theorem w2 (h : Dist a b e) (N : Nm A B E s) (hB : B = s) {u v : Fin 3 → ℕ} (hu : Is a b e u 0 (s - E) E) (hv : Is a b e v 1 (s - 1) 0) :
    Trav St (Q a b 0 A 0 B 0 E s) u v ∨ (A = 2 ∧ B = 2 ∧ E = 2 ∧ s = 2) := by
  have h' : Dist b a e := ⟨h.jl.symm, h.lk, h.jk⟩
  obtain ⟨u1, u2, u3⟩ := hu; obtain ⟨v1, v2, v3'⟩ := hv
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  have N' : Nm B A E s := ⟨n2, n1, n3, n5, n4, n6, by omega, n9, n8⟩
  have := lem3 h' N' (u := u) (v := v) ((mem_Q h').2 (by omega)) ((mem_Q h').2 (by omega)) (by omega)
    (fun k => Or.inl (by rw [eb_f]; omega)) (fun k => by omega)
  rw [Q_bae h] at this
  rcases this with k | ⟨k1, k2, k3, σ, k4, k5⟩ | k
  · exact Or.inl k
  · exfalso; cases σ
    · rw [eb_f] at k4 k5; omega
    · rw [eb_t] at k4 k5; omega
  · exact Or.inr (by omega)

/-! ### The use of Lemma 3 -/

/-- `x` is an inner vertex of an extreme row of the coordinate `a` -/
def Sp (a b e : Fin 3) (A B E : ℕ) (x : Fin 3 → ℕ) : Prop := (x a = 0 ∨ x a = A) ∧ (0 < x b ∧ x b < B) ∧ 0 < x e ∧ x e < E

/-- Lemma 3 with the hypothesis of Section 4 -/
theorem lem3' (h : Dist a b e) (N : Nm A B E s) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hv : v ∈ Q a b 0 A 0 B 0 E s)
    (huv : u a < v a) (su : ¬ Sp a b e A B E u) (sv : ¬ Sp a b e A B E v) :
    Trav St (Q a b 0 A 0 B 0 E s) u v ∨
    (v a = u a + 2 ∧ ((u b = s - u a - E ∧ v b = s - v a - E) ∨ (u b = min B (s - u a) ∧ v b = min B (s - v a)))) ∨
    (v a = u a + 1 ∧ ((u a = 0 ∧ ((B = s ∧ u b = s - E ∧ v b = s - 1) ∨ (E = s ∧ u b = B ∧ v b = 0))) ∨
      (v a = A ∧ ((s = A + E ∧ u b = 1 ∧ v b = min B E) ∨ (s = A + B ∧ u b = B ∧ v b = B - E))))) := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have n := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  unfold Sp at su sv
  rcases lem3 h N hu hv huv (fun k => by unfold End; rw [eb_f, eb_t]; omega) (fun k => by unfold End; rw [eb_f, eb_t]; omega) with k | ⟨k1, k2, k3, σ, k4, k5⟩ | k
  · exact Or.inl k
  · refine Or.inr (Or.inl ⟨k1, ?_⟩)
    cases σ
    · exact Or.inl ⟨k4, k5⟩
    · exact Or.inr ⟨k4, k5⟩
  · exact Or.inr (Or.inr k)

/-- one of the two vertices is not on the boundary -/
theorem step_in (h : Dist a b e) (N : Nm A B E s) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hv : v ∈ Q a b 0 A 0 B 0 E s)
    (huv : u a ≠ v a) (ui : (0 < u a ∧ u a < A) ∧ (0 < u b ∧ u b < B) ∧ 0 < u e ∧ u e < E) (sv : ¬ Sp a b e A B E v) :
    Trav St (Q a b 0 A 0 B 0 E s) u v := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have n := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  have su : ¬ Sp a b e A B E u := by unfold Sp; omega
  by_cases c : u a < v a
  · rcases lem3' h N hu hv c su sv with k | k | k
    · exact k
    · omega
    · omega
  · rcases lem3' h N hv hu (by omega) sv su with k | k | k
    · exact sy k
    · omega
    · omega

/-- all three coordinates are different, `u` before `v` -/
theorem step_lt (h : Dist a b e) {c : Fin 3 → ℕ} (N : Nm (c a) (c b) (c e) s) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (huv : u a < v a) (hb : u b ≠ v b) (he : u e ≠ v e) (su : ¬ Sp a b e (c a) (c b) (c e) u) (sv : ¬ Sp a b e (c a) (c b) (c e) v) :
    Trav St (Ly c s) u v ∨ Exceptional c s u v := by
  have hs : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
  rw [Ly_Q h] at hu hv ⊢
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have n := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  rcases lem3' h N hu hv huv su sv with k | ⟨k1, k2 | k2⟩ | ⟨k1, k2⟩
  · exact Or.inl k
  · -- (W1), first vertices
    rcases corner_nbrs h N (t := u a) (by omega) (by omega) with k | k
    · refine Or.inl ?_
      have e1 : P a b s (u a) 1 = u := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (u a) 1; rw [eq3 h]; omega
      have e2 : P a b s (u a + 2) 0 = v := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (u a + 2) 0; rw [eq3 h]; omega
      rwa [e1, e2] at k
    · exact Or.inr ⟨a, b, e, h, Or.inl (Or.inr (Or.inl ⟨⟨k.1, k.2.1, k.2.2.1⟩, k.2.2.2.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩))⟩
  · -- (W1), last vertices
    rcases corner_nbrs hs N.swap (t := u a) (by omega) (by omega) with k | k
    · refine Or.inl ?_
      have e1 : P a e s (u a) 1 = u := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) hs (u a) 1; rw [eq3 h]; omega
      have e2 : P a e s (u a + 2) 0 = v := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) hs (u a + 2) 0; rw [eq3 h]; omega
      rwa [e1, e2, Q_aeb h] at k
    · exact Or.inr ⟨a, e, b, hs, Or.inl (Or.inr (Or.inl ⟨⟨k.1, k.2.1, k.2.2.1⟩, k.2.2.2.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩))⟩
  · -- (W2)
    rcases k2 with ⟨c0, k | k⟩ | ⟨c0, k | k⟩
    · rcases w2 h N k.1 (u := u) (v := v) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ with r | r
      · exact Or.inl r
      · exact Or.inr ⟨a, b, e, h, Or.inl (Or.inl ⟨⟨r.1, r.2.1, r.2.2.1⟩, Or.inl ⟨r.2.2.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩)⟩
    · rcases w2 hs N.swap k.1 (u := u) (v := v) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ with r | r
      · rw [Q_aeb h] at r; exact Or.inl r
      · exact Or.inr ⟨a, e, b, hs, Or.inl (Or.inl ⟨⟨r.1, r.2.1, r.2.2.1⟩, Or.inl ⟨r.2.2.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩)⟩
    · obtain ⟨p1, p2, p3⟩ := cp_n (A := c a) (B := c b) (E := c e) h u; obtain ⟨q1, q2, q3⟩ := cp_n (A := c a) (B := c b) (E := c e) h v
      rcases w2 h N.cpl (by omega) (u := cp a b e (c a) (c b) (c e) v) (v := cp a b e (c a) (c b) (c e) u) ⟨by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ with r | r
      · exact Or.inl (sy (cpl h (by omega) r hv hu))
      · exact Or.inr ⟨a, b, e, h, Or.inr (Or.inl ⟨⟨r.1, r.2.1, r.2.2.1⟩, Or.inr ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩)⟩
    · obtain ⟨p1, p2, p3⟩ := cp_n (A := c a) (B := c b) (E := c e) h u; obtain ⟨q1, q2, q3⟩ := cp_n (A := c a) (B := c b) (E := c e) h v
      rcases w2 hs N.cpl.swap (by omega) (u := cp a b e (c a) (c b) (c e) v) (v := cp a b e (c a) (c b) (c e) u) ⟨by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ with r | r
      · rw [Q_aeb h] at r; exact Or.inl (sy (cpl h (by omega) r hv hu))
      · exact Or.inr ⟨a, e, b, hs, Or.inr (Or.inl ⟨⟨r.1, r.2.1, r.2.2.1⟩, Or.inr ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩)⟩

theorem Exceptional.symm {c : Fin 3 → ℕ} {u v : Fin 3 → ℕ} (k : Exceptional c s u v) : Exceptional c s v u := by
  obtain ⟨a, b, e, h, k⟩ := k; exact ⟨a, b, e, h, k.symm⟩

/-- all three coordinates are different -/
theorem step_diff (h : Dist a b e) {c : Fin 3 → ℕ} (N : Nm (c a) (c b) (c e) s) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (ha : u a ≠ v a) (hb : u b ≠ v b) (he : u e ≠ v e) (su : ¬ Sp a b e (c a) (c b) (c e) u) (sv : ¬ Sp a b e (c a) (c b) (c e) v) :
    Trav St (Ly c s) u v ∨ Exceptional c s u v := by
  by_cases k : u a < v a
  · exact step_lt h N hu hv k hb he su sv
  · rcases step_lt h N hv hu (by omega) hb.symm he.symm sv su with r | r
    · exact Or.inl (sy r)
    · exact Or.inr r.symm

/-- `u` and `v` agree in the coordinate `a`, and `u` is before `v` in their row -/
theorem agree_lt (h : Dist a b e) {c : Fin 3 → ℕ} (N : Nm (c a) (c b) (c e) s) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (ha : u a = v a) (hb : u b < v b) : Trav St (Ly c s) u v ∨ Corridor (Ly c s) u v ∨ Exceptional c s u v := by
  have h1 : Dist b a e := ⟨h.jl.symm, h.lk, h.jk⟩
  have h2 : Dist e a b := ⟨h.jk.symm, h.lk.symm, h.jl⟩
  have eQ : ∀ {A0 A1 B0 B1 E0 E1 : ℕ}, Q e a E0 E1 A0 A1 B0 B1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
    intros; ext z; rw [mem_Q h, mem_Q h2]; omega
  rw [Ly_Q h] at hu hv ⊢
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have n := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  have hne : u ≠ v := fun k => by rw [k] at hb; omega
  by_cases c0 : u a = 0
  · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 (s - 1 - c e)
    exact Or.inl (bot h hu hv c0 (by omega) hne ⟨P a b s 1 (s - 1 - c e), (mem_Q h).2 (by omega), by omega⟩)
  by_cases c1 : u a = c a
  · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 0 (s - c e)
    exact Or.inl (top h hu hv c1 (by omega) hne ⟨P a b s 0 (s - c e), (mem_Q h).2 (by omega), by omega⟩)
  -- one of them is not on the boundary
  have N1 : Nm (c b) (c a) (c e) s := ⟨n2, n1, n3, n5, n4, n6, by omega, n9, n8⟩
  have N2 : Nm (c e) (c a) (c b) s := ⟨n3, n1, n2, n6, n4, n5, by omega, by omega, n7⟩
  have inn : ∀ {x y : Fin 3 → ℕ}, x ∈ Q a b 0 (c a) 0 (c b) 0 (c e) s → y ∈ Q a b 0 (c a) 0 (c b) 0 (c e) s → x b ≠ y b → x e ≠ y e →
      (0 < x a ∧ x a < c a) ∧ (0 < x b ∧ x b < c b) ∧ 0 < x e ∧ x e < c e → Trav St (Q a b 0 (c a) 0 (c b) 0 (c e) s) x y := by
    intro x y hx hy xb xe xi
    by_cases k : Sp b a e (c b) (c a) (c e) y
    · have := step_in h2 N2 (u := x) (v := y) (by rwa [eQ]) (by rwa [eQ]) xe (by omega) (by unfold Sp at k ⊢; omega)
      rwa [eQ] at this
    · have := step_in h1 N1 (u := x) (v := y) (by rwa [Q_bae h]) (by rwa [Q_bae h]) xb (by omega) k
      rwa [Q_bae h] at this
  by_cases iu : (0 < u b ∧ u b < c b) ∧ 0 < u e ∧ u e < c e
  · exact Or.inl (inn hu hv (by omega) (by omega) ⟨by omega, iu⟩)
  by_cases iv : (0 < v b ∧ v b < c b) ∧ 0 < v e ∧ v e < c e
  · exact Or.inl (sy (inn hv hu (by omega) (by omega) ⟨by omega, iv⟩))
  -- the ends of their row
  have e1 : u b = s - u a - c e := by omega
  have e2 : v b = min (c b) (s - u a) := by omega
  by_cases c3 : s - u a - c e + 2 ≤ min (c b) (s - u a)
  · rcases ends_row h N (t := u a) (by omega) (by omega) c3 with k | k
    · refine Or.inl ?_
      have k1 : P a b s (u a) (s - u a - c e) = u := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (u a) (s - u a - c e); rw [eq3 h]; omega
      have k2 : P a b s (u a) (min (c b) (s - u a)) = v := by obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (u a) (min (c b) (s - u a)); rw [eq3 h]; omega
      rwa [k1, k2] at k
    · refine Or.inr (Or.inr ⟨a, b, e, h, ?_⟩)
      obtain ⟨k1, k2, k3⟩ := k
      have : c a = 2 ∨ c a = 3 := by omega
      rcases k3 with k3 | k3
      · refine Or.inl ?_
        rcases this with r | r
        · exact Or.inr (Or.inr (Or.inl ⟨⟨r, k1, k2⟩, Or.inl ⟨k3.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨r, k1, k2⟩, Or.inl ⟨k3.2, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩))
      · refine Or.inr ?_
        rcases this with r | r
        · exact Or.inr (Or.inr (Or.inl ⟨⟨r, k1, k2⟩, Or.inr ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨r, k1, k2⟩, Or.inr ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩⟩))
  · refine Or.inr (Or.inl ⟨a, ha, ?_, ?_, fun z hz hz' => ?_⟩)
    · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 0 (s - c e); exact ⟨P a b s 0 (s - c e), (mem_Q h).2 (by omega), by omega⟩
    · obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (c a) (s - c a - c e); exact ⟨P a b s (c a) (s - c a - c e), (mem_Q h).2 (by omega), by omega⟩
    · have := (mem_Q h).1 hz; rw [eq3 h, eq3 h]; omega

/-- **Three bins, a normalized layer**: two different vertices that are not a blocked pair are the ends of a Hamilton path. -/
theorem suff {c : Fin 3 → ℕ} (hc : Norm c s) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v) :
    Trav St (Ly c s) u v ∨ Corridor (Ly c s) u v ∨ Exceptional c s u v := by
  -- some capacity is one
  by_cases c1 : ∃ i, c i = 1
  · obtain ⟨i, hi⟩ := c1
    obtain ⟨p, q, h⟩ : ∃ p q, Dist i p q := by
      have : ∀ i : Fin 3, ∃ p q, i ≠ p ∧ i ≠ q ∧ p ≠ q := by decide
      obtain ⟨p, q, x, y, z⟩ := this i; exact ⟨p, q, x, y, z⟩
    rw [Ly_Q h, hi] at hu hv ⊢
    rcases cap_one h hu hv hne with k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
  push Not at c1
  have nm : ∀ {a b e}, Dist a b e → Nm (c a) (c b) (c e) s := fun {a b e} h => by
    have k1 := hc a; have k2 := hc b; have k3 := hc e; have l1 := c1 a; have l2 := c1 b; have l3 := c1 e
    rw [h.sum] at k1 k2 k3
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- the two vertices agree in a coordinate
  by_cases c2 : ∃ i, u i = v i
  · obtain ⟨i, hi⟩ := c2
    obtain ⟨p, q, h⟩ : ∃ p q, Dist i p q := by
      have : ∀ i : Fin 3, ∃ p q, i ≠ p ∧ i ≠ q ∧ p ≠ q := by decide
      obtain ⟨p, q, x, y, z⟩ := this i; exact ⟨p, q, x, y, z⟩
    have hu' := hu; have hv' := hv
    rw [Ly_Q h, mem_Q h] at hu' hv'
    by_cases k : u p < v p
    · exact agree_lt h (nm h) hu hv hi k
    · have : u p ≠ v p := fun k' => hne ((eq3 h).2 (by omega))
      rcases agree_lt h (nm h) hv hu hi.symm (by omega) with r | r | r
      · exact Or.inl (sy r)
      · exact Or.inr (Or.inl r.symm)
      · exact Or.inr (Or.inr r.symm)
  push Not at c2
  -- a coordinate that neither of them spoils
  have d1 : Dist (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have d2 : Dist (1 : Fin 3) 0 2 := ⟨by decide, by decide, by decide⟩
  have d3 : Dist (2 : Fin 3) 0 1 := ⟨by decide, by decide, by decide⟩
  have go : ∀ {a b e}, Dist a b e → ¬ Sp a b e (c a) (c b) (c e) u → ¬ Sp a b e (c a) (c b) (c e) v →
      Trav St (Ly c s) u v ∨ Corridor (Ly c s) u v ∨ Exceptional c s u v := fun h su sv => by
    rcases step_diff h (nm h) hu hv (c2 _) (c2 _) (c2 _) su sv with k | k
    · exact Or.inl k
    · exact Or.inr (Or.inr k)
  by_cases s1 : ¬ Sp 0 1 2 (c 0) (c 1) (c 2) u ∧ ¬ Sp 0 1 2 (c 0) (c 1) (c 2) v
  · exact go d1 s1.1 s1.2
  by_cases s2 : ¬ Sp 1 0 2 (c 1) (c 0) (c 2) u ∧ ¬ Sp 1 0 2 (c 1) (c 0) (c 2) v
  · exact go d2 s2.1 s2.2
  refine go d3 ?_ ?_ <;> (unfold Sp at s1 s2 ⊢; omega)

end ThreeBins
