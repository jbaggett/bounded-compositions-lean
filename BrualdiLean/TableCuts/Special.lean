/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.Walks

/-!
# Three bins by rows, part 3: two special positions (THREE_BINS_v2.md, Section 3), and a capacity one

* `cpl`: the complement map.
* `ends_a`, `ends_b`, `ends_c`, `ends_row`: Lemma 4, the ends of a row.
* `corner_long`, `corner_nbrs`: Lemma 5, two neighbors on the boundary.
* `cap_one`: the graphs with a capacity one.
-/

namespace ThreeBins

open Finset NaturalCut TableCuts

variable {a b e : Fin 3} {A B E s : ℕ}

/-! ### The complement map -/

/-- the complement of a vector -/
def cp (a b e : Fin 3) (A B E : ℕ) (z : Fin 3 → ℕ) : Fin 3 → ℕ := v3 a b (A - z a) (B - z b) (E - z e)

theorem cp_n (h : Dist a b e) (z : Fin 3 → ℕ) : cp a b e A B E z a = A - z a ∧ cp a b e A B E z b = B - z b ∧ cp a b e A B E z e = E - z e :=
  ⟨v3_a _ _ _, v3_b h _ _ _, v3_e h _ _ _⟩

theorem cpl (h : Dist a b e) (hs : s ≤ A + B + E) {x y : Fin 3 → ℕ}
    (t : Trav St (Q a b 0 A 0 B 0 E (A + B + E - s)) (cp a b e A B E x) (cp a b e A B E y)) (hx : x ∈ Q a b 0 A 0 B 0 E s)
    (hy : y ∈ Q a b 0 A 0 B 0 E s) : Trav St (Q a b 0 A 0 B 0 E s) x y := by
  have cc : ∀ z ∈ Q a b 0 A 0 B 0 E s, cp a b e A B E (cp a b e A B E z) = z := fun z hz => by
    have hz' := (mem_Q h).1 hz
    obtain ⟨p1, p2, p3⟩ := cp_n (A := A) (B := B) (E := E) h z
    obtain ⟨q1, q2, q3⟩ := cp_n (A := A) (B := B) (E := E) h (cp a b e A B E z)
    rw [eq3 h]; omega
  have t' := t.image (s := St) (cp a b e A B E) (fun z hz w hw k => ?_) (fun z hz w hw k => ?_)
  · rw [cc x hx, cc y hy] at t'
    refine t'.congr (Set.ext fun z => ?_)
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := (mem_Q h).1 hw
      obtain ⟨p1, p2, p3⟩ := cp_n (A := A) (B := B) (E := E) h w
      rw [mem_Q h]; omega
    · intro hz
      have hz' := (mem_Q h).1 hz
      obtain ⟨p1, p2, p3⟩ := cp_n (A := A) (B := B) (E := E) h z
      exact ⟨_, (mem_Q h).2 (by omega), cc z hz⟩
  · have hz' := (mem_Q h).1 hz; have hw' := (mem_Q h).1 hw
    obtain ⟨p1, p2, p3⟩ := cp_n (A := A) (B := B) (E := E) h z
    obtain ⟨q1, q2, q3⟩ := cp_n (A := A) (B := B) (E := E) h w
    have k' := (eq3 h).1 k
    rw [eq3 h]; omega
  · have hz' := (mem_Q h).1 hz; have hw' := (mem_Q h).1 hw
    obtain ⟨p1, p2, p3⟩ := cp_n (A := A) (B := B) (E := E) h z
    obtain ⟨q1, q2, q3⟩ := cp_n (A := A) (B := B) (E := E) h w
    have k' := st_num h k
    exact st3 h (by omega) (by omega) (by omega)

theorem Nm.cpl (N : Nm A B E s) : Nm A B E (A + B + E - s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  exact ⟨n1, n2, n3, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Lemma 4 -/

/-- a vertex given by row and column -/
def P (a b : Fin 3) (s t y : ℕ) : Fin 3 → ℕ := v3 a b t y (s - t - y)

theorem P_n (h : Dist a b e) (t y : ℕ) : P a b s t y a = t ∧ P a b s t y b = y ∧ P a b s t y e = s - t - y := ⟨v3_a _ _ _, v3_b h _ _ _, v3_e h _ _ _⟩

theorem P_mem (h : Dist a b e) {t y A0 A1 B0 B1 E0 E1 : ℕ} (hk : t + y ≤ s) (k : (A0 ≤ t ∧ t ≤ A1) ∧ (B0 ≤ y ∧ y ≤ B1) ∧ E0 ≤ s - t - y ∧ s - t - y ≤ E1) :
    P a b s t y ∈ Q a b A0 A1 B0 B1 E0 E1 s := by
  obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t y; rw [mem_Q h]; omega

theorem P_st (h : Dist a b e) {t y t' y' : ℕ} (h1 : t + y ≤ s) (h2 : t' + y' ≤ s)
    (k : (t' = t ∧ (y' = y + 1 ∨ y = y' + 1)) ∨ (t' = t + 1 ∧ (y' = y ∨ y = y' + 1)) ∨ (t = t' + 1 ∧ (y' = y ∨ y' = y + 1))) :
    St (P a b s t y) (P a b s t' y') := by
  obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t y; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t' y'
  exact st3 h (by omega) (by omega) (by omega)

/-- a piece of a row -/
theorem seg (h : Dist a b e) {t y y' : ℕ} (h1 : y ≤ y') (h2 : t + y' ≤ s) :
    Trav St (Q a b t t y y' 0 s s) (P a b s t y) (P a b s t y') := by
  obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t y; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t y'
  exact row h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega) (by omega)

theorem sy {X : Set (Fin 3 → ℕ)} {x y : Fin 3 → ℕ} (t : Trav St X x y) : Trav St X y x := t.symm fun _ _ k => k.symm

/-- **Lemma 4 (a)**: at least two rows below and above. -/
theorem ends_a (h : Dist a b e) (N : Nm A B E s) {t : ℕ} (h1 : 2 ≤ t) (h2 : t + 2 ≤ A) (hL : s - t - E + 2 ≤ min B (s - t)) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s t (s - t - E)) (P a b s t (min B (s - t))) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  set l := s - t - E with hl
  set r := min B (s - t) with hr
  have full : ∀ t y, t ≤ A → y ≤ B → t + y ≤ s → s - t - y ≤ E → P a b s t y ∈ Q a b 0 A 0 B 0 E s := fun t y k1 k2 k3 k4 => P_mem h k3 (by omega)
  have t1 := covL' h hN (full (t - 1) (s - (t - 1) - E) (by omega) (by omega) (by omega) (by omega)) (full (t - 1) (l + 2) (by omega) (by omega) (by omega) (by omega))
    (by rw [(P_n h _ _).1]; omega) (by rw [(P_n h _ _).1, (P_n h _ _).1]) (fun k => by
      have := congrFun k b; rw [(P_n h _ _).2.1, (P_n h _ _).2.1] at this; omega)
  have t3 := covU' h hN (v := P a b s (t + 1) (min B (s - (t + 1)))) (q := P a b s (t + 1) (r - 2)) (full _ _ (by omega) (by omega) (by omega) (by omega))
    (full _ _ (by omega) (by omega) (by omega) (by omega)) (by rw [(P_n h _ _).1]; omega) (by rw [(P_n h _ _).1, (P_n h _ _).1]) (fun k => by
      have := congrFun k b; rw [(P_n h _ _).2.1, (P_n h _ _).2.1] at this; omega)
  rw [(P_n h _ _).1] at t1 t3
  have t2 := seg (s := s) h (t := t) (y := l + 1) (y' := r - 1) (by omega) (by omega)
  have j1 := glue (P := {z | (z ∈ Q a b 0 (t - 1) 0 B 0 E s ∨ z = P a b s t l)}) (Trav.single St (P a b s t l)) (P_st h (by omega) (by omega) (by omega)) t1
    (by rintro z rfl; rw [mem_Q h, (P_n h _ _).1]; omega) (fun z => by simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]; tauto)
  have j2 := glue (P := Q a b 0 t 0 B 0 E s \ {P a b s t r}) j1 (P_st h (by omega) (by omega) (by omega)) t2
    (fun z hz => by
      obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t l
      simp only [Set.mem_setOf_eq] at hz; rw [mem_Q h, eq3 h] at hz; rw [mem_Q h]; omega)
    (fun z => by
      obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t l; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t r
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_setOf_eq]; rw [mem_Q h, mem_Q h, mem_Q h, eq3 h, eq3 h]; omega)
  have j3 := glue (P := Q a b 0 A 0 B 0 E s \ {P a b s t r}) j2 (P_st h (by omega) (by omega) (by omega)) t3
    (fun z hz => by simp only [Set.mem_sdiff] at hz; rw [mem_Q h] at hz; rw [mem_Q h]; omega)
    (fun z => by
      obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t r
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]; rw [mem_Q h, mem_Q h, mem_Q h, eq3 h]; omega)
  refine glue j3 (P_st h (by omega) (by omega) (by omega)) (Trav.single St (P a b s t r)) (fun z hz => by simp only [Set.mem_sdiff] at hz; exact hz.2) fun z => ?_
  have m := full t r (by omega) (by omega) (by omega) (by omega)
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro k; by_cases c : z = P a b s t r
    · exact Or.inr c
    · exact Or.inl ⟨k, c⟩
  · rintro (k | rfl)
    · exact k.1
    · exact m

/-- the parts of a path one after another, all as sets given by a condition -/
theorem fin {X Y : Set (Fin 3 → ℕ)} {x y : Fin 3 → ℕ} (t : Trav St X x y) (hh : ∀ z, z ∈ X ↔ z ∈ Y) : Trav St Y x y := Trav.congr_iff t hh

/-- two disjoint parts and a step -/
theorem ap {X Y : Set (Fin 3 → ℕ)} {x p q y : Fin 3 → ℕ} (t1 : Trav St X x p) (st : St p q) (t2 : Trav St Y q y) (hd : ∀ z ∈ X, z ∉ Y) :
    Trav St (X ∪ Y) x y := t1.append st t2 (Set.disjoint_left.2 hd)

theorem en_P (h : Dist a b e) (σ : Bool) (t : ℕ) : en a b B E s σ t = P a b s t (eb B E s σ t) := rfl

set_option maxHeartbeats 1600000 in
/-- **Lemma 4 (b)**: the row below is the first one and is longer. -/
theorem ends_b (h : Dist a b e) (N : Nm A s s s) (h4 : 4 ≤ s) :
    Trav St (Q a b 0 A 0 s 0 s s) (P a b s 1 0) (P a b s 1 (s - 1)) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  have full : ∀ t y, t ≤ A → t + y ≤ s → P a b s t y ∈ Q a b 0 A 0 s 0 s s := fun t y k1 k2 => P_mem h k2 (by omega)
  -- the first four vertices
  have t1 : Trav St (Q a b 0 1 0 1 0 s s) (P a b s 1 0) (P a b s 1 1) := by
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 0; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h 1 1
    exact strip2 h (r := 0) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega)
  -- the rows above
  have t2 : Trav St (Q a b 2 A 0 s 0 s s) (P a b s 2 0) (P a b s 2 (s - 2)) := by
    have := covU h hN (v := P a b s 2 (s - 2)) (σ := false) (full _ _ (by omega) (by omega)) (by rw [(P_n h _ _).1]; omega)
      (fun k => by rw [(P_n h _ _).1] at k; unfold End; rw [(P_n h _ _).2.1, eb_t, ← k]; omega)
      (Or.inl (by rw [(P_n h _ _).2.1, (P_n h _ _).1, eb_f]; omega))
    rw [(P_n h _ _).1, en_P h, eb_f, show s - 2 - s = 0 by omega] at this; exact this
  have t3 := sy (seg (s := s) h (t := 1) (y := 2) (y' := s - 2) (by omega) (by omega))
  have t4 := seg (s := s) h (t := 0) (y := 2) (y' := s) (by omega) (by omega)
  obtain ⟨q1, q2, q3⟩ := P_n (s := s) h 1 (s - 1)
  refine fin (ap (ap (ap (ap t1 (P_st h (by omega) (by omega) (by omega)) t2 ?_) (P_st h (by omega) (by omega) (by omega)) t3 ?_)
    (P_st h (by omega) (by omega) (by omega)) t4 ?_) (P_st h (by omega) (by omega) (by omega)) (Trav.single St (P a b s 1 (s - 1))) ?_) ?_
  · intro z; rw [mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, mem_Q h, mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, Set.mem_union, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega

set_option maxHeartbeats 1600000 in
/-- **Lemma 4 (c)**: `t = 1`, and the last vertices of the rows `0` and `1` are in the same column. -/
theorem ends_c (h : Dist a b e) (N : Nm A B E s) (hB : B < s) (hL : s - 1 - E + 2 ≤ B) (hx : A = 2 → ¬ (s = A + B ∧ s = A + E)) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s 1 (s - 1 - E)) (P a b s 1 B) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  have full : ∀ t y, t ≤ A → y ≤ B → t + y ≤ s → s - t - y ≤ E → P a b s t y ∈ Q a b 0 A 0 B 0 E s := fun t y k1 k2 k3 k4 => P_mem h k3 (by omega)
  have o := seg (s := s) h (t := 0) (y := s - E) (y' := B) (by omega) (by omega)
  have p := seg (s := s) h (t := 1) (y := s - 1 - E + 1) (y' := B - 1) (by omega) (by omega)
  obtain ⟨p1, p2, p3⟩ := P_n (s := s) h 1 (s - 1 - E); obtain ⟨q1, q2, q3⟩ := P_n (s := s) h 1 B
  by_cases c : A = 2 ∧ s - 2 - E ≠ s - 1 - E
  · -- three rows, the other way round
    have e1 : B = s - 1 := by have := hx c.1; omega
    have u := seg (s := s) h (t := 2) (y := s - 2 - E) (y' := min B (s - 2)) (by omega) (by omega)
    refine sy (fin (ap (ap (ap (ap (Trav.single St (P a b s 1 B)) (P_st h (by omega) (by omega) (by omega)) (sy o) ?_) (P_st h (by omega) (by omega) (by omega)) p ?_)
      (P_st h (by omega) (by omega) (by omega)) (sy u) ?_) (P_st h (by omega) (by omega) (by omega)) (Trav.single St (P a b s 1 (s - 1 - E))) ?_) ?_)
    · intro z; rw [Set.mem_singleton_iff, eq3 h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega
  · have u : Trav St (Q a b 2 A 0 B 0 E s) (P a b s 2 (s - 1 - E)) (P a b s 2 (min B (s - 2))) := by
      by_cases c' : A = 2
      · have := seg (s := s) h (t := 2) (y := s - 1 - E) (y' := min B (s - 2)) (by omega) (by omega)
        refine fin this fun z => ?_; rw [mem_Q h, mem_Q h]; omega
      · have := covU' h hN (v := P a b s 2 (min B (s - 2))) (q := P a b s 2 (s - 1 - E)) (full _ _ (by omega) (by omega) (by omega) (by omega))
          (full _ _ (by omega) (by omega) (by omega) (by omega)) (by rw [(P_n h _ _).1]; omega) (by rw [(P_n h _ _).1, (P_n h _ _).1]) (fun k => by
            have := congrFun k b; rw [(P_n h _ _).2.1, (P_n h _ _).2.1] at this; omega)
        rwa [(P_n h _ _).1] at this
    refine fin (ap (ap (ap (ap (Trav.single St (P a b s 1 (s - 1 - E))) (P_st h (by omega) (by omega) (by omega)) o ?_) (P_st h (by omega) (by omega) (by omega)) (sy p) ?_)
      (P_st h (by omega) (by omega) (by omega)) u ?_) (P_st h (by omega) (by omega) (by omega)) (Trav.single St (P a b s 1 B)) ?_) ?_
    · intro z; rw [Set.mem_singleton_iff, eq3 h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_singleton_iff, eq3 h, mem_Q h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h, mem_Q h]; omega
    · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h, mem_Q h, mem_Q h]; omega

set_option maxHeartbeats 1600000 in
/-- Lemma 4 for `t = 1` -/
theorem ends_one (h : Dist a b e) (N : Nm A B E s) (hL : s - 1 - E + 2 ≤ min B (s - 1)) (hx : A = 2 → ¬ (s = A + B ∧ s = A + E)) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s 1 (s - 1 - E)) (P a b s 1 (min B (s - 1))) ∨ (s = 3 ∧ B = 3 ∧ E = 3) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  by_cases c1 : B < s
  · rw [show min B (s - 1) = B by omega]; exact Or.inl (ends_c h hN c1 (by omega) hx)
  obtain rfl : B = s := by omega
  rw [show min B (B - 1) = B - 1 by omega]
  by_cases c2 : E < B
  · -- the same with the two other coordinates exchanged
    have h' : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
    have := sy (ends_c h' hN.swap c2 (by omega) fun k k' => hx k ⟨k'.2, k'.1⟩)
    rw [Q_aeb h] at this
    have e1 : P a e B 1 E = P a b B 1 (B - 1 - E) := by
      obtain ⟨p1, p2, p3⟩ := P_n (s := B) h' 1 E; obtain ⟨q1, q2, q3⟩ := P_n (s := B) h 1 (B - 1 - E); rw [eq3 h]; omega
    have e2 : P a e B 1 (B - 1 - B) = P a b B 1 (B - 1) := by
      obtain ⟨p1, p2, p3⟩ := P_n (s := B) h' 1 (B - 1 - B); obtain ⟨q1, q2, q3⟩ := P_n (s := B) h 1 (B - 1); rw [eq3 h]; omega
    rw [e1, e2] at this; exact Or.inl this
  · obtain rfl : E = B := by omega
    by_cases c3 : 4 ≤ E
    · rw [show E - 1 - E = 0 by omega]; exact Or.inl (ends_b h hN c3)
    · exact Or.inr (by omega)

set_option maxHeartbeats 1600000 in
/-- **Lemma 4 (the ends of a row)**, with at least three vertices. -/
theorem ends_row (h : Dist a b e) (N : Nm A B E s) {t : ℕ} (h1 : 1 ≤ t) (h2 : t < A) (hL : s - t - E + 2 ≤ min B (s - t)) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s t (s - t - E)) (P a b s t (min B (s - t))) ∨
      (B = 3 ∧ E = 3 ∧ ((t = 1 ∧ s = 3) ∨ (t + 1 = A ∧ s = A + 3))) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  by_cases c1 : 2 ≤ t ∧ t + 2 ≤ A
  · exact Or.inl (ends_a h hN c1.1 c1.2 hL)
  by_cases c2 : t = 1 ∧ (A = 2 → ¬ (s = A + B ∧ s = A + E))
  · obtain ⟨rfl, c2⟩ := c2
    rcases ends_one h hN hL c2 with k | k
    · exact Or.inl k
    · exact Or.inr ⟨k.2.1, k.2.2, Or.inl ⟨rfl, k.1⟩⟩
  -- the complement
  have c3 : t + 1 = A := by by_contra k; exact c2 ⟨by omega, fun k' => by omega⟩
  have m1 : P a b s t (s - t - E) ∈ Q a b 0 A 0 B 0 E s := P_mem h (by omega) (by omega)
  have m2 : P a b s t (min B (s - t)) ∈ Q a b 0 A 0 B 0 E s := P_mem h (by omega) (by omega)
  obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t (s - t - E); obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t (min B (s - t))
  rcases ends_one h hN.cpl (by omega) (fun k1 k2 => c2 ⟨by omega, fun k3 => by omega⟩) with k | k
  · refine Or.inl (sy (cpl h (by omega) ?_ m2 m1))
    have e1 : cp a b e A B E (P a b s t (min B (s - t))) = P a b (A + B + E - s) 1 (A + B + E - s - 1 - E) := by
      obtain ⟨r1, r2, r3⟩ := cp_n (A := A) (B := B) (E := E) h (P a b s t (min B (s - t)))
      obtain ⟨s1, s2, s3⟩ := P_n (s := A + B + E - s) h 1 (A + B + E - s - 1 - E); rw [eq3 h]; omega
    have e2 : cp a b e A B E (P a b s t (s - t - E)) = P a b (A + B + E - s) 1 (min B (A + B + E - s - 1)) := by
      obtain ⟨r1, r2, r3⟩ := cp_n (A := A) (B := B) (E := E) h (P a b s t (s - t - E))
      obtain ⟨s1, s2, s3⟩ := P_n (s := A + B + E - s) h 1 (min B (A + B + E - s - 1)); rw [eq3 h]; omega
    rw [e1, e2]; exact k
  · exact Or.inr ⟨k.2.1, k.2.2, Or.inr ⟨c3, by omega⟩⟩

/-! ### Lemma 5 -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 5**, the case `B ≥ 3` -/
theorem corner_long (h : Dist a b e) (N : Nm A B E s) {t : ℕ} (ht : t + 2 ≤ A) (hs : s = t + 1 + E) (hB : 3 ≤ B) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s t 1) (P a b s (t + 2) 0) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  have h' : Dist b a e := ⟨h.jl.symm, h.lk, h.jk⟩
  -- along `b = 0` away from `v`, and back along `b = 1`
  have r0 : Trav St (Q a b (t + 2) A 0 0 0 E s) (P a b s (t + 2) 0) (P a b s A 0) := by
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (t + 2) 0; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h A 0
    have := row h' (t := 0) (B0 := t + 2) (B1 := A) (E0 := 0) (E1 := E) ((mem_Q h').2 (by omega)) ((mem_Q h').2 (by omega))
      (x := P a b s (t + 2) 0) (y := P a b s A 0) (s := s) (by omega) (by omega)
    rwa [Q_bae h] at this
  have r1 : Trav St (Q a b (t + 2) A 1 1 0 E s) (P a b s (t + 2) 1) (P a b s (min A (s - 1)) 1) := by
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (t + 2) 1; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h (min A (s - 1)) 1
    have := row h' (t := 1) (B0 := t + 2) (B1 := A) (E0 := 0) (E1 := E) ((mem_Q h').2 (by omega)) ((mem_Q h').2 (by omega))
      (x := P a b s (t + 2) 1) (y := P a b s (min A (s - 1)) 1) (s := s) (by omega) (by omega)
    rwa [Q_bae h] at this
  -- all vertices with `b ≥ 2`
  have r2 : Trav St (Q a b 0 A 2 B 0 E s) (P a b s (t + 1) 2) (P a b s t 2) := by
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (t + 1) 2; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h t 2; obtain ⟨o1, o2, o3⟩ := P_n (s := s) h t 3
    have := bot h' (A0 := 2) (A1 := B) (B0 := 0) (B1 := A) (E0 := 0) (E1 := E) (s := s) (x := P a b s (t + 1) 2) (y := P a b s t 2)
      ((mem_Q h').2 (by omega)) ((mem_Q h').2 (by omega)) p2 q2 (fun k => by have := (eq3 h).1 k; omega) ⟨P a b s t 3, (mem_Q h').2 (by omega), by omega⟩
    rwa [Q_bae h] at this
  obtain ⟨g1, g2, g3⟩ := P_n (s := s) h (t + 1) 1; obtain ⟨w1, w2, w3⟩ := P_n (s := s) h (t + 1) 0; obtain ⟨u1, u2, u3⟩ := P_n (s := s) h t 1
  have r3 : Trav St {P a b s (t + 1) 1, P a b s (t + 1) 0, P a b s t 1} (P a b s (t + 1) 1) (P a b s t 1) :=
    trav_three (fun k => by have := (eq3 h).1 k; omega) (fun k => by have := (eq3 h).1 k; omega) (fun k => by have := (eq3 h).1 k; omega)
      (P_st h (by omega) (by omega) (by omega)) (P_st h (by omega) (by omega) (by omega))
  refine sy (fin (ap (ap (ap r0 (P_st h (by omega) (by omega) (by omega)) (sy r1) ?_) (P_st h (by omega) (by omega) (by omega)) r2 ?_)
    (P_st h (by omega) (by omega) (by omega)) r3 ?_) ?_)
  · intro z; rw [mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, mem_Q h, mem_Q h, mem_Q h]; omega
  · intro z; rw [Set.mem_union, Set.mem_union, mem_Q h, mem_Q h, mem_Q h, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff, eq3 h, eq3 h, eq3 h]; omega
  · intro z; rw [Set.mem_union, Set.mem_union, Set.mem_union, mem_Q h, mem_Q h, mem_Q h, mem_Q h, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq3 h, eq3 h, eq3 h]; omega

/-- **Lemma 5**, the case `t = 0`: `u` and its neighbor are the only vertices with the largest value of `e` -/
theorem corner_short (h : Dist a b e) (N : Nm A B E s) (hs : s = 1 + E) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s 0 1) (P a b s 2 0) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  have h' : Dist e a b := ⟨h.jk.symm, h.lk.symm, h.jl⟩
  have eQ : ∀ {A0 A1 B0 B1 E0 E1 : ℕ}, Q e a E0 E1 A0 A1 B0 B1 s = Q a b A0 A1 B0 B1 E0 E1 s := by
    intros; ext z; rw [mem_Q h, mem_Q h']; omega
  obtain ⟨g1, g2, g3⟩ := P_n (s := s) h 1 1; obtain ⟨w1, w2, w3⟩ := P_n (s := s) h 1 0; obtain ⟨u1, u2, u3⟩ := P_n (s := s) h 0 1
  obtain ⟨v1, v2, v3'⟩ := P_n (s := s) h 2 0
  have r2 : Trav St (Q a b 0 A 0 B 0 (E - 1) s) (P a b s 1 1) (P a b s 2 0) := by
    obtain ⟨o1, o2, o3⟩ := P_n (s := s) h 2 1
    have := top h' (A0 := 0) (A1 := E - 1) (B0 := 0) (B1 := A) (E0 := 0) (E1 := B) (s := s) (x := P a b s 1 1) (y := P a b s 2 0)
      ((mem_Q h').2 (by omega)) ((mem_Q h').2 (by omega)) (by omega) (by omega) (fun k => by have := (eq3 h).1 k; omega)
      ⟨P a b s 2 1, (mem_Q h').2 (by omega), by omega⟩
    rwa [eQ] at this
  refine fin (ap (trav_pair (fun k => by have := (eq3 h).1 k; omega) (P_st h (t := 0) (y := 1) (t' := 1) (y' := 0) (by omega) (by omega) (by omega)))
    (P_st h (by omega) (by omega) (by omega)) r2 ?_) ?_
  · rintro z (rfl | rfl) <;> rw [mem_Q h] <;> omega
  · intro z; rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h]; omega

/-- **Lemma 5 (two neighbors on the boundary)**. -/
theorem corner_nbrs (h : Dist a b e) (N : Nm A B E s) {t : ℕ} (ht : t + 2 ≤ A) (hs : s = t + 1 + E) :
    Trav St (Q a b 0 A 0 B 0 E s) (P a b s t 1) (P a b s (t + 2) 0) ∨ (A = 4 ∧ B = 2 ∧ E = 2 ∧ t = 1 ∧ s = 4) := by
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  by_cases c1 : 3 ≤ B
  · exact Or.inl (corner_long h hN ht hs c1)
  by_cases c0 : t = 0
  · subst c0; exact Or.inl (corner_short h hN (by omega))
  by_cases c2 : 3 ≤ E ∨ A = 3
  · -- the complement, with the two other coordinates exchanged
    have h' : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
    have N' := hN.cpl.swap
    have m1 : P a b s t 1 ∈ Q a b 0 A 0 B 0 E s := P_mem h (by omega) (by omega)
    have m2 : P a b s (t + 2) 0 ∈ Q a b 0 A 0 B 0 E s := P_mem h (by omega) (by omega)
    have key : Trav St (Q a e 0 A 0 E 0 B (A + B + E - s)) (P a e (A + B + E - s) (A - t - 2) 1) (P a e (A + B + E - s) (A - t - 2 + 2) 0) := by
      rcases c2 with c2 | c2
      · exact corner_long h' N' (by omega) (by omega) c2
      · have e0 : A - t - 2 = 0 := by omega
        rw [e0]; exact corner_short h' N' (by omega)
    rw [Q_aeb h] at key
    refine Or.inl (sy (cpl h (by omega) ?_ m2 m1))
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h t 1; obtain ⟨q1, q2, q3⟩ := P_n (s := s) h (t + 2) 0
    have e1 : cp a b e A B E (P a b s (t + 2) 0) = P a e (A + B + E - s) (A - t - 2) 1 := by
      obtain ⟨r1, r2, r3⟩ := cp_n (A := A) (B := B) (E := E) h (P a b s (t + 2) 0)
      obtain ⟨s1, s2, s3⟩ := P_n (s := A + B + E - s) h' (A - t - 2) 1; rw [eq3 h]; omega
    have e2 : cp a b e A B E (P a b s t 1) = P a e (A + B + E - s) (A - t - 2 + 2) 0 := by
      obtain ⟨r1, r2, r3⟩ := cp_n (A := A) (B := B) (E := E) h (P a b s t 1)
      obtain ⟨s1, s2, s3⟩ := P_n (s := A + B + E - s) h' (A - t - 2 + 2) 0; rw [eq3 h]; omega
    rw [e1, e2]; exact key
  · exact Or.inr (by omega)

end ThreeBins
