/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.Rows

/-!
# Three bins by rows, part 2: walks (THREE_BINS_v2.md, Section 2)

The capacities are `A`, `B`, `E` in the view `Dist a b e`, normalized (`Nm`).  `eb σ t` is the column of the first (`σ = false`) or
last (`σ = true`) vertex of the row `t`, and `en σ t` is this vertex.

* `strip2`: Lemma 1 for two consecutive rows, one end at an end of the strip.
* `mid`: the walk through some rows from end to end; `zig`: two rows, leaving on the other side.
* `covL`, `covU`: rule (7).
* `lem3`: Lemma 3.
-/

namespace ThreeBins

open Finset NaturalCut TableCuts

variable {a b e : Fin 3} {A B E s : ℕ}

/-- normalized capacities, all at least two -/
structure Nm (A B E s : ℕ) : Prop where
  a2 : 2 ≤ A
  b2 : 2 ≤ B
  e2 : 2 ≤ E
  a : A ≤ s
  b : B ≤ s
  e : E ≤ s
  ab : s ≤ A + B
  ae : s ≤ A + E
  be : s ≤ B + E

/-- the column of the first or last vertex of row `t` -/
def eb (B E s : ℕ) (σ : Bool) (t : ℕ) : ℕ := if σ then min B (s - t) else s - t - E

/-- the first or last vertex of row `t` -/
def en (a b : Fin 3) (B E s : ℕ) (σ : Bool) (t : ℕ) : Fin 3 → ℕ := v3 a b t (eb B E s σ t) (s - t - eb B E s σ t)

theorem en_a (σ : Bool) (t : ℕ) : en a b B E s σ t a = t := v3_a _ _ _
theorem en_b (h : Dist a b e) (σ : Bool) (t : ℕ) : en a b B E s σ t b = eb B E s σ t := v3_b h _ _ _
theorem en_e (h : Dist a b e) (σ : Bool) (t : ℕ) : en a b B E s σ t e = s - t - eb B E s σ t := v3_e h _ _ _
theorem eb_f (t : ℕ) : eb B E s false t = s - t - E := rfl
theorem eb_t (t : ℕ) : eb B E s true t = min B (s - t) := rfl

/-- all facts on `en` in numbers -/
theorem en_n (h : Dist a b e) (N : Nm A B E s) {σ : Bool} {t : ℕ} (ht : t ≤ A) : en a b B E s σ t a = t ∧
    en a b B E s σ t b = eb B E s σ t ∧ en a b B E s σ t e = s - t - eb B E s σ t ∧ eb B E s σ t ≤ B ∧ eb B E s σ t ≤ s - t ∧
    s - t - eb B E s σ t ≤ E ∧ t ≤ s ∧ s - t - E ≤ eb B E s σ t ∧ eb B E s σ t ≤ min B (s - t) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  refine ⟨en_a _ _, en_b h _ _, en_e h _ _, ?_⟩
  cases σ
  · rw [eb_f]; omega
  · rw [eb_t]; omega

theorem en_step (h : Dist a b e) (N : Nm A B E s) (σ : Bool) {t : ℕ} (ht : t + 1 ≤ A) : St (en a b B E s σ t) (en a b B E s σ (t + 1)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := en_n h N (σ := σ) (t := t) (by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := σ) (t := t + 1) ht
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  cases σ
  · rw [eb_f] at p2 p3 p4 p5 p6 q2 q3 q4 q5 q6; exact st3 h (by omega) (by omega) (by omega)
  · rw [eb_t] at p2 p3 p4 p5 p6 q2 q3 q4 q5 q6; exact st3 h (by omega) (by omega) (by omega)

/-- a row from end to end -/
theorem row_en (h : Dist a b e) (N : Nm A B E s) (σ : Bool) {t : ℕ} (ht : t ≤ A) :
    Trav St (Q a b t t 0 B 0 E s) (en a b B E s σ t) (en a b B E s (!σ) t) := by
  have key : Trav St (Q a b t t 0 B 0 E s) (en a b B E s false t) (en a b B E s true t) := by
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := en_n h N (σ := false) ht
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := true) ht
    rw [eb_f] at p2 p3 p4 p5 p6; rw [eb_t] at q2 q3 q4 q5 q6
    exact row h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (by omega) (by omega)
  cases σ
  · exact key
  · exact key.symm fun _ _ k => k.symm

/-- the side on which a walk leaves the last of `n + 1` rows -/
def fl (σ : Bool) (n : ℕ) : Bool := if n % 2 = 0 then !σ else σ

theorem fl_succ (σ : Bool) (n : ℕ) : fl σ (n + 1) = !(fl σ n) := by
  unfold fl
  by_cases k : n % 2 = 0
  · rw [if_pos k, if_neg (show ¬ (n + 1) % 2 = 0 by omega), Bool.not_not]
  · rw [if_neg k, if_pos (show (n + 1) % 2 = 0 by omega)]

/-- **A walk** through the rows `t, …, t + n`, from end to end. -/
theorem mid (h : Dist a b e) (N : Nm A B E s) (σ : Bool) {t : ℕ} : ∀ n, t + n ≤ A →
    Trav St (Q a b t (t + n) 0 B 0 E s) (en a b B E s σ t) (en a b B E s (fl σ n) (t + n)) := by
  intro n
  induction n with
  | zero => intro ht; exact row_en h N σ ht
  | succ n ih =>
    intro ht
    rw [fl_succ]
    refine glue (ih (by omega)) (en_step h N _ (t := t + n) (by omega)) (row_en h N _ (t := t + n + 1) (by omega)) ?_ ?_
    · intro z; rw [mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega

/-- **Lemma 1** for the strip of two rows, `y` at an end of the strip. -/
theorem strip2 (h : Dist a b e) {r B0 B1 E0 E1 : ℕ} {x y : Fin 3 → ℕ} (hx : x ∈ Q a b r (r + 1) B0 B1 E0 E1 s)
    (hy : y ∈ Q a b r (r + 1) B0 B1 E0 E1 s) (hne : x ≠ y)
    (hend : (y b = B0 ∧ y a = r) ∨ (y e = E1 ∧ (y a = r + 1 ∨ (y b = B0 ∧ y a = r))) ∨ (y b = B1 ∧ y a = r + 1) ∨
      (y e = E0 ∧ (y a = r ∨ (y b = B1 ∧ y a = r + 1)))) : Trav St (Q a b r (r + 1) B0 B1 E0 E1 s) x y := by
  have hx' := (mem_Q h).1 hx; have hy' := (mem_Q h).1 hy
  set w := v3 a b r B0 E0 with hw
  have w1 : w a = r := v3_a _ _ _
  have w2 : w b = B0 := v3_b h _ _ _
  have w3 : w e = E0 := v3_e h _ _ _
  set c := v3 a b 1 (B1 - B0) (E1 - E0) with hc
  have c1 : c a = 1 := v3_a _ _ _
  have c2 : c b = B1 - B0 := v3_b h _ _ _
  have c3 : c e = E1 - E0 := v3_e h _ _ _
  have t := strip_all h (c := c) (y := fun i => x i - w i) (y' := fun i => y i - w i) c1
    ((all3 h).2 (by omega)) ((all3 h).2 (by omega)) (by rw [h.sum, h.sum]; omega)
    (fun k => hne ((eq3 h).2 (by have k1 := congrFun k a; have k2 := congrFun k b; have k3 := congrFun k e; omega)))
    (by omega)
  unfold Ex at t
  have t' := trav_shift t w
  have e1 : ((fun i => x i - w i) + w : Fin 3 → ℕ) = x := (eq3 h).2 (by simp only [Pi.add_apply]; omega)
  have e2 : ((fun i => y i - w i) + w : Fin 3 → ℕ) = y := (eq3 h).2 (by simp only [Pi.add_apply]; omega)
  rw [e1, e2] at t'
  refine Trav.congr_iff t' fun z => ?_
  rw [mem_Bx3 h, mem_Q h, h.sum, h.sum]; simp only [Pi.add_apply]; omega

/-- **Two rows by a zigzag**: the walk leaves on the other side than usual. -/
theorem zig_f (h : Dist a b e) (N : Nm A B E s) {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < A) :
    Trav St (Q a b r (r + 1) 0 B 0 E s) (en a b B E s false r) (en a b B E s true (r + 1)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := en_n h N (σ := false) (t := r) (by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := true) (t := r + 1) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  rw [eb_f] at p2 p3 p4 p5 p6; rw [eb_t] at q2 q3 q4 q5 q6
  set x := en a b B E s false r
  set y := en a b B E s true (r + 1)
  by_cases c : s - r - E = 0
  · -- the first vertex is an end of the strip
    exact (strip2 h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) (fun k => by have := (eq3 h).1 k; omega) (by omega)).symm
      fun _ _ k => k.symm
  · set z1 := v3 a b (r + 1) (x b - 1) E with hz1
    have a1 : z1 a = r + 1 := v3_a _ _ _
    have a2 : z1 b = x b - 1 := v3_b h _ _ _
    have a3 : z1 e = E := v3_e h _ _ _
    set z3 := v3 a b (r + 1) (x b) (E - 1) with hz3
    have b1 : z3 a = r + 1 := v3_a _ _ _
    have b2 : z3 b = x b := v3_b h _ _ _
    have b3 : z3 e = E - 1 := v3_e h _ _ _
    clear_value z1 z3
    have t := (strip2 h (r := r) (B0 := 0) (B1 := B) (E0 := 0) (E1 := E - 1) (s := s) (x := y) (y := z3) ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega))
      (fun k => by have := (eq3 h).1 k; omega) (by omega)).symm fun _ _ k => k.symm
    refine glue (P1 := {x, z1}) (trav_pair (fun k => by have := (eq3 h).1 k; omega) (st3 h (by omega) (by omega) (by omega))) (st3 h (by omega) (by omega) (by omega)) t ?_ ?_
    · rintro z (rfl | rfl) <;> rw [mem_Q h] <;> omega
    · intro z; rw [Set.mem_insert_iff, Set.mem_singleton_iff, eq3 h, eq3 h, mem_Q h, mem_Q h]; omega

/-- the view with the two other coordinates exchanged -/
theorem Nm.swap (N : Nm A B E s) : Nm A E B s := ⟨N.a2, N.e2, N.b2, N.a, N.e, N.b, N.ae, N.ab, by have := N.be; omega⟩

theorem en_swap (h : Dist a b e) (N : Nm A B E s) {t : ℕ} (ht : t ≤ A) (σ : Bool) : en a e E B s σ t = en a b B E s (!σ) t := by
  have h' : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := en_n h' N.swap (σ := σ) ht
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := !σ) ht
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  rw [eq3 h]
  cases σ
  · simp only [Bool.not_false] at *; rw [eb_f] at p2 p3 p4 p5 p6; rw [eb_t] at q2 q3 q4 q5 q6; omega
  · simp only [Bool.not_true] at *; rw [eb_t] at p2 p3 p4 p5 p6; rw [eb_f] at q2 q3 q4 q5 q6; omega

theorem zig (h : Dist a b e) (N : Nm A B E s) (σ : Bool) {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < A) :
    Trav St (Q a b r (r + 1) 0 B 0 E s) (en a b B E s σ r) (en a b B E s (!σ) (r + 1)) := by
  cases σ
  · exact zig_f h N h1 h2
  · have h' : Dist a e b := ⟨h.jk, h.jl, h.lk.symm⟩
    have := zig_f h' N.swap h1 h2
    rw [Q_aeb h, en_swap h N (by omega), en_swap h N (by omega)] at this
    exact this

/-- the walk through at least two internal rows, arriving on the other side -/
theorem mid' (h : Dist a b e) (N : Nm A B E s) (σ : Bool) {t n : ℕ} (h1 : 1 ≤ t) (h2 : t + (n + 1) < A) :
    Trav St (Q a b t (t + (n + 1)) 0 B 0 E s) (en a b B E s σ t) (en a b B E s (!(fl σ (n + 1))) (t + (n + 1))) := by
  have z := zig h N σ h1 (r := t) (by omega)
  cases n with
  | zero => rw [fl_succ, Bool.not_not]; exact z
  | succ n =>
    have e1 : (!(fl σ (n + 1 + 1))) = fl (!σ) n := by
      rw [fl_succ, fl_succ, Bool.not_not]; unfold fl
      rcases Nat.mod_two_eq_zero_or_one n with k | k <;> simp [k]
    rw [e1]
    have m := mid h N (!σ) (t := t + 2) n (by omega)
    rw [show t + 2 + n = t + (n + 1 + 1) by omega] at m
    refine glue z (en_step h N (!σ) (t := t + 1) (by omega)) m ?_ ?_
    · intro z; rw [mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega

/-! ### Rule (7) -/

/-- the vertex `u` is an end of its row -/
def End (b : Fin 3) (B E s : ℕ) (u : Fin 3 → ℕ) (t : ℕ) : Prop := u b = eb B E s false t ∨ u b = eb B E s true t

/-- `u` covers the rows up to its own and stops at an end -/
theorem covL (h : Dist a b e) (N : Nm A B E s) {u : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (h1 : u a < A)
    (h0 : u a = 0 → End b B E s u 0) {σ : Bool} (hp : u b ≠ eb B E s σ (u a) ∨ eb B E s false (u a) = eb B E s true (u a)) :
    Trav St (Q a b 0 (u a) 0 B 0 E s) u (en a b B E s σ (u a)) := by
  have hu' := (mem_Q h).1 hu
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := en_n h N (σ := σ) (t := u a) (by omega)
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  by_cases c : u a = 0
  · have h0 := h0 c; unfold End at h0
    rw [eb_f, eb_t] at h0 hp
    have : Trav St (Q a b (u a) (u a) 0 B 0 E s) u (en a b B E s σ (u a)) := by
      by_cases k : u b = eb B E s (!σ) (u a)
      · have r := row_en h hN (!σ) (t := u a) (by omega)
        rw [Bool.not_not] at r
        have e1 : en a b B E s (!σ) (u a) = u := by
          obtain ⟨q1, q2, q3, -⟩ := en_n h hN (σ := !σ) (t := u a) (by omega)
          rw [eq3 h]; omega
        rwa [e1] at r
      · exfalso; revert k p2 hp; rw [c]; cases σ <;> simp only [Bool.not_false, Bool.not_true, eb_f, eb_t] <;> omega
    refine this.congr_set fun z => ?_
    rw [mem_Q h, mem_Q h]; omega
  · refine top h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) rfl p1 (fun k => ?_) ⟨en a b B E s false (u a - 1), ?_, ?_⟩
    · have k' := (eq3 h).1 k; rw [eb_f, eb_t] at hp
      rcases hp with hp | hp
      · omega
      · omega
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h hN (σ := false) (t := u a - 1) (by omega)
      rw [mem_Q h]; omega
    · rw [en_a]; omega

/-- `v` covers the rows from its own on -/
theorem covU (h : Dist a b e) (N : Nm A B E s) {v : Fin 3 → ℕ} (hv : v ∈ Q a b 0 A 0 B 0 E s) (h1 : 0 < v a)
    (h0 : v a = A → End b B E s v A) {σ : Bool} (hp : v b ≠ eb B E s σ (v a) ∨ eb B E s false (v a) = eb B E s true (v a)) :
    Trav St (Q a b (v a) A 0 B 0 E s) (en a b B E s σ (v a)) v := by
  have hv' := (mem_Q h).1 hv
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := en_n h N (σ := σ) (t := v a) (by omega)
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  by_cases c : v a = A
  · have h0 := h0 c; unfold End at h0
    rw [eb_f, eb_t] at h0 hp
    have : Trav St (Q a b (v a) (v a) 0 B 0 E s) (en a b B E s σ (v a)) v := by
      by_cases k : v b = eb B E s (!σ) (v a)
      · have r := row_en h hN σ (t := v a) (by omega)
        have e1 : en a b B E s (!σ) (v a) = v := by
          obtain ⟨q1, q2, q3, -⟩ := en_n h hN (σ := !σ) (t := v a) (by omega)
          rw [eq3 h]; omega
        rwa [e1] at r
      · exfalso; revert k p2 hp; rw [c]; cases σ <;> simp only [Bool.not_false, Bool.not_true, eb_f, eb_t] <;> omega
    refine this.congr_set fun z => ?_
    rw [mem_Q h, mem_Q h]; omega
  · refine bot h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) p1 rfl (fun k => ?_) ⟨en a b B E s false (v a + 1), ?_, ?_⟩
    · have k' := (eq3 h).1 k; rw [eb_f, eb_t] at hp
      rcases hp with hp | hp
      · omega
      · omega
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h hN (σ := false) (t := v a + 1) (by omega)
      rw [mem_Q h]; omega
    · rw [en_a]; omega

/-- the three parts of a walk together -/
theorem parts (h : Dist a b e) (N : Nm A B E s) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hv : v ∈ Q a b 0 A 0 B 0 E s)
    (huv : u a < v a) (h0 : u a = 0 → End b B E s u 0) (hA : v a = A → End b B E s v A) {σ τ : Bool}
    (hm : (v a = u a + 1 ∧ τ = σ) ∨ (u a + 1 < v a ∧
      Trav St (Q a b (u a + 1) (v a - 1) 0 B 0 E s) (en a b B E s σ (u a + 1)) (en a b B E s τ (v a - 1))))
    (hp : u b ≠ eb B E s σ (u a) ∨ eb B E s false (u a) = eb B E s true (u a))
    (hq : v b ≠ eb B E s τ (v a) ∨ eb B E s false (v a) = eb B E s true (v a)) : Trav St (Q a b 0 A 0 B 0 E s) u v := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have t1 := covL h N hu (by omega) h0 hp
  have t2 := covU h N hv (by omega) hA hq
  rcases hm with ⟨k, rfl⟩ | ⟨k, m⟩
  · refine glue t1 (by rw [k]; exact en_step h N τ (by omega)) t2 ?_ ?_
    · intro z; rw [mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega
  · have s2 := en_step h N τ (t := v a - 1) (by omega)
    rw [show v a - 1 + 1 = v a by omega] at s2
    refine glue (glue (P := Q a b 0 (v a - 1) 0 B 0 E s) t1 (en_step h N σ (by omega)) m ?_ ?_) s2 t2 ?_ ?_
    · intro z; rw [mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h]; omega
    · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega

/-- `u` covers the rows up to its own and stops at any other vertex -/
theorem covL' (h : Dist a b e) (N : Nm A B E s) {u p : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hp : p ∈ Q a b 0 A 0 B 0 E s)
    (h1 : 1 ≤ u a) (h2 : p a = u a) (hne : u ≠ p) : Trav St (Q a b 0 (u a) 0 B 0 E s) u p := by
  have hu' := (mem_Q h).1 hu; have hp' := (mem_Q h).1 hp
  refine top h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) rfl h2 hne ⟨en a b B E s false (u a - 1), ?_, by rw [en_a]; omega⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := false) (t := u a - 1) (by omega)
  rw [mem_Q h]; omega

/-- `v` covers the rows from its own on, and starts at any other vertex -/
theorem covU' (h : Dist a b e) (N : Nm A B E s) {v q : Fin 3 → ℕ} (hv : v ∈ Q a b 0 A 0 B 0 E s) (hq : q ∈ Q a b 0 A 0 B 0 E s)
    (h1 : v a + 1 ≤ A) (h2 : q a = v a) (hne : q ≠ v) : Trav St (Q a b (v a) A 0 B 0 E s) q v := by
  have hv' := (mem_Q h).1 hv; have hq' := (mem_Q h).1 hq
  refine bot h ((mem_Q h).2 (by omega)) ((mem_Q h).2 (by omega)) h2 rfl hne ⟨en a b B E s false (v a + 1), ?_, by rw [en_a]; omega⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := en_n h N (σ := false) (t := v a + 1) (by omega)
  rw [mem_Q h]; omega

/-- two neighboring rows and a crossing -/
theorem next (h : Dist a b e) {u p q v : Fin 3 → ℕ} (h1 : v a = u a + 1) (h2 : v a ≤ A) (t1 : Trav St (Q a b 0 (u a) 0 B 0 E s) u p) (st : St p q)
    (t2 : Trav St (Q a b (v a) A 0 B 0 E s) q v) : Trav St (Q a b 0 A 0 B 0 E s) u v := by
  refine glue t1 st t2 ?_ ?_
  · intro z; rw [mem_Q h, mem_Q h]; omega
  · intro z; rw [mem_Q h, mem_Q h, mem_Q h]; omega

/-- Lemma 3 for neighboring rows: another crossing, or (W2) -/
theorem near (h : Dist a b e) (hN : Nm A B E s) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hv : v ∈ Q a b 0 A 0 B 0 E s)
    (hm : v a = u a + 1) (h0 : u a = 0 → End b B E s u 0) (hA : v a = A → End b B E s v A)
    (l1 : eb B E s false (u a) < eb B E s true (u a)) (l2 : eb B E s false (v a) < eb B E s true (v a)) {σ : Bool}
    (k1 : u b = eb B E s σ (u a)) (k2 : v b = eb B E s (!σ) (v a)) :
    Trav St (Q a b 0 A 0 B 0 E s) u v ∨
    ((u a = 0 ∧ ((B = s ∧ u b = s - E ∧ v b = s - 1) ∨ (E = s ∧ u b = B ∧ v b = 0))) ∨
      (v a = A ∧ ((s = A + E ∧ u b = 1 ∧ v b = min B E) ∨ (s = A + B ∧ u b = B ∧ v b = B - E)))) := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := id hN
  have pm : ∀ t y, t ≤ A → y ≤ B → t + y ≤ s → s - t - y ≤ E → v3 a b t y (s - t - y) ∈ Q a b 0 A 0 B 0 E s := fun t y y1 y2 y3 y4 => by
    rw [mem_Q h]; simp only [v3_a, v3_b h, v3_e h]; omega
  have stp : ∀ y y', (y' = y ∨ y = y' + 1) → u a + y ≤ s → v a + y' ≤ s → St (v3 a b (u a) y (s - u a - y)) (v3 a b (v a) y' (s - v a - y')) := fun y y' y1 y2 y3 =>
    st3 h (by simp only [v3_a, v3_b h, v3_e h]; omega) (by simp only [v3_a, v3_b h, v3_e h]; omega) (by simp only [v3_a, v3_b h, v3_e h]; omega)
  have nu : ∀ y, y ≠ u b → u ≠ v3 a b (u a) y (s - u a - y) := fun y y1 k => by have := congrFun k b; rw [v3_b h] at this; omega
  have nv : ∀ y, y ≠ v b → v3 a b (v a) y (s - v a - y) ≠ v := fun y y1 k => by have := congrFun k b; rw [v3_b h] at this; omega
  cases σ
  · -- `u` first, `v` last
    simp only [Bool.not_false] at k2; rw [eb_f] at k1; rw [eb_t] at k2; rw [eb_f, eb_t] at l1 l2
    by_cases c0 : u a = 0
    · by_cases c1 : B = s
      · exact Or.inr (Or.inl ⟨c0, Or.inl ⟨c1, by omega, by omega⟩⟩)
      · refine Or.inl (next h (by omega) (by omega) (covL h hN hu (by omega) h0 (σ := true) (Or.inl (by rw [eb_t]; omega))) ?_
          (covU' h hN hv (pm (v a) (min B s - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _) (nv _ (by omega))))
        have := stp (min B s) (min B s - 1) (by omega) (by omega) (by omega)
        have e1 : en a b B E s true (u a) = v3 a b (u a) (min B s) (s - u a - min B s) := by unfold en; rw [eb_t, c0]; rfl
        rwa [e1]
    by_cases c0' : v a = A
    · by_cases c1 : s = A + E
      · exact Or.inr (Or.inr ⟨c0', Or.inl ⟨c1, by omega, by omega⟩⟩)
      · refine Or.inl (next h (by omega) (by omega) (covL' h hN hu (pm (u a) (s - u a - E + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _)
          (nu _ (by omega))) ?_ (covU h hN hv (by omega) hA (σ := false) (Or.inl (by rw [eb_f]; omega))))
        have := stp (s - u a - E + 1) (s - v a - E) (by omega) (by omega) (by omega)
        have e1 : en a b B E s false (v a) = v3 a b (v a) (s - v a - E) (s - v a - (s - v a - E)) := by unfold en; rw [eb_f]
        rwa [e1]
    · exact Or.inl (next h (by omega) (by omega) (covL' h hN hu (pm (u a) (s - u a - E + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _)
          (nu _ (by omega))) (stp (s - u a - E + 1) (s - u a - E) (by omega) (by omega) (by omega))
          (covU' h hN hv (pm (v a) (s - u a - E) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _) (nv _ (by omega))))
  · -- `u` last, `v` first
    simp only [Bool.not_true] at k2; rw [eb_t] at k1; rw [eb_f] at k2; rw [eb_f, eb_t] at l1 l2
    by_cases c0 : u a = 0
    · by_cases c1 : E = s
      · exact Or.inr (Or.inl ⟨c0, Or.inr ⟨c1, by omega, by omega⟩⟩)
      · refine Or.inl (next h (by omega) (by omega) (covL h hN hu (by omega) h0 (σ := false) (Or.inl (by rw [eb_f]; omega))) ?_
          (covU' h hN hv (pm (v a) (s - E) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _) (nv _ (by omega))))
        have := stp (s - E) (s - E) (by omega) (by omega) (by omega)
        have e1 : en a b B E s false (u a) = v3 a b (u a) (s - E) (s - u a - (s - E)) := by unfold en; rw [eb_f, c0]; rfl
        rwa [e1]
    by_cases c0' : v a = A
    · by_cases c1 : s = A + B
      · exact Or.inr (Or.inr ⟨c0', Or.inr ⟨c1, by omega, by omega⟩⟩)
      · refine Or.inl (next h (by omega) (by omega) (covL' h hN hu (pm (u a) (min B (s - u a) - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _)
          (nu _ (by omega))) ?_ (covU h hN hv (by omega) hA (σ := true) (Or.inl (by rw [eb_t]; omega))))
        have := stp (min B (s - u a) - 1) (min B (s - v a)) (by omega) (by omega) (by omega)
        have e1 : en a b B E s true (v a) = v3 a b (v a) (min B (s - v a)) (s - v a - min B (s - v a)) := by unfold en; rw [eb_t]
        rwa [e1]
    · exact Or.inl (next h (by omega) (by omega) (covL' h hN hu (pm (u a) (min B (s - u a) - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _)
          (nu _ (by omega))) (stp (min B (s - u a) - 1) (min B (s - u a) - 1) (by omega) (by omega) (by omega))
          (covU' h hN hv (pm (v a) (min B (s - u a) - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (v3_a _ _ _) (nv _ (by omega))))

/-- **Lemma 3 (walks).**  The second and the third alternative are (W1) and (W2). -/
theorem lem3 (h : Dist a b e) (N : Nm A B E s) {u v : Fin 3 → ℕ} (hu : u ∈ Q a b 0 A 0 B 0 E s) (hv : v ∈ Q a b 0 A 0 B 0 E s)
    (huv : u a < v a) (h0 : u a = 0 → End b B E s u 0) (hA : v a = A → End b B E s v A) :
    Trav St (Q a b 0 A 0 B 0 E s) u v ∨
    (v a = u a + 2 ∧ eb B E s false (u a) < eb B E s true (u a) ∧ eb B E s false (v a) < eb B E s true (v a) ∧
      ∃ σ, u b = eb B E s σ (u a) ∧ v b = eb B E s σ (v a)) ∨
    (v a = u a + 1 ∧ ((u a = 0 ∧ ((B = s ∧ u b = s - E ∧ v b = s - 1) ∨ (E = s ∧ u b = B ∧ v b = 0))) ∨
      (v a = A ∧ ((s = A + E ∧ u b = 1 ∧ v b = min B E) ∨ (s = A + B ∧ u b = B ∧ v b = B - E))))) := by
  have hu' := (mem_Q h).1 hu; have hv' := (mem_Q h).1 hv
  have hN := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  obtain ⟨m, hm⟩ : ∃ m, v a = u a + 1 + m := ⟨v a - u a - 1, by omega⟩
  -- the straight walk that leaves on the side `σ`
  have go : ∀ σ, (u b ≠ eb B E s σ (u a) ∨ eb B E s false (u a) = eb B E s true (u a)) →
      (v b ≠ eb B E s (if m = 0 then σ else fl σ (m - 1)) (v a) ∨ eb B E s false (v a) = eb B E s true (v a)) →
      Trav St (Q a b 0 A 0 B 0 E s) u v := fun σ k1 k2 => by
    refine parts h hN hu hv huv h0 hA (σ := σ) (τ := if m = 0 then σ else fl σ (m - 1)) ?_ k1 k2
    by_cases c : m = 0
    · exact Or.inl ⟨by omega, by rw [if_pos c]⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have := mid h hN σ (t := u a + 1) (m - 1) (by omega)
      rwa [if_neg c, show v a - 1 = u a + 1 + (m - 1) by omega]
  by_cases g1 : (u b ≠ eb B E s false (u a) ∨ eb B E s false (u a) = eb B E s true (u a)) ∧
      (v b ≠ eb B E s (if m = 0 then false else fl false (m - 1)) (v a) ∨ eb B E s false (v a) = eb B E s true (v a))
  · exact Or.inl (go _ g1.1 g1.2)
  by_cases g2 : (u b ≠ eb B E s true (u a) ∨ eb B E s false (u a) = eb B E s true (u a)) ∧
      (v b ≠ eb B E s (if m = 0 then true else fl true (m - 1)) (v a) ∨ eb B E s false (v a) = eb B E s true (v a))
  · exact Or.inl (go _ g2.1 g2.2)
  -- both rows have two vertices, and the walk from the other end arrives at `v`
  have flt : fl true (m - 1) = !(fl false (m - 1)) := by unfold fl; split_ifs <;> rfl
  have le1 : eb B E s false (u a) ≤ eb B E s true (u a) := by rw [eb_f, eb_t]; omega
  have le2 : eb B E s false (v a) ≤ eb B E s true (v a) := by rw [eb_f, eb_t]; omega
  have key : eb B E s false (u a) < eb B E s true (u a) ∧ eb B E s false (v a) < eb B E s true (v a) ∧
      ∃ σ, u b = eb B E s σ (u a) ∧ v b = eb B E s (if m = 0 then !σ else fl (!σ) (m - 1)) (v a) := by
    by_cases c : m = 0
    · simp only [c, if_true] at g1 g2 ⊢
      by_cases k : u b = eb B E s false (u a)
      · exact ⟨by omega, by omega, false, k, by simp only [Bool.not_false]; omega⟩
      · exact ⟨by omega, by omega, true, by omega, by simp only [Bool.not_true]; omega⟩
    · simp only [c, if_false] at g1 g2 ⊢
      rw [flt] at g2
      have two : ∀ τ, eb B E s τ (v a) = eb B E s false (v a) ∨ eb B E s τ (v a) = eb B E s true (v a) := fun τ => by cases τ <;> simp
      by_cases k : u b = eb B E s false (u a)
      · have l1 : eb B E s false (u a) < eb B E s true (u a) := by
          by_contra kk
          have q1 : v b = eb B E s (fl false (m - 1)) (v a) := by by_contra q; exact g1 ⟨Or.inr (by omega), Or.inl q⟩
          have q2 : v b = eb B E s (!(fl false (m - 1))) (v a) := by by_contra q; exact g2 ⟨Or.inr (by omega), Or.inl q⟩
          have q3 : eb B E s false (v a) = eb B E s true (v a) := by
            revert q1 q2; cases fl false (m - 1) <;> simp only [Bool.not_false, Bool.not_true] <;> omega
          exact g1 ⟨Or.inr (by omega), Or.inr q3⟩
        refine ⟨l1, ?_, false, k, ?_⟩
        · by_contra k'; exact g2 ⟨Or.inl (by omega), Or.inr (by omega)⟩
        · rw [Bool.not_false, flt]; by_contra k'; exact g2 ⟨by omega, Or.inl k'⟩
      · have k2 : u b = eb B E s true (u a) := by by_contra k'; exact g2 ⟨Or.inl k', by
          by_contra k3; exact g1 ⟨Or.inl k, by
            revert k3; cases fl false (m - 1) <;> simp only [Bool.not_false, Bool.not_true] <;> omega⟩⟩
        refine ⟨by omega, ?_, true, k2, ?_⟩
        · by_contra k'; exact g1 ⟨Or.inl k, Or.inr (by omega)⟩
        · rw [Bool.not_true]; by_contra k'; exact g1 ⟨Or.inl k, Or.inl k'⟩
  obtain ⟨l1, l2, σ, k1, k2⟩ := key
  match m, hm, k2 with
  | 0, hm, k2 =>
    simp only [if_true] at k2
    rcases near h hN hu hv (by omega) h0 hA l1 l2 k1 k2 with k | k
    · exact Or.inl k
    · exact Or.inr (Or.inr ⟨by omega, k⟩)
  | 1, hm, k2 =>
    -- (W1)
    refine Or.inr (Or.inl ⟨by omega, l1, l2, σ, k1, ?_⟩)
    rw [k2]; simp [fl]
  | n + 2, hm, k2 =>
    -- the walk is changed in two rows
    simp only [show ¬ n + 2 = 0 by omega, if_false, show n + 2 - 1 = n + 1 by omega] at k2
    refine Or.inl (parts h hN hu hv huv h0 hA (σ := !σ) (τ := !(fl (!σ) (n + 1))) (Or.inr ⟨by omega, ?_⟩) (Or.inl ?_) (Or.inl ?_))
    · have := mid' h hN (!σ) (t := u a + 1) (n := n) (by omega) (by omega)
      rwa [show v a - 1 = u a + 1 + (n + 1) by omega]
    · rw [k1]; cases σ <;> simp only [Bool.not_false, Bool.not_true] <;> omega
    · rw [k2]; cases fl (!σ) (n + 1) <;> simp only [Bool.not_false, Bool.not_true] <;> omega

end ThreeBins
