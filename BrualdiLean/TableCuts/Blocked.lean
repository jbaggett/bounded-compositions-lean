/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.ThreeBins

/-!
# Blocked pairs: the theorem on layers with three positive capacities

* `corridor_no`: a corridor pair is not the pair of ends of a Hamilton path.
* `go`, `go_of_trav`: a complete search for a Hamilton path; `exc_no`: the exceptional pairs, seven searches on graphs with at most ten
  vertices, evaluated by the kernel.
* `lo`, `cap`, `rk`: the normalized presentation of a layer.
* `Blocked`, `three_bins`: **two different vertices are the ends of a Hamilton path if and only if they are not a blocked pair.**
-/

namespace ThreeBins

open Finset NaturalCut TableCuts

variable {a b e : Fin 3} {A B E s : ℕ}

/-! ### Corridor pairs -/

theorem St.le (i : Fin 3) {x y : Fin 3 → ℕ} (k : St x y) : y i ≤ x i + 1 ∧ x i ≤ y i + 1 := by
  obtain ⟨p, q, hpq, hq, rfl⟩ := k
  unfold mv; split_ifs <;> omega

/-- a path that avoids a value of a coordinate stays on one side of it -/
theorem one_side (i : Fin 3) (t : ℕ) : ∀ L : List (Fin 3 → ℕ), L.IsChain St → (∀ x ∈ L, x i ≠ t) → (∀ x ∈ L, x i < t) ∨ ∀ x ∈ L, t < x i := by
  intro L
  induction L with
  | nil => intro _ _; exact Or.inl (by simp)
  | cons x L ih =>
    intro h1 h2
    have hx := h2 x (by simp)
    cases L with
    | nil =>
      rcases lt_or_gt_of_ne hx with k | k
      · exact Or.inl (by simpa using k)
      · exact Or.inr (by simpa using k)
    | cons y L =>
      obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 h1
      have hy := h2 y (by simp)
      have hs := St.le i c1
      rcases ih c2 fun z hz => h2 z (List.mem_cons_of_mem _ hz) with k | k
      · refine Or.inl fun z hz => ?_
        rcases List.mem_cons.1 hz with rfl | hz
        · have := k y (by simp); omega
        · exact k z hz
      · refine Or.inr fun z hz => ?_
        rcases List.mem_cons.1 hz with rfl | hz
        · have := k y (by simp); omega
        · exact k z hz

/-- **A corridor pair is not the pair of ends of a Hamilton path.** -/
theorem corridor_no {X : Set (Fin 3 → ℕ)} {u v : Fin 3 → ℕ} (k : Corridor X u v) : ¬ Trav St X u v := by
  obtain ⟨i, k1, ⟨z1, m1, l1⟩, ⟨z2, m2, l2⟩, k4⟩ := k
  rintro ⟨L, h1, h2, h3, h4, h5⟩
  cases L with
  | nil => simp at h1
  | cons x L =>
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    have hz1 : z1 ∈ L := by
      rcases List.mem_cons.1 ((h5 z1).2 m1) with rfl | h
      · omega
      · exact h
    have hz2 : z2 ∈ L := by
      rcases List.mem_cons.1 ((h5 z2).2 m2) with rfl | h
      · omega
      · exact h
    rcases List.eq_nil_or_concat L with rfl | ⟨M, y, rfl⟩
    · simp at hz1
    rw [List.concat_eq_append] at h2 h3 h4 h5 hz1 hz2
    have ey : y = v := by
      rw [← List.cons_append, List.getLast?_append] at h2; simpa using h2
    subst ey
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 h3
    have n3 := (List.nodup_append.1 n2).2.2
    have c : M.IsChain St := (List.isChain_append.1 (List.isChain_cons.1 h4).2).1
    have in1 : z1 ∈ M := by
      rcases List.mem_append.1 hz1 with h | h
      · exact h
      · rw [List.mem_singleton] at h; subst h; omega
    have in2 : z2 ∈ M := by
      rcases List.mem_append.1 hz2 with h | h
      · exact h
      · rw [List.mem_singleton] at h; subst h; omega
    rcases one_side i (x i) M c fun z hz hz' => by
        rcases k4 z ((h5 z).1 (by simp [hz])) hz' with rfl | rfl
        · exact n1 (by simp [hz])
        · exact n3 z hz z (by simp) rfl with h | h
    · have := h z2 in2; omega
    · have := h z1 in1; omega

/-! ### Exceptional pairs -/

/-- is there a path from `x` through all of `rem` that ends at `t`?  `n` is the length of `rem` -/
def go (r : ℕ → ℕ → Bool) (t : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, x => x == t
  | n + 1, rem, x => rem.any fun y => r x y && go r t n (rem.erase y) y

theorem go_true {r : ℕ → ℕ → Bool} {t : ℕ} : ∀ (L rem : List ℕ) (x : ℕ), (x :: L).IsChain (fun x y => r x y = true) → (x :: L).getLast? = some t →
    L.Perm rem → go r t L.length rem x = true := by
  intro L
  induction L with
  | nil => intro rem x _ h2 _; simp at h2; simp [go, h2]
  | cons y L ih =>
    intro rem x h1 h2 h3
    obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 h1
    simp only [List.length_cons, go, List.any_eq_true, Bool.and_eq_true]
    exact ⟨y, h3.subset (by simp), c1, ih _ y c2 (by simpa using h2) (by have := h3.erase y; simpa using this)⟩

/-- a vertex as a number -/
def cd (a b : Fin 3) (z : Fin 3 → ℕ) : ℕ := 16 * z a + z b

/-- the steps, for these numbers -/
def rb (m n : ℕ) : Bool :=
  (m / 16 == n / 16 && (m % 16 + 1 == n % 16 || n % 16 + 1 == m % 16)) || (m / 16 + 1 == n / 16 && (m % 16 == n % 16 || n % 16 + 1 == m % 16)) ||
    (n / 16 + 1 == m / 16 && (m % 16 == n % 16 || m % 16 + 1 == n % 16))

/-- the numbers of the vertices -/
def vs (A B E s : ℕ) : List ℕ :=
  ((List.range (A + 1)).flatMap fun x => (List.range (B + 1)).map fun y => 16 * x + y).filter fun m => m / 16 + m % 16 ≤ s && s - m / 16 - m % 16 ≤ E

theorem mem_vs (h : Dist a b e) (hB : B < 16) {m : ℕ} : m ∈ vs A B E s ↔ ∃ z ∈ Q a b 0 A 0 B 0 E s, cd a b z = m := by
  unfold vs cd
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, h1, h2⟩
    obtain ⟨p1, p2, p3⟩ := P_n (s := s) h x y
    exact ⟨P a b s x y, (mem_Q h).2 (by omega), by omega⟩
  · rintro ⟨z, hz, rfl⟩
    have := (mem_Q h).1 hz
    have d1 : (16 * z a + z b) / 16 = z a := by omega
    have d2 : (16 * z a + z b) % 16 = z b := by omega
    exact ⟨⟨z a, by omega, z b, by omega, rfl⟩, by rw [d1, d2]; omega, by rw [d1, d2]; omega⟩

/-- **A Hamilton path would be found by the search.** -/
theorem go_of_trav (h : Dist a b e) (hB : B < 16) (hn : (vs A B E s).Nodup) {u v : Fin 3 → ℕ} (t : Trav St (Q a b 0 A 0 B 0 E s) u v) :
    go rb (cd a b v) ((vs A B E s).erase (cd a b u)).length ((vs A B E s).erase (cd a b u)) (cd a b u) = true := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := t
  cases L with
  | nil => simp at h1
  | cons x L =>
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    have inj : ∀ z ∈ x :: L, ∀ w ∈ x :: L, cd a b z = cd a b w → z = w := fun z hz w hw k => by
      have k1 := (mem_Q h).1 ((h5 z).1 hz); have k2 := (mem_Q h).1 ((h5 w).1 hw); unfold cd at k; rw [eq3 h]; omega
    have nd : ((x :: L).map (cd a b)).Nodup := h3.map_on inj
    have pm : (L.map (cd a b)).Perm ((vs A B E s).erase (cd a b x)) := by
      rw [List.map_cons, List.nodup_cons] at nd
      refine (List.perm_ext_iff_of_nodup nd.2 (hn.erase _)).2 fun m => ?_
      rw [hn.mem_erase_iff, mem_vs h hB]
      constructor
      · intro hm
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
        exact ⟨fun k => nd.1 (k ▸ hm), z, (h5 z).1 (by simp [hz]), rfl⟩
      · rintro ⟨k, z, hz, rfl⟩
        rcases List.mem_cons.1 ((h5 z).2 hz) with rfl | hz
        · exact absurd rfl k
        · exact List.mem_map.2 ⟨z, hz, rfl⟩
    rw [← pm.length_eq]
    refine go_true _ _ _ ?_ ?_ pm
    · rw [← List.map_cons, List.isChain_map]
      refine h4.imp_of_mem_imp fun z w hz hw k => ?_
      have k1 := (mem_Q h).1 ((h5 z).1 hz); have k2 := (mem_Q h).1 ((h5 w).1 hw)
      have k3 := st_num h k
      unfold rb cd
      rw [show (16 * z a + z b) / 16 = z a by omega, show (16 * z a + z b) % 16 = z b by omega, show (16 * w a + w b) / 16 = w a by omega,
        show (16 * w a + w b) % 16 = w b by omega]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
    · rw [← List.map_cons, List.getLast?_map, h2]; rfl

/-- **An exceptional pair is not the pair of ends of a Hamilton path.** -/
theorem table_no (h : Dist a b e) {c u v : Fin 3 → ℕ} (k : Table a b e c s u v) : ¬ Trav St (Ly c s) u v := by
  intro t
  rw [Ly_Q h] at t
  unfold Table Is at k
  rcases k with ⟨⟨c1, c2, c3⟩, ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩ | ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩⟩ | ⟨⟨c1, c2, c3⟩, rfl, ⟨u1, u2, -⟩, v1, v2, -⟩ |
    ⟨⟨c1, c2, c3⟩, ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩ | ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩⟩ | ⟨⟨c1, c2, c3⟩, ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩ | ⟨rfl, ⟨u1, u2, -⟩, v1, v2, -⟩⟩
  all_goals
    rw [c1, c2, c3] at t
    have k := go_of_trav h (by decide) (by decide) t
    unfold cd at k; rw [u1, u2, v1, v2] at k
    revert k; decide

theorem exc_no {c u v : Fin 3 → ℕ} (k : Exceptional c s u v) : ¬ Trav St (Ly c s) u v := by
  obtain ⟨a, b, e, h, k | k⟩ := k
  · exact table_no h k
  · exact fun t => table_no h k (sy t)

/-! ### Any capacities -/

/-- the smallest value of the coordinate `i` -/
def lo (c : Fin 3 → ℕ) (s : ℕ) : Fin 3 → ℕ := fun i => s - (∑ x, c x - c i)
/-- the normalized capacities -/
def cap (c : Fin 3 → ℕ) (s : ℕ) : Fin 3 → ℕ := fun i => min (c i) s - lo c s i
/-- the normalized sum -/
def rk (c : Fin 3 → ℕ) (s : ℕ) : ℕ := s - ∑ x, lo c s x

/-- **Blocked pairs (Definition 2.1)** of the layer with capacities `c` and sum `s`: corridor pairs, and pairs that are exceptional in the
normalized presentation, in which every coordinate takes exactly the values from `0` to its capacity. -/
def Blocked (c : Fin 3 → ℕ) (s : ℕ) (u v : Fin 3 → ℕ) : Prop :=
  Corridor (Ly c s) u v ∨ Exceptional (cap c s) (rk c s) (fun i => u i - lo c s i) (fun i => v i - lo c s i)

set_option maxHeartbeats 1600000 in
theorem norm_facts {c : Fin 3 → ℕ} (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i) : Norm (cap c s) (rk c s) ∧
    (∀ z ∈ Ly c s, (fun i => z i - lo c s i) ∈ Ly (cap c s) (rk c s) ∧ ∀ i, lo c s i ≤ z i) ∧
    (∀ z ∈ Ly (cap c s) (rk c s), z + lo c s ∈ Ly c s) := by
  have h : Dist (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2
  rw [h.sum] at h1
  have l0 : lo c s 0 = s - (c 0 + c 1 + c 2 - c 0) := by unfold lo; rw [h.sum]
  have l1 : lo c s 1 = s - (c 0 + c 1 + c 2 - c 1) := by unfold lo; rw [h.sum]
  have l2 : lo c s 2 = s - (c 0 + c 1 + c 2 - c 2) := by unfold lo; rw [h.sum]
  have k0 : cap c s 0 = min (c 0) s - lo c s 0 := rfl
  have k1 : cap c s 1 = min (c 1) s - lo c s 1 := rfl
  have k2 : cap c s 2 = min (c 2) s - lo c s 2 := rfl
  have r : rk c s = s - (lo c s 0 + lo c s 1 + lo c s 2) := by unfold rk; rw [h.sum]
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · unfold Norm; rw [all3 h, h.sum]; omega
  · rw [Ly_Q h, mem_Q h] at hz
    refine ⟨?_, (all3 h).2 (by omega)⟩
    rw [Ly_Q h, mem_Q h]; omega
  · rw [Ly_Q h, mem_Q h] at hz ⊢; simp only [Pi.add_apply]; omega

/-- the layer and its normalized presentation -/
theorem norm_trav {c : Fin 3 → ℕ} (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) :
    Trav St (Ly c s) u v ↔ Trav St (Ly (cap c s) (rk c s)) (fun i => u i - lo c s i) (fun i => v i - lo c s i) := by
  obtain ⟨-, f2, f3⟩ := norm_facts hc h0 h1
  have back : ∀ z ∈ Ly c s, (fun i => z i - lo c s i) + lo c s = z := fun z hz => funext fun i => by
    have := (f2 z hz).2 i; simp only [Pi.add_apply]; omega
  constructor
  · intro t
    refine (t.image (s := St) (fun z i => z i - lo c s i) (fun z hz w hw k => ?_) fun z hz w hw k => ?_).congr (Set.ext fun z => ?_)
    · rw [← back z hz, ← back w hw]; exact congrArg (· + lo c s) k
    · obtain ⟨p, q, hpq, hq, rfl⟩ := k
      have l1 := (f2 z hz).2 q; have l2 := (f2 _ hw).2 q; have l3 := (f2 z hz).2 p
      rw [mv_b hpq] at l2
      refine ⟨p, q, hpq, by show 1 ≤ z q - lo c s q; omega, funext fun i => ?_⟩
      simp only [mv]; split_ifs with k1 k2
      · subst k1; omega
      · subst k2; omega
      · rfl
    · constructor
      · rintro ⟨w, hw, rfl⟩; exact (f2 w hw).1
      · intro hz; exact ⟨z + lo c s, f3 z hz, funext fun i => by simp⟩
  · intro t
    have t' := t.image (s := St) (fun z => z + lo c s) (fun z _ w _ k => add_right_cancel k) fun z _ w _ k => by
      obtain ⟨p, q, hpq, hq, rfl⟩ := k
      refine ⟨p, q, hpq, by simp only [Pi.add_apply]; omega, funext fun i => ?_⟩
      simp only [mv, Pi.add_apply]; split_ifs with k1 k2
      · omega
      · subst k2; omega
      · rfl
    simp only [back u hu, back v hv] at t'
    refine t'.congr (Set.ext fun z => ?_)
    constructor
    · rintro ⟨w, hw, rfl⟩; exact f3 w hw
    · intro hz; exact ⟨_, (f2 z hz).1, back z hz⟩

/-- **The theorem on three bins.**  In a layer with three positive capacities and `0 < s < c₁ + c₂ + c₃`, two different vectors are the
ends of a Hamilton path if and only if they are not a blocked pair. -/
theorem three_bins {c : Fin 3 → ℕ} (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (hne : u ≠ v) : Trav St (Ly c s) u v ↔ ¬ Blocked c s u v := by
  obtain ⟨f1, f2, f3⟩ := norm_facts hc h0 h1
  have back : ∀ z ∈ Ly c s, (fun i => z i - lo c s i) + lo c s = z := fun z hz => funext fun i => by
    have := (f2 z hz).2 i; simp only [Pi.add_apply]; omega
  constructor
  · rintro t (k | k)
    · exact corridor_no k t
    · exact exc_no k ((norm_trav hc h0 h1 hu hv).1 t)
  · intro k
    rcases suff f1 (f2 u hu).1 (f2 v hv).1 (fun k' => hne (by rw [← back u hu, ← back v hv, k'])) with t | t | t
    · exact (norm_trav hc h0 h1 hu hv).2 t
    · refine absurd (Or.inl ?_) k
      obtain ⟨i, t1, ⟨z1, m1, t2⟩, ⟨z2, m2, t3⟩, t4⟩ := t
      have lu := (f2 u hu).2 i; have lv := (f2 v hv).2 i
      simp only at t1 t2 t3
      refine ⟨i, by omega, ⟨_, f3 z1 m1, by simp only [Pi.add_apply]; omega⟩, ⟨_, f3 z2 m2, by simp only [Pi.add_apply]; omega⟩, fun z hz hz' => ?_⟩
      have lz := (f2 z hz).2 i
      rcases t4 _ (f2 z hz).1 (by simp only; omega) with r | r
      · exact Or.inl (by rw [← back z hz, r, back u hu])
      · exact Or.inr (by rw [← back z hz, r, back v hv])
    · exact absurd (Or.inr t) k

/-- info: 'ThreeBins.three_bins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_bins

end ThreeBins
