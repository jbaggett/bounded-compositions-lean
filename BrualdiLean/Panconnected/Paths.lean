/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Mathlib

/-! # Paths with a prescribed number of vertices

Paths of a relation, inside a set, given as lists; and the square of a path on an interval of
natural numbers.  The printed proof is `topics/flipgraphs/pancyclicity/panconnected/PROOF.md`. -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected

variable {X Y : Type}

/-- A path of the relation `R` inside `P` from `u` to `v` with exactly `k` vertices. -/
def PathIn (P : X → Prop) (R : X → X → Prop) (u v : X) (k : ℕ) : Prop :=
  ∃ l : List X, l.length = k ∧ l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some v ∧
    ∀ x ∈ l, P x

variable {P Q : X → Prop} {R : X → X → Prop} {u v w e : X} {k m : ℕ}

theorem PathIn.mono (h : PathIn P R u v k) (hPQ : ∀ x, P x → Q x) : PathIn Q R u v k := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨l, h1, h2, h3, h4, h5, fun x hx => hPQ x (h6 x hx)⟩

theorem pathIn_single (hu : P u) : PathIn P R u u 1 :=
  ⟨[u], rfl, by simp, by simp, rfl, rfl, by simpa using hu⟩

/-- Two disjoint paths joined by an edge. -/
theorem PathIn.join (h : PathIn P R u e k) (h' : PathIn Q R w v m) (hR : R e w)
    (hdisj : ∀ x, P x → Q x → False) : PathIn (fun x => P x ∨ Q x) R u v (k + m) := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨l', g1, g2, g3, g4, g5, g6⟩ := h'
  refine ⟨l ++ l', by simp [h1, g1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h2, g2, ?_⟩
    rintro a ha b hb rfl
    exact hdisj a (h6 a ha) (g6 a hb)
  · rw [List.isChain_append]
    refine ⟨h3, g3, ?_⟩
    intro x hx y hy
    rw [h5] at hx; rw [g4] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy; exact hR
  · simp [List.head?_append, h4]
  · simp [List.getLast?_append, g5]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (h6 x hx)
    · exact Or.inr (g6 x hx)

theorem PathIn.symm (hsymm : ∀ x y, R x y → R y x) (h : PathIn P R u v k) : PathIn P R v u k := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.reverse, by simp [h1], by simpa using h2, ?_, by simp [h5], by simp [h4],
    fun x hx => h6 x (by simpa using hx)⟩
  rw [List.isChain_reverse]
  exact h3.imp fun x y hxy => hsymm x y hxy

theorem PathIn.map {P' : Y → Prop} {R' : Y → Y → Prop} (f : X → Y)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) (hP : ∀ x, P x → P' (f x))
    (hR : ∀ x y, P x → P y → R x y → R' (f x) (f y)) (h : PathIn P R u v k) :
    PathIn P' R' (f u) (f v) k := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.map f, by simp [h1], h2.map_on (fun x hx y hy hxy => hinj x y (h6 x hx) (h6 y hy) hxy),
    ?_, by simp [h4], by simp [h5], ?_⟩
  · rw [List.isChain_map]
    refine List.IsChain.imp_of_mem_imp (fun a b ha hb hab => hR a b (h6 a ha) (h6 b hb) hab) h3
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hP x (h6 x hx)

theorem PathIn.start_mem (h : PathIn P R u v k) : P u := by
  obtain ⟨l, -, -, -, h4, -, h6⟩ := h
  exact h6 u (List.mem_of_mem_head? h4)

theorem PathIn.end_mem (h : PathIn P R u v k) : P v := by
  obtain ⟨l, -, -, -, -, h5, h6⟩ := h
  exact h6 v (List.mem_of_getLast? h5)

/-- The first `t` vertices of a path given as a list. -/
theorem pathIn_take {l : List X} (hnd : l.Nodup) (hch : l.IsChain R) (hu : l.head? = some u)
    (hP : ∀ x ∈ l, P x) {t : ℕ} (ht : t < l.length) : PathIn P R u l[t] (t + 1) := by
  refine ⟨l.take (t + 1), by simp; omega, hnd.sublist (List.take_sublist _ _), hch.take _, ?_, ?_,
    fun x hx => hP x (List.mem_of_mem_take hx)⟩
  · rw [List.head?_take, if_neg (by omega), hu]
  · rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take, if_pos (by omega),
      Nat.min_eq_left (by omega)]
    simp [ht]

/-! ## The square of a path -/

/-- Distinct numbers that differ by at most two. -/
def Near (m n : ℕ) : Prop := m ≠ n ∧ m ≤ n + 2 ∧ n ≤ m + 2

theorem near_symm (m n : ℕ) (h : Near m n) : Near n m := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Down from `c` and back, through `c - i, …, c`. -/
theorem path_down : ∀ (i c : ℕ), i ≤ c →
    PathIn (fun n => c - i ≤ n ∧ n ≤ c) Near c (if i = 0 then c else c - 1) (i + 1)
  | 0, c, _ => by simpa using pathIn_single (P := fun n => c - 0 ≤ n ∧ n ≤ c) (R := Near) (by omega)
  | 1, c, hc => by
      have h := (pathIn_single (P := fun n => n = c) (R := Near) rfl).join
        (pathIn_single (P := fun n => n = c - 1) (R := Near) rfl) (by unfold Near; omega)
        (by intro x hx hx'; omega)
      simpa using h.mono (Q := fun n => c - 1 ≤ n ∧ n ≤ c) (by rintro x (h | h) <;> omega)
  | i + 2, c, hc => by
      have h := path_down i (c - 2) (by omega)
      have h1 := (pathIn_single (P := fun n => n = c) (R := Near) rfl).join h
        (by unfold Near; omega) (by intro x hx hx'; omega)
      have h2 := h1.join (pathIn_single (P := fun n => n = c - 1) (R := Near) rfl)
        (by unfold Near; split_ifs <;> omega) (by rintro x (hx | hx) hx' <;> omega)
      have h3 := h2.mono (Q := fun n => c - (i + 2) ≤ n ∧ n ≤ c)
        (by rintro x ((h | h) | h) <;> omega)
      rw [if_neg (by omega)]
      rwa [show 1 + (i + 1) + 1 = i + 2 + 1 by omega] at h3

/-- Up from `c` and back, through `c, …, c + i`. -/
theorem path_up : ∀ (i c : ℕ),
    PathIn (fun n => c ≤ n ∧ n ≤ c + i) Near c (if i = 0 then c else c + 1) (i + 1)
  | 0, c => by simpa using pathIn_single (P := fun n => c ≤ n ∧ n ≤ c + 0) (R := Near) (by omega)
  | 1, c => by
      have h := (pathIn_single (P := fun n => n = c) (R := Near) rfl).join
        (pathIn_single (P := fun n => n = c + 1) (R := Near) rfl) (by unfold Near; omega)
        (by intro x hx hx'; omega)
      simpa using h.mono (Q := fun n => c ≤ n ∧ n ≤ c + 1) (by rintro x (h | h) <;> omega)
  | i + 2, c => by
      have h := path_up i (c + 2)
      have h1 := (pathIn_single (P := fun n => n = c) (R := Near) rfl).join h
        (by unfold Near; omega) (by intro x hx hx'; omega)
      have h2 := h1.join (pathIn_single (P := fun n => n = c + 1) (R := Near) rfl)
        (by unfold Near; split_ifs <;> omega) (by rintro x (hx | hx) hx' <;> omega)
      have h3 := h2.mono (Q := fun n => c ≤ n ∧ n ≤ c + (i + 2))
        (by rintro x ((h | h) | h) <;> omega)
      rw [if_neg (by omega)]
      rwa [show 1 + (i + 1) + 1 = i + 2 + 1 by omega] at h3

/-- In the square of the path `lo, …, hi`, the ends of the edge `c, c + 2` are joined by a path with
any number of vertices from two on. -/
theorem path_square {lo hi c t : ℕ} (hlo : lo ≤ c) (hhi : c + 2 ≤ hi) (ht : 2 ≤ t)
    (ht' : t + lo ≤ hi + 1) : PathIn (fun n => lo ≤ n ∧ n ≤ hi) Near c (c + 2) t := by
  rcases (by omega : t = 2 ∨ 3 ≤ t) with rfl | h3
  · have h := (pathIn_single (P := fun n => n = c) (R := Near) rfl).join
      (pathIn_single (P := fun n => n = c + 2) (R := Near) rfl) (by unfold Near; omega)
      (by intro x hx hx'; omega)
    exact h.mono (by rintro x (h | h) <;> omega)
  · obtain ⟨i, j, hi', hj, hij⟩ : ∃ i j, i ≤ c - lo ∧ c + 2 + j ≤ hi ∧ i + 1 + (j + 1 + 1) = t :=
      ⟨min (t - 3) (c - lo), t - 3 - min (t - 3) (c - lo), by omega, by omega, by omega⟩
    have h1 := path_down i c (by omega)
    have h2 := path_up (j + 1) (c + 1)
    rw [if_neg (by omega)] at h2
    have h := h1.join h2 (by unfold Near; split_ifs <;> omega) (by intro x hx hx'; omega)
    rw [hij] at h
    exact h.mono (by rintro x (h | h) <;> omega)

end BrualdiInterchange.Panconnected
