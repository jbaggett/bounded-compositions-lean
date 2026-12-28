/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.NaturalCut.Table
import BrualdiLean.NaturalCut.Layer

/-!
# Classes with three columns: fibers and walks

Column `j` is peeled.  Over a value `z` of column `j` a table is given by its column `l`, a vector `y` of the
box `0 ≤ y ≤ R - z`: `tb j l R z y`.  `walk`: if column `j` goes along a path of values, and one can go on from every
fiber to the next one, then the fibers together have a Hamilton path, which ends at any exit of the last fiber.
-/

namespace NaturalCut

open Finset

variable {m : ℕ} {R : Fin m → ℕ} {S : Fin 3 → ℕ} {j l k : Fin 3}

/-- the table with column `j` equal to `z` and column `l` equal to `y` -/
def tb (j l : Fin 3) (R z y : Fin m → ℕ) : Fin m → Fin 3 → ℕ := fun x c =>
  if c = j then z x else if c = l then y x else R x - z x - y x

/-- three different columns -/
structure Dist (j l k : Fin 3) : Prop where
  jl : j ≠ l
  jk : j ≠ k
  lk : l ≠ k

theorem Dist.all (h : Dist j l k) (c : Fin 3) : c = j ∨ c = l ∨ c = k := by
  have h1 := h.jl; have h2 := h.jk; have h3 := h.lk; omega

theorem Dist.sum (h : Dist j l k) (f : Fin 3 → ℕ) : ∑ c, f c = f j + f l + f k := by
  have h1 : (univ : Finset (Fin 3)) = {j, l, k} := by
    ext c; simpa using h.all c
  rw [h1, sum_insert (by simp [h.jl, h.jk]), sum_insert (by simp [h.lk]), sum_singleton, add_assoc]

theorem Dist.swap (h : Dist j l k) : Dist j k l := ⟨h.jk, h.jl, h.lk.symm⟩

theorem tb_j (R z y : Fin m → ℕ) (x : Fin m) : tb j l R z y x j = z x := by simp [tb]
theorem tb_l (h : Dist j l k) (R z y : Fin m → ℕ) (x : Fin m) : tb j l R z y x l = y x := by
  simp [tb, h.jl.symm]
theorem tb_k (h : Dist j l k) (R z y : Fin m → ℕ) (x : Fin m) : tb j l R z y x k = R x - z x - y x := by
  simp [tb, h.jk.symm, h.lk.symm]

theorem tb_mem (h : Dist j l k) {z y : Fin m → ℕ} (hzy : ∀ x, z x + y x ≤ R x) (hz : ∑ x, z x = S j)
    (hy : ∑ x, y x = S l) (hRS : ∑ x, R x = ∑ c, S c) : tb j l R z y ∈ Cls R S := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · rw [h.sum, tb_j, tb_l h, tb_k h]; have := hzy x; omega
  · rcases h.all c with rfl | rfl | rfl
    · simp only [tb_j]; exact hz
    · simp only [tb_l h]; exact hy
    · simp only [tb_k h]
      have h1 : ∑ x, (R x - z x - y x) + ∑ x, z x + ∑ x, y x = ∑ x, R x := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by have := hzy x; omega
      rw [h.sum] at hRS; omega

theorem eq_tb (h : Dist j l k) {T : Fin m → Fin 3 → ℕ} (hT : T ∈ Cls R S) :
    T = tb j l R (fun x => T x j) (fun x => T x l) := by
  funext x c
  have := hT.1 x; rw [h.sum] at this
  rcases h.all c with rfl | rfl | rfl
  · rw [tb_j]
  · rw [tb_l h]
  · rw [tb_k h]; omega

/-- capacities of the rows over `z` -/
abbrev cap (R z : Fin m → ℕ) : Fin m → ℕ := fun x => R x - z x

/-- all vectors `0 ≤ y ≤ c` with sum `s` -/
abbrev Ly (c : Fin m → ℕ) (s : ℕ) : Set (Fin m → ℕ) := Bx (fun _ => 0) c s

/-- `y'` is an exit of `y` -/
def Ex (c y y' : Fin m → ℕ) : Prop := Trav St (Ly c (∑ x, y x)) y y'

/-- `y` is not stuck -/
def Ok (c y : Fin m → ℕ) : Prop := ∃ y', Ex c y y'

/-- the tables with column `j` equal to `z` -/
theorem fib_image (h : Dist j l k) {z : Fin m → ℕ} (hzR : ∀ x, z x ≤ R x) (hz : ∑ x, z x = S j)
    (hRS : ∑ x, R x = ∑ c, S c) :
    tb j l R z '' Ly (cap R z) (S l) = {T | T ∈ Cls R S ∧ (fun x => T x j) = z} := by
  ext T; constructor
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    exact ⟨tb_mem h (fun x => by have := (hy x).2; have := hzR x; simp only [cap] at *; omega) hz hs hRS,
      funext fun x => tb_j R z y x⟩
  · rintro ⟨hT, rfl⟩
    refine ⟨fun x => T x l, ⟨fun x => ⟨Nat.zero_le _, ?_⟩, hT.2 l⟩, (eq_tb h hT).symm⟩
    have := hT.1 x; rw [h.sum] at this; show T x l ≤ R x - T x j; omega

theorem St.tb {y y' z : Fin m → ℕ} (h : Dist j l k) (hy : ∀ x, y x ≤ cap R z x) (hy' : ∀ x, y' x ≤ cap R z x)
    (hs : St y y') : Mv (tb j l R z y) (tb j l R z y') := by
  obtain ⟨a, b, h1, h2, rfl⟩ := hs
  refine ⟨a, b, l, k, h1, h.lk, fun x c => ?_⟩
  have e1 := hy x; have e2 := hy' x
  simp only [cap] at e1 e2
  rcases h.all c with rfl | rfl | rfl
  · simp [tb_j, unit, h.jl, h.jk]
  · simp only [tb_l h, unit, h.lk, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp [mv, h1]
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]; omega
      · simp [mv, c1, c2]
  · simp only [tb_k h, unit, h.lk.symm, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp only [mv, if_true] at *; simp [h1]; omega
    · by_cases c2 : x = b
      · subst c2; simp only [mv, c1, if_false, if_true] at *; simp; omega
      · simp [mv, c1, c2]

/-- **A path of a fiber.** -/
theorem fib_trav (h : Dist j l k) {z y y' : Fin m → ℕ} (hzR : ∀ x, z x ≤ R x) (hz : ∑ x, z x = S j)
    (hRS : ∑ x, R x = ∑ c, S c) (hy : ∑ x, y x = S l) (he : Ex (cap R z) y y') :
    Trav Mv {T | T ∈ Cls R S ∧ (fun x => T x j) = z} (tb j l R z y) (tb j l R z y') := by
  unfold Ex at he; rw [hy] at he
  refine (he.image (tb j l R z) (fun y _ y' _ e => ?_) fun y hy y' hy' hs => hs.tb h (fun x => (hy.1 x).2)
    (fun x => (hy'.1 x).2)).congr (fib_image h hzR hz hRS)
  funext x; have := congrFun (congrFun e x) l; rwa [tb_l h, tb_l h] at this

/-- Crossing to the next fiber; the unit of row `a` that leaves is in column `k`. -/
theorem cross_k (h : Dist j l k) {z y : Fin m → ℕ} {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ z b)
    (hzR : ∀ x, z x ≤ R x) (hy : ∀ x, y x ≤ cap R z x) (ha : y a + 1 ≤ cap R z a) :
    Mv (tb j l R z y) (tb j l R (mv z a b) y) := by
  refine ⟨a, b, j, k, hab, h.jk, fun x c => ?_⟩
  have e1 := hy x; have e2 := hzR x
  simp only [cap] at e1 ha
  rcases h.all c with rfl | rfl | rfl
  · simp only [tb_j, unit, h.jk, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp [mv, hab]
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]; omega
      · simp [mv, c1, c2]
  · simp [tb_l h, unit, h.jl.symm, h.lk]
  · simp only [tb_k h, unit, h.jk.symm, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp [mv, hab]; omega
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]; omega
      · simp [mv, c1, c2]

/-- The same with the unit in column `l`. -/
theorem cross_l (h : Dist j l k) {z y : Fin m → ℕ} {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ z b)
    (hzR : ∀ x, z x ≤ R x) (hy : ∀ x, y x ≤ cap R z x) (ha : 1 ≤ y a) :
    Mv (tb j l R z y) (tb j l R (mv z a b) (mv y b a)) := by
  refine ⟨a, b, j, l, hab, h.jl, fun x c => ?_⟩
  have e1 := hy x; have e2 := hzR x
  simp only [cap] at e1
  rcases h.all c with rfl | rfl | rfl
  · simp only [tb_j, unit, h.jl, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp [mv, hab]
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]; omega
      · simp [mv, c1, c2]
  · simp only [tb_l h, unit, h.jl.symm, and_false, if_false, and_true]
    by_cases c1 : x = a
    · subst c1; simp [mv, hab]; omega
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]
      · simp [mv, c1, c2]
  · simp only [tb_k h, unit, h.jk.symm, h.lk.symm, and_false, if_false]
    by_cases c1 : x = a
    · subst c1; simp [mv, hab]; omega
    · by_cases c2 : x = b
      · subst c2; simp [mv, c1]; omega
      · simp [mv, c1, c2]

/-- the tables whose column `j` is in `Z` -/
def Over (R : Fin m → ℕ) (S : Fin 3 → ℕ) (j : Fin 3) (Z : Set (Fin m → ℕ)) : Set (Fin m → Fin 3 → ℕ) :=
  {T | T ∈ Cls R S ∧ (fun x => T x j) ∈ Z}

/-- **A walk of column `j`.** -/
theorem walk (P : (Fin m → ℕ) → (Fin m → ℕ) → Prop) (h : Dist j l k) (hRS : ∑ x, R x = ∑ c, S c) {Z : Set (Fin m → ℕ)} {u u' : Fin m → ℕ}
    (hZ : ∀ z ∈ Z, (∀ x, z x ≤ R x) ∧ ∑ x, z x = S j)
    (hgo : ∀ z ∈ Z, ∀ z' ∈ Z, St z z' → ∀ y ∈ Ly (cap R z) (S l), P z y →
      ∃ y1 y2, Ex (cap R z) y y1 ∧ Mv (tb j l R z y1) (tb j l R z' y2) ∧ y2 ∈ Ly (cap R z') (S l) ∧ P z' y2)
    (ht : Trav St Z u u') {y : Fin m → ℕ} (hy : y ∈ Ly (cap R u) (S l)) (hok : P u y) :
    ∃ y1 ∈ Ly (cap R u') (S l), P u' y1 ∧
      ∀ y2, Ex (cap R u') y1 y2 → Trav Mv (Over R S j Z) (tb j l R u y) (tb j l R u' y2) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := ht
  have key : ∀ (L : List (Fin m → ℕ)) (u : Fin m → ℕ) (y : Fin m → ℕ), L.head? = some u → L.getLast? = some u' →
      L.Nodup → L.IsChain St → (∀ z ∈ L, z ∈ Z) → y ∈ Ly (cap R u) (S l) → P u y →
      ∃ y1 ∈ Ly (cap R u') (S l), P u' y1 ∧
        ∀ y2, Ex (cap R u') y1 y2 → Trav Mv (Over R S j {z | z ∈ L}) (tb j l R u y) (tb j l R u' y2) := by
    intro L
    induction L with
    | nil => intro u y h1; simp at h1
    | cons z L ih =>
      intro u y h1 h2 h3 h4 hL hy hok
      simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
      have hz := hZ z (hL z (by simp))
      have hfib : ∀ y', Ex (cap R z) y y' → Trav Mv (Over R S j {z' | z' = z}) (tb j l R z y) (tb j l R z y') :=
        fun y' he => fib_trav h hz.1 hz.2 hRS hy.2 he
      cases L with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h2; subst h2
        exact ⟨y, hy, hok, fun y2 he => (hfib y2 he).congr (by simp [Over])⟩
      | cons z' L =>
        obtain ⟨hzz, h4'⟩ := List.isChain_cons_cons.1 h4
        obtain ⟨y1, y2, e1, e2, e3, e4⟩ := hgo z (hL z (by simp)) z' (hL z' (by simp)) hzz y hy hok
        obtain ⟨y3, f1, f2, f3⟩ := ih z' y2 rfl (by simpa using h2) (List.nodup_cons.1 h3).2 h4'
          (fun w hw => hL w (List.mem_cons_of_mem _ hw)) e3 e4
        refine ⟨y3, f1, f2, fun y4 he => ((hfib y1 e1).append e2 (f3 y4 he) ?_).congr ?_⟩
        · refine Set.disjoint_left.2 fun T hT hT' => (List.nodup_cons.1 h3).1 ?_
          have a1 := hT.2; have a2 := hT'.2
          simp only [Set.mem_setOf_eq] at a1 a2
          rwa [a1] at a2
        · ext T
          simp only [Over, Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
          tauto
  obtain ⟨y1, a1, a2, a3⟩ := key L u y h1 h2 h3 h4 (fun z hz => (h5 z).1 hz) hy hok
  refine ⟨y1, a1, a2, fun y2 he => (a3 y2 he).congr ?_⟩
  ext T; simp only [Over, Set.mem_setOf_eq, h5]

end NaturalCut
