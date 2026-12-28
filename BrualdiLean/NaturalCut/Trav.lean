/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Mathlib

/-!
# Hamilton paths of a set, as lists

`Trav r P a b`: there is a list that starts with `a`, ends with `b`, contains every element of `P` exactly
once and nothing else, and in which consecutive elements are related by `r`.
-/

namespace NaturalCut

variable {α β : Type*} {r : α → α → Prop} {P Q : Set α} {a b c d : α}

/-- A Hamilton path of the set `P` from `a` to `b`. -/
def Trav (r : α → α → Prop) (P : Set α) (a b : α) : Prop :=
  ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧ l.IsChain r ∧ ∀ x, x ∈ l ↔ x ∈ P

theorem Trav.left_mem (h : Trav r P a b) : a ∈ P := by
  obtain ⟨l, h1, -, -, -, h5⟩ := h
  exact (h5 a).1 (List.mem_of_mem_head? (by simp [h1]))

theorem Trav.right_mem (h : Trav r P a b) : b ∈ P := by
  obtain ⟨l, -, h2, -, -, h5⟩ := h
  exact (h5 b).1 (List.mem_of_mem_getLast? (by simp [h2]))

theorem Trav.congr (h : Trav r P a b) (e : P = Q) : Trav r Q a b := e ▸ h

theorem Trav.single (r : α → α → Prop) (a : α) : Trav r {a} a a :=
  ⟨[a], by simp, by simp, by simp, by simp, by simp⟩

/-- Two paths and a step between them. -/
theorem Trav.append (h : Trav r P a b) (hbc : r b c) (h' : Trav r Q c d) (hd : Disjoint P Q) :
    Trav r (P ∪ Q) a d := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨l', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨l ++ l', ?_, ?_, ?_, ?_, ?_⟩
  · cases l with
    | nil => simp at h1
    | cons x l => simpa using h1
  · cases l' with
    | nil => simp at h2'
    | cons x l' => rw [List.getLast?_append, h2']; rfl
  · refine List.nodup_append.2 ⟨h3, h3', ?_⟩
    rintro x hx y hy rfl
    exact Set.disjoint_left.1 hd ((h5 x).1 hx) ((h5' x).1 hy)
  · refine List.isChain_append.2 ⟨h4, h4', ?_⟩
    intro x hx y hy
    rw [h2] at hx; rw [h1'] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy; exact hbc
  · intro x; simp [h5, h5']

theorem Trav.symm (hr : ∀ x y, r x y → r y x) (h : Trav r P a b) : Trav r P b a := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  refine ⟨l.reverse, by simpa using h2, by simpa using h1, List.nodup_reverse.2 h3, ?_, by simpa using h5⟩
  rw [List.isChain_reverse]
  exact h4.imp fun x y hxy => hr x y hxy

/-- The image under an injective map that respects the relations. -/
theorem Trav.image {s : β → β → Prop} (f : α → β) (hf : Set.InjOn f P)
    (hs : ∀ x ∈ P, ∀ y ∈ P, r x y → s (f x) (f y)) (h : Trav r P a b) : Trav s (f '' P) (f a) (f b) := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  refine ⟨l.map f, by simp [h1], by simp [h2], ?_, ?_, ?_⟩
  · exact h3.map_on fun x hx y hy e => hf ((h5 x).1 hx) ((h5 y).1 hy) e
  · rw [List.isChain_map]
    exact h4.imp_of_mem_imp fun x y hx hy hxy => hs x ((h5 x).1 hx) y ((h5 y).1 hy) hxy
  · intro y; simp [h5]

/-- If an invariant changes at every step, and the path has an end where it differs, … -/
theorem Trav.mono {s : α → α → Prop} (hrs : ∀ x y, r x y → s x y) (h : Trav r P a b) : Trav s P a b := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  exact ⟨l, h1, h2, h3, h4.imp hrs, h5⟩

end NaturalCut
