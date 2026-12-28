/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.NaturalCut.Trav

/-!
# Boxes of vectors with a given sum

`Bx lo hi s` is the set of the vectors between `lo` and `hi` with sum `s`; `St` is the step that takes a unit from one
coordinate to another.  Paths from `y` to `y + e_a - e_b` are in `BoxEdge`.
-/

namespace NaturalCut

open Finset

variable {d : ℕ}

/-- vectors between `lo` and `hi` with sum `s` -/
def Bx (lo hi : Fin d → ℕ) (s : ℕ) : Set (Fin d → ℕ) := {y | (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧ ∑ i, y i = s}

/-- one unit from `b` to `a` -/
def mv (y : Fin d → ℕ) (a b : Fin d) : Fin d → ℕ := fun c => if c = a then y c + 1 else if c = b then y c - 1 else y c

/-- a step -/
def St (y y' : Fin d → ℕ) : Prop := ∃ a b, a ≠ b ∧ 1 ≤ y b ∧ y' = mv y a b

theorem St.symm {y y' : Fin d → ℕ} (h : St y y') : St y' y := by
  obtain ⟨a, b, h1, h2, rfl⟩ := h
  refine ⟨b, a, h1.symm, by simp [mv], ?_⟩
  funext c; simp only [mv]
  by_cases e : c = a
  · subst e; simp [h1]
  · by_cases e' : c = b
    · subst e'; simp [e]; omega
    · simp [e, e']

end NaturalCut
