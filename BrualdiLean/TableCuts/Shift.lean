/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.NaturalCut.Exits

/-!
# Small facts on Hamilton paths of sets

Used by the files on tables and by the files on three bins (`Rows.lean` and what follows), which need nothing else from the files on tables.
-/

namespace TableCuts

open Finset Function NaturalCut

theorem Trav.congr_iff {α : Type*} {r : α → α → Prop} {P Q : Set α} {a b : α} (h : Trav r P a b) (e : ∀ x, x ∈ P ↔ x ∈ Q) :
    Trav r Q a b := h.congr (Set.ext e)

/-- two vertices -/
theorem trav_pair {α : Type*} {r : α → α → Prop} {a b : α} (hne : a ≠ b) (h : r a b) : Trav r {a, b} a b :=
  ⟨[a, b], by simp, by simp, by simp [hne], by simp [h], by simp⟩

/-- three vertices -/
theorem trav_three {α : Type*} {r : α → α → Prop} {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (hab : r a b)
    (hbc : r b c) : Trav r {a, b, c} a c :=
  ⟨[a, b, c], by simp, by simp, by simp [h1, h2, h3], by simp [hab, hbc], by simp⟩

/-- all vectors moved by `w` -/
theorem trav_shift {c : Fin 3 → ℕ} {s : ℕ} {y y' : Fin 3 → ℕ} (h : Trav St (Ly c s) y y') (w : Fin 3 → ℕ) :
    Trav St (Bx w (c + w) (s + ∑ x, w x)) (y + w) (y' + w) := by
  have t := h.image (s := St) (fun x => x + w) (fun x _ y _ e => add_right_cancel e) (fun x _ y _ hxy => by
    obtain ⟨p, q, h1, h2, rfl⟩ := hxy
    refine ⟨p, q, h1, by simp only [Pi.add_apply]; omega, ?_⟩
    funext z; simp only [mv, Pi.add_apply]
    split_ifs with e1 e2
    · omega
    · subst e2; omega
    · rfl)
  refine Trav.congr_iff t fun z => ?_
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun i => ⟨by simp, by simp only [Pi.add_apply]; have := (h1 i).2; omega⟩, ?_⟩
    simp only [Pi.add_apply, sum_add_distrib, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => z i - w i, ⟨fun i => ⟨Nat.zero_le _, by have := (h1 i).2; simp only [Pi.add_apply] at this; show z i - w i ≤ c i; omega⟩, ?_⟩, ?_⟩
    · show ∑ i, (z i - w i) = s
      have : ∑ i, (z i - w i) + ∑ i, w i = ∑ i, z i := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by have := (h1 i).1; omega
      omega
    · funext i; simp only [Pi.add_apply]; have := (h1 i).1; omega

end TableCuts
