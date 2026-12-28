/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Cut

/-! # Relabeling bins, dropping empty bins, and exchanging balls with empty places -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BrualdiInterchange.Panconnected

open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## A box on some of the bins -/

/-- Zero balls outside the bins `b j`. -/
noncomputable def ext (b : κ → ι) (x : κ → ℕ) : ι → ℕ := Function.extend b x 0

theorem ext_apply {b : κ → ι} (hb : Function.Injective b) (x : κ → ℕ) (j : κ) :
    ext b x (b j) = x j := hb.extend_apply _ _ _

theorem ext_off {b : κ → ι} (x : κ → ℕ) {i : ι} (hi : ¬ ∃ j, b j = i) : ext b x i = 0 := by
  rw [ext, Function.extend_apply' _ _ _ hi]; rfl

theorem ext_injective {b : κ → ι} (hb : Function.Injective b) : Function.Injective (ext b) := by
  intro x y h
  funext j
  rw [← ext_apply hb x j, ← ext_apply hb y j, h]

theorem sum_ext {b : κ → ι} (hb : Function.Injective b) (x : κ → ℕ) :
    ∑ i, ext b x i = ∑ j, x j :=
  (Fintype.sum_of_injective b hb x (ext b x)
    (fun i hi => ext_off x (by simpa using hi)) fun j => (ext_apply hb x j).symm).symm

theorem vert_ext {b : κ → ι} (hb : Function.Injective b) {a : ι → ℕ} {s : ℕ} {x : κ → ℕ} :
    Vert (a ∘ b) s x ↔ Vert a s (ext b x) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, by rw [sum_ext hb]; exact h2⟩
    by_cases h : ∃ j, b j = i
    · obtain ⟨j, rfl⟩ := h
      rw [ext_apply hb]; exact h1 j
    · rw [ext_off x h]; exact Nat.zero_le _
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, by rw [sum_ext hb] at h2; exact h2⟩
    have := h1 (b j)
    rwa [ext_apply hb] at this

theorem ext_comp {b : κ → ι} (hb : Function.Injective b) {a : ι → ℕ}
    (ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0) {s : ℕ} {x : ι → ℕ} (hx : Vert a s x) :
    ext b (x ∘ b) = x := by
  funext i
  by_cases h : ∃ j, b j = i
  · obtain ⟨j, rfl⟩ := h
    rw [ext_apply hb]; rfl
  · rw [ext_off _ h]
    have := hx.1 i
    rw [ha i h] at this
    omega

theorem adj_ext {b : κ → ι} (hb : Function.Injective b) {x y : κ → ℕ} (h : Adj x y) :
    Adj (ext b x) (ext b y) := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨b i, b j, fun h => hij (hb h), ?_⟩
  funext t
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases ht : ∃ m, b m = t
  · obtain ⟨m, rfl⟩ := ht
    rw [ext_apply hb, ext_apply hb]
    simpa [hb.eq_iff] using Adj.apply h m
  · rw [ext_off _ ht, ext_off _ ht, if_neg (fun h => ht ⟨j, h.symm⟩),
      if_neg (fun h => ht ⟨i, h.symm⟩)]

theorem order_ext {b : κ → ι} (hb : Function.Injective b) {a : ι → ℕ}
    (ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0) (s : ℕ) : order (a ∘ b) s = order a s := by
  unfold order
  rw [← card_image_of_injective (verts (a ∘ b) s) (ext_injective hb)]
  congr 1
  ext x
  simp only [mem_image, mem_verts]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (vert_ext hb).mp hz
  · intro hx
    exact ⟨x ∘ b, (vert_ext hb).mpr (by rw [ext_comp hb ha hx]; exact hx), ext_comp hb ha hx⟩

theorem PathIn.ext {b : κ → ι} (hb : Function.Injective b) {a : ι → ℕ}
    (ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0) {s : ℕ} {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) {k : ℕ} (h : PathIn (Vert (a ∘ b) s) Adj (u ∘ b) (v ∘ b) k) :
    PathIn (Vert a s) Adj u v k := by
  have := h.map (P' := Vert a s) (R' := Adj) (Panconnected.ext b)
    (fun x y _ _ h => ext_injective hb h) (fun x hx => (vert_ext hb).mp hx)
    (fun x y _ _ h => adj_ext hb h)
  rwa [ext_comp hb ha hu, ext_comp hb ha hv] at this

theorem CycleFrom.ext {b : κ → ι} (hb : Function.Injective b) {a : ι → ℕ}
    (ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0) {s : ℕ} {u : ι → ℕ} (hu : Vert a s u)
    (h : CycleFrom (a ∘ b) s (u ∘ b)) : CycleFrom a s u := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.map (Panconnected.ext b), by simpa using h1, h2.map (ext_injective hb), ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map]
    exact h3.imp fun x y hxy => adj_ext hb hxy
  · rw [List.head?_map, h4]
    simp [ext_comp hb ha hu]
  · intro w hw
    rw [List.getLast?_map] at hw
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
    have := adj_ext hb (h5 z hz)
    rwa [ext_comp hb ha hu] at this
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (vert_ext hb).mp ((h6 z).mp hz)
    · intro hx
      exact ⟨x ∘ b, (h6 _).mpr ((vert_ext hb).mpr (by rw [ext_comp hb ha hx]; exact hx)),
        ext_comp hb ha hx⟩

/-! ## The complement -/

/-- Exchange balls with empty places. -/
def compl (a x : ι → ℕ) : ι → ℕ := fun i => a i - x i

theorem compl_compl {a : ι → ℕ} {s : ℕ} {x : ι → ℕ} (hx : Vert a s x) :
    compl a (compl a x) = x := by
  funext i
  have := hx.1 i
  simp only [compl]; omega

theorem vert_compl {a : ι → ℕ} {s : ℕ} {x : ι → ℕ} (hx : Vert a s x) :
    Vert a (∑ i, a i - s) (compl a x) := by
  refine ⟨fun i => Nat.sub_le _ _, ?_⟩
  have : ∑ i, compl a x i + ∑ i, x i = ∑ i, a i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := hx.1 i; simp only [compl]; omega
  rw [hx.2] at this
  omega

theorem adj_compl {a : ι → ℕ} {s : ℕ} {x y : ι → ℕ} (hx : Vert a s x) (hy : Vert a s y)
    (h : Adj x y) : Adj (compl a x) (compl a y) := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨j, i, hij.symm, ?_⟩
  funext t
  have h1 := Adj.apply h t
  have h2 := hx.1 t
  have h3 := hy.1 t
  simp only [Pi.add_apply, Pi.single_apply, compl]
  split_ifs at h1 ⊢ <;> omega

theorem delta_compl {a : ι → ℕ} {s : ℕ} {x y : ι → ℕ} (hx : Vert a s x) (hy : Vert a s y) :
    delta (compl a x) (compl a y) = delta y x := by
  unfold delta
  exact sum_congr rfl fun i _ => by
    have := hx.1 i; have := hy.1 i; simp only [compl]; omega

theorem order_compl {a : ι → ℕ} {s : ℕ} (hs : s ≤ ∑ i, a i) :
    order a (∑ i, a i - s) = order a s := by
  refine card_bij' (fun x _ => compl a x) (fun x _ => compl a x) ?_ ?_ ?_ ?_
  · intro x hx
    have := vert_compl (mem_verts.mp hx)
    rw [Nat.sub_sub_self hs] at this
    exact mem_verts.mpr this
  · intro x hx
    exact mem_verts.mpr (vert_compl (mem_verts.mp hx))
  · intro x hx; exact compl_compl (mem_verts.mp hx)
  · intro x hx; exact compl_compl (mem_verts.mp hx)

theorem PathIn.compl {a : ι → ℕ} {s : ℕ} (hs : s ≤ ∑ i, a i) {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) {k : ℕ}
    (h : PathIn (Vert a (∑ i, a i - s)) Adj (Panconnected.compl a u) (Panconnected.compl a v) k) :
    PathIn (Vert a s) Adj u v k := by
  have := h.map (P' := Vert a s) (R' := Adj) (Panconnected.compl a)
    (fun x y hx hy h => by rw [← compl_compl hx, h, compl_compl hy])
    (fun x hx => by have := vert_compl hx; rwa [Nat.sub_sub_self hs] at this)
    (fun x y hx hy h => adj_compl hx hy h)
  rwa [compl_compl hu, compl_compl hv] at this

end BrualdiInterchange.Panconnected
