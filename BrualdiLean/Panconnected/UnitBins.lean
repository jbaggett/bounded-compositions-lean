/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Cut

/-! # Case 2 of the printed proof: four bins, and the bins that separate the ends have capacity one -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected

open Finset

instance : DecidableRel (Adj (ι := Fin 4)) := fun x y => by unfold Adj; infer_instance

instance (a : Fin 4 → ℕ) (s : ℕ) : DecidablePred (Vert a s) := fun x => by
  unfold Vert; infer_instance

theorem vert_vec {a1 a2 a3 a4 s x1 x2 x3 x4 : ℕ} : Vert ![a1, a2, a3, a4] s ![x1, x2, x3, x4] ↔
    (x1 ≤ a1 ∧ x2 ≤ a2 ∧ x3 ≤ a3 ∧ x4 ≤ a4) ∧ x1 + x2 + x3 + x4 = s := by
  simp [Vert, Fin.forall_fin_succ, Fin.sum_univ_succ, add_assoc]

theorem eq_vec (x : Fin 4 → ℕ) : x = ![x 0, x 1, x 2, x 3] := by
  funext i; fin_cases i <;> rfl

theorem vec_inj {x1 x2 x3 x4 y1 y2 y3 y4 : ℕ} :
    ![x1, x2, x3, x4] = ![y1, y2, y3, y4] ↔ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 := by
  simp [Matrix.vecCons_inj]

/-- The placements with a fixed entry `e` in bin 2, in the order of `2 x_3 + x_1`. -/
def strip (e S n : ℕ) : Fin 4 → ℕ := ![n % 2, e, n / 2, S - n % 2 - n / 2]

theorem adj_strip {e S m n : ℕ} (h : Near m n) (hm : (m + 1) / 2 ≤ S) (hn : (n + 1) / 2 ≤ S) :
    Adj (strip e S m) (strip e S n) := by
  have key : ∀ m n, m < n → n ≤ m + 2 → (n + 1) / 2 ≤ S → Adj (strip e S m) (strip e S n) := by
    intro m n h1 h2 h3
    rcases (by omega : n = m + 2 ∨ (n = m + 1 ∧ m % 2 = 0) ∨ (n = m + 1 ∧ m % 2 = 1)) with
      rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨3, 2, by decide, ?_⟩
      funext i
      fin_cases i <;> simp [strip, Pi.single_apply] <;> omega
    · refine ⟨3, 0, by decide, ?_⟩
      funext i
      fin_cases i <;> simp [strip, Pi.single_apply] <;> omega
    · refine ⟨0, 2, by decide, ?_⟩
      funext i
      fin_cases i <;> simp [strip, Pi.single_apply] <;> omega
  obtain ⟨h1, h2, h3⟩ := h
  rcases Nat.lt_or_gt_of_ne h1 with h | h
  · exact key m n h h3 hn
  · exact adj_symm _ _ (key n m h h2 hm)

theorem strip_injective {e S m n : ℕ} (h : strip e S m = strip e S n) : m = n := by
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [strip] at h0 h2
  omega

/-- Along one strip: from `strip c` to `strip (c + 2)` with any number of vertices from two on. -/
theorem path_strip {α β e S c t : ℕ} (he : e ≤ 1) (hlo : 2 * (S - β) - 1 ≤ c)
    (hhi : c + 2 ≤ min (2 * α + 1) (2 * S)) (ht : 2 ≤ t)
    (ht' : t + (2 * (S - β) - 1) ≤ min (2 * α + 1) (2 * S) + 1) :
    PathIn (fun x => Vert ![1, 1, α, β] (S + e) x ∧ x 1 = e) Adj (strip e S c) (strip e S (c + 2)) t := by
  refine (path_square hlo hhi ht ht').map (strip e S) (fun x y _ _ h => strip_injective h) ?_ ?_
  · rintro n ⟨h1, h2⟩
    refine ⟨vert_vec.mpr ?_, rfl⟩
    omega
  · rintro m n ⟨-, h1⟩ ⟨-, h2⟩ h
    exact adj_strip h (by omega) (by omega)

/-- The number of placements is at most the total length of the two strips. -/
theorem order_strips {α β s : ℕ} (hs : 1 ≤ s) : order ![1, 1, α, β] s ≤
    (min (2 * α + 1) (2 * s) + 1 - (2 * (s - β) - 1)) +
      (min (2 * α + 1) (2 * (s - 1)) + 1 - (2 * (s - 1 - β) - 1)) := by
  have h : verts ![1, 1, α, β] s ⊆
      (Icc (2 * (s - β) - 1) (min (2 * α + 1) (2 * s))).image (strip 0 s) ∪
      (Icc (2 * (s - 1 - β) - 1) (min (2 * α + 1) (2 * (s - 1)))).image (strip 1 (s - 1)) := by
    intro x hx
    rw [mem_verts, eq_vec x, vert_vec] at hx
    rw [mem_union, mem_image, mem_image]
    rcases (by omega : x 1 = 0 ∨ x 1 = 1) with h1 | h1
    · refine Or.inl ⟨2 * x 2 + x 0, mem_Icc.mpr (by omega), ?_⟩
      rw [eq_vec x]
      funext i
      fin_cases i <;> simp [strip] <;> omega
    · refine Or.inr ⟨2 * x 2 + x 0, mem_Icc.mpr (by omega), ?_⟩
      rw [eq_vec x]
      funext i
      fin_cases i <;> simp [strip] <;> omega
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans (by rw [Nat.card_Icc])
  · exact card_image_le.trans (by rw [Nat.card_Icc])

/-- One step along the last two bins, from `(1,0,b,c)` to `(1,0,b',c')` in the first strip and back
from `(0,1,b',c')` to `(0,1,b,c)` in the second. -/
theorem path_two_strips {α β b c b' c' k : ℕ} (hb : b ≤ α) (hc : c ≤ β) (hb' : b' ≤ α) (hc' : c' ≤ β)
    (hstep : (b' = b + 1 ∧ c = c' + 1) ∨ (b = b' + 1 ∧ c' = c + 1)) (hk : 4 ≤ k)
    (hk' : k ≤ order ![1, 1, α, β] (1 + b + c)) :
    PathIn (Vert ![1, 1, α, β] (1 + b + c)) Adj ![1, 0, b, c] ![0, 1, b, c] k := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + b + c := ⟨_, rfl⟩
  rw [← hs] at hk' ⊢
  have hord := order_strips (α := α) (β := β) (s := s) (by omega)
  obtain ⟨L0, hL0⟩ : ∃ L, L = min (2 * α + 1) (2 * s) + 1 - (2 * (s - β) - 1) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L, L = min (2 * α + 1) (2 * (s - 1)) + 1 - (2 * (s - 1 - β) - 1) :=
    ⟨_, rfl⟩
  rw [← hL0, ← hL1] at hord
  have h2 : 2 ≤ L0 ∧ 2 ≤ L1 := by omega
  obtain ⟨t, t', ht, ht', hle, hle', htt⟩ : ∃ t t', 2 ≤ t ∧ 2 ≤ t' ∧ t ≤ L0 ∧ t' ≤ L1 ∧ t + t' = k :=
    ⟨min L0 (k - 2), k - min L0 (k - 2), by omega, by omega, by omega, by omega, by omega⟩
  -- the point `(x1,e,y,z)` of a strip
  have pt0 : ∀ y z, y + z = b + c → strip 0 s (2 * y + 1) = ![1, 0, y, z] := by
    intro y z h
    funext i
    fin_cases i <;> simp [strip] <;> omega
  have pt1 : ∀ y z, y + z = b + c → strip 1 (s - 1) (2 * y) = ![0, 1, y, z] := by
    intro y z h
    funext i
    fin_cases i <;> simp [strip] <;> omega
  have h0 : PathIn (fun x => Vert ![1, 1, α, β] s x ∧ x 1 = 0) Adj ![1, 0, b, c] ![1, 0, b', c'] t := by
    rw [← pt0 b c rfl, ← pt0 b' c' (by omega)]
    rcases hstep with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact path_strip (e := 0) (by omega) (by omega) (by omega) ht (by omega)
    · exact (path_strip (e := 0) (c := 2 * b' + 1) (by omega) (by omega) (by omega) ht
        (by omega)).symm adj_symm
  have h1 : PathIn (fun x => Vert ![1, 1, α, β] s x ∧ x 1 = 1) Adj ![0, 1, b', c'] ![0, 1, b, c]
      t' := by
    rw [← pt1 b c rfl, ← pt1 b' c' (by omega)]
    have hs1 : s = s - 1 + 1 := by omega
    rcases hstep with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have := (path_strip (α := α) (β := β) (e := 1) (S := s - 1) (c := 2 * b) (t := t') (by omega)
        (by omega) (by omega) ht' (by omega)).symm adj_symm
      rwa [← hs1] at this
    · have := path_strip (α := α) (β := β) (e := 1) (S := s - 1) (c := 2 * b') (t := t') (by omega)
        (by omega) (by omega) ht' (by omega)
      rwa [← hs1] at this
  have hrung : Adj ![1, 0, b', c'] ![0, 1, b', c'] := by
    refine ⟨0, 1, by decide, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  rw [← htt]
  exact (h0.join h1 hrung (by rintro x ⟨-, h⟩ ⟨-, h'⟩; omega)).mono
    (by rintro x (h | h) <;> exact h.1)

/-- **Two separating bins.** -/
theorem path_unit_two {α β b c k : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hb : b ≤ α) (hc : c ≤ β)
    (hk : 2 ≤ k) (hk' : k ≤ order ![1, 1, α, β] (1 + b + c)) :
    PathIn (Vert ![1, 1, α, β] (1 + b + c)) Adj ![1, 0, b, c] ![0, 1, b, c] k := by
  have hu : Vert ![1, 1, α, β] (1 + b + c) ![1, 0, b, c] := vert_vec.mpr (by omega)
  have hv : Vert ![1, 1, α, β] (1 + b + c) ![0, 1, b, c] := vert_vec.mpr (by omega)
  have adj : ∀ {x y : Fin 4 → ℕ} (i j : Fin 4), i ≠ j → x + Pi.single j 1 = y + Pi.single i 1 →
      Adj x y := fun i j h h' => ⟨i, j, h, h'⟩
  -- explicit short lists
  have list : ∀ l : List (Fin 4 → ℕ), l.Nodup → l.IsChain Adj → l.head? = some ![1, 0, b, c] →
      l.getLast? = some ![0, 1, b, c] → (∀ x ∈ l, Vert ![1, 1, α, β] (1 + b + c) x) →
      PathIn (Vert ![1, 1, α, β] (1 + b + c)) Adj ![1, 0, b, c] ![0, 1, b, c] l.length :=
    fun l h1 h2 h3 h4 h5 => ⟨l, rfl, h1, h2, h3, h4, h5⟩
  have huv : Adj ![1, 0, b, c] ![0, 1, b, c] := by
    refine adj 0 1 (by decide) ?_
    funext i; fin_cases i <;> simp [Pi.single_apply]
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
  · refine list [![1, 0, b, c], ![0, 1, b, c]] ?_ ?_ rfl rfl ?_
    · simp [vec_inj]
    · exact List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hu, hv⟩
  · by_cases h : b < α
    · refine list [![1, 0, b, c], ![0, 0, b + 1, c], ![0, 1, b, c]] ?_ ?_ rfl rfl ?_
      · simp [vec_inj]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        constructor
        · refine adj 0 2 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]
        · refine adj 2 1 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hu, vert_vec.mpr (by omega), hv⟩
    · refine list [![1, 0, b, c], ![1, 1, b - 1, c], ![0, 1, b, c]] ?_ ?_ rfl rfl ?_
      · simp [vec_inj]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        constructor
        · refine adj 2 1 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]; omega
        · refine adj 0 2 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hu, vert_vec.mpr (by omega), hv⟩
  · by_cases h1 : b < α ∧ 1 ≤ c
    · exact path_two_strips (b' := b + 1) (c' := c - 1) hb hc (by omega) (by omega) (by omega) hk4 hk'
    by_cases h2 : c < β ∧ 1 ≤ b
    · exact path_two_strips (b' := b - 1) (c' := c + 1) hb hc (by omega) (by omega) (by omega) hk4 hk'
    -- the complete graph on four placements
    have hord := order_strips (α := α) (β := β) (s := 1 + b + c) (by omega)
    rcases (by omega : (b = 0 ∧ c = 0) ∨ (b = α ∧ c = β)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : k = 4 := by omega
      refine list [![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]] ?_ ?_ rfl rfl ?_
      · decide
      · decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hu, vert_vec.mpr (by omega), vert_vec.mpr (by omega), hv⟩
    · obtain rfl : k = 4 := by omega
      refine list [![1, 0, b, c], ![1, 1, b - 1, c], ![1, 1, b, c - 1], ![0, 1, b, c]] ?_ ?_ rfl rfl ?_
      · simp [vec_inj]; omega
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨?_, ?_, ?_⟩
        · refine adj 2 1 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]; omega
        · refine adj 3 2 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply] <;> omega
        · refine adj 0 3 (by decide) ?_
          funext i; fin_cases i <;> simp [Pi.single_apply]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hu, vert_vec.mpr (by omega), vert_vec.mpr (by omega), hv⟩

/-- **Four separating bins:** the octahedron. -/
theorem path_unit_four {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ order ![1, 1, 1, 1] 2) :
    PathIn (Vert ![1, 1, 1, 1] 2) Adj ![1, 0, 1, 0] ![0, 1, 0, 1] k := by
  have hord := order_strips (α := 1) (β := 1) (s := 2) (by omega)
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl
  · exact ⟨[![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1]], rfl, by decide, by decide, rfl, rfl, by decide⟩
  · exact ⟨[![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]], rfl, by decide, by decide,
      rfl, rfl, by decide⟩
  · exact ⟨[![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 1]], rfl,
      by decide, by decide, rfl, rfl, by decide⟩
  · exact ⟨[![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1], ![0, 1, 0, 1]],
      rfl, by decide, by decide, rfl, rfl, by decide⟩

end BrualdiInterchange.Panconnected
