/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Main
import BrualdiLean.RealizationGraph.TraversalT2.ShortSectionSix

/-!
# Lemma 4.5 of Paper-compositions, with the printed proof

`Panconnected.step_unit` (the pancyclicity lane's file, not edited here) proves Lemma 4.5.
Inside one strip it finds the path between two terms two places apart by its own construction
(`Panconnected.path_strip`, from `path_square`). The printed proof instead takes `t` consecutive
terms of the strip, which again form a strip, and applies Lemma 2.9 (`SectionSix.lemma_2_9`) to
them; for `t = 2` it uses the edge. This file proves the strip step that way (`strip_path`) and
repeats, word for word apart from the names, the three proofs above it that use it: `two_strips`
(`Panconnected.path_two_strips`), `unit_two` (`Panconnected.path_unit_two`) and `lemma_4_5`
(`Panconnected.step_unit`). The octahedron, `Panconnected.path_unit_four`, uses no strip and is
reused as it stands.

Notation of `Panconnected`: `strip e S n` is the placement `(n % 2, e, n / 2, S - n % 2 - n / 2)`,
so the strip of the part with `x_2 = e` lists its vertices by the value `n = 2 x_3 + x_1`; indices
of the strip are these values `n`, from `2 (S - β) - 1` to `min (2 α + 1) (2 S)`.
`PathIn P Adj x y k` is a path of unit transfers inside `P` from `x` to `y` with exactly `k`
vertices.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BrualdiInterchange.TraversalT2.ShortUnitBins

open BrualdiInterchange.Panconnected Finset

/-- The unit transfers of `Panconnected` as a simple graph, for `SectionSix.IsStrip`. -/
def unitGraph : SimpleGraph (Fin 4 → ℕ) := SimpleGraph.fromRel Adj

/-- The `t` consecutive terms of a strip from the index `m` on. -/
def subStrip (e S m t : ℕ) : List (Fin 4 → ℕ) := (List.range t).map fun i => strip e S (m + i)

theorem subStrip_length (e S m t : ℕ) : (subStrip e S m t).length = t := by
  simp [subStrip]

theorem subStrip_getElem? {e S m t i : ℕ} (hi : i < t) :
    (subStrip e S m t)[i]? = some (strip e S (m + i)) := by
  simp [subStrip, hi]

theorem mem_subStrip {e S m t : ℕ} {x : Fin 4 → ℕ} :
    x ∈ subStrip e S m t ↔ ∃ i < t, strip e S (m + i) = x := by
  simp [subStrip]

/-- Consecutive terms of a strip form a strip: terms whose indices differ by one or two are
adjacent, as long as every index is at most `2 S`. -/
theorem isStrip_subStrip {e S m t : ℕ} (htop : m + t ≤ 2 * S + 1) :
    SectionSix.IsStrip unitGraph (subStrip e S m t) := by
  refine ⟨(List.nodup_range).map fun i j h => by have := strip_injective h; omega, ?_⟩
  intro i j x y hx hy hij
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [subStrip_length] at hi hj
  simp only [subStrip, List.getElem_map, List.getElem_range]
  rw [unitGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => by have := strip_injective h; omega,
    Or.inl (adj_strip ⟨?_, ?_, ?_⟩ ?_ ?_)⟩ <;> omega

/-- A Hamilton path of the terms of a list without repetition is a path with as many vertices as
the list has terms. -/
theorem pathIn_of_trav {P : (Fin 4 → ℕ) → Prop} {z : List (Fin 4 → ℕ)} {x y : Fin 4 → ℕ}
    (hz : z.Nodup) (hP : ∀ w ∈ z, P w) (h : NaturalCut.Trav unitGraph.Adj {w | w ∈ z} x y) :
    PathIn P Adj x y z.length := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  have perm : l.Perm z := (List.perm_ext_iff_of_nodup h3 hz).mpr fun w => h5 w
  refine ⟨l, perm.length_eq, h3, h4.imp fun p q hpq => ?_, h1, h2, fun w hw => hP w ((h5 w).mp hw)⟩
  rw [unitGraph, SimpleGraph.fromRel_adj] at hpq
  rcases hpq.2 with h | h
  · exact h
  · exact adj_symm _ _ h

/-- **The strip step of Lemma 4.5, as printed.** In a strip, from the term with index `c` to the
term with index `c + 2`, there is a path with `t` vertices for every `t` from two to the length of
the strip. For `t = 2` it is the edge. For `t ≥ 3` choose `t` consecutive terms that contain both;
they form a strip, in which the two are two places apart, and Lemma 2.9 gives a path through all of
them. (The hypotheses are those of `Panconnected.path_strip`, so the proofs below are unchanged.) -/
theorem strip_path {α β e S c t : ℕ} (he : e ≤ 1) (hlo : 2 * (S - β) - 1 ≤ c)
    (hhi : c + 2 ≤ min (2 * α + 1) (2 * S)) (ht : 2 ≤ t)
    (ht' : t + (2 * (S - β) - 1) ≤ min (2 * α + 1) (2 * S) + 1) :
    PathIn (fun x => Vert ![1, 1, α, β] (S + e) x ∧ x 1 = e) Adj (strip e S c) (strip e S (c + 2))
      t := by
  have mem : ∀ n, 2 * (S - β) - 1 ≤ n → n ≤ min (2 * α + 1) (2 * S) →
      Vert ![1, 1, α, β] (S + e) (strip e S n) ∧ strip e S n 1 = e := by
    intro n h1 h2
    refine ⟨vert_vec.mpr ?_, rfl⟩
    omega
  rcases (by omega : t = 2 ∨ 3 ≤ t) with rfl | h3
  · -- the edge
    have h := (pathIn_single (P := fun x => x = strip e S c) (R := Adj) rfl).join
      (pathIn_single (P := fun x => x = strip e S (c + 2)) (R := Adj) rfl)
      (adj_strip ⟨by omega, by omega, by omega⟩ (by omega) (by omega))
      (by intro x hx hx'; rw [hx] at hx'; have := strip_injective hx'; omega)
    exact h.mono (by rintro x (rfl | rfl) <;> exact mem _ (by omega) (by omega))
  · -- the terms with indices `m, ..., m + t - 1`, where `m ≤ c` and `c + 2 ≤ m + t - 1`
    obtain ⟨m, hm⟩ : ∃ m, m = min c (min (2 * α + 1) (2 * S) + 1 - t) := ⟨_, rfl⟩
    have hz := isStrip_subStrip (e := e) (S := S) (m := m) (t := t) (by omega)
    have hc : (subStrip e S m t)[c - m]? = some (strip e S c) := by
      rw [subStrip_getElem? (by omega), show m + (c - m) = c by omega]
    have hd : (subStrip e S m t)[c + 2 - m]? = some (strip e S (c + 2)) := by
      rw [subStrip_getElem? (by omega), show m + (c + 2 - m) = c + 2 by omega]
    have path := SectionSix.lemma_2_9 hz hc hd (by omega) (Or.inl (by omega))
    have result := pathIn_of_trav (P := fun x => Vert ![1, 1, α, β] (S + e) x ∧ x 1 = e) hz.1
      (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := mem_subStrip.mp hw
        exact mem _ (by omega) (by omega)) path
    rwa [subStrip_length] at result

/-- As `Panconnected.path_two_strips`, through `strip_path`. One step along the last two bins,
from `(1,0,b,c)` to `(1,0,b',c')` in the first strip and back from `(0,1,b',c')` to `(0,1,b,c)` in
the second. -/
theorem two_strips {α β b c b' c' k : ℕ} (hb : b ≤ α) (hc : c ≤ β) (hb' : b' ≤ α) (hc' : c' ≤ β)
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
    · exact strip_path (e := 0) (by omega) (by omega) (by omega) ht (by omega)
    · exact (strip_path (e := 0) (c := 2 * b' + 1) (by omega) (by omega) (by omega) ht
        (by omega)).symm adj_symm
  have h1 : PathIn (fun x => Vert ![1, 1, α, β] s x ∧ x 1 = 1) Adj ![0, 1, b', c'] ![0, 1, b, c]
      t' := by
    rw [← pt1 b c rfl, ← pt1 b' c' (by omega)]
    have hs1 : s = s - 1 + 1 := by omega
    rcases hstep with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have := (strip_path (α := α) (β := β) (e := 1) (S := s - 1) (c := 2 * b) (t := t') (by omega)
        (by omega) (by omega) ht' (by omega)).symm adj_symm
      rwa [← hs1] at this
    · have := strip_path (α := α) (β := β) (e := 1) (S := s - 1) (c := 2 * b') (t := t') (by omega)
        (by omega) (by omega) ht' (by omega)
      rwa [← hs1] at this
  have hrung : Adj ![1, 0, b', c'] ![0, 1, b', c'] := by
    refine ⟨0, 1, by decide, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  rw [← htt]
  exact (h0.join h1 hrung (by rintro x ⟨-, h⟩ ⟨-, h'⟩; omega)).mono
    (by rintro x (h | h) <;> exact h.1)

/-- **Two separating bins**, as `Panconnected.path_unit_two`, through `two_strips`. -/
theorem unit_two {α β b c k : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hb : b ≤ α) (hc : c ≤ β)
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
    · exact two_strips (b' := b + 1) (c' := c - 1) hb hc (by omega) (by omega) (by omega) hk4 hk'
    by_cases h2 : c < β ∧ 1 ≤ b
    · exact two_strips (b' := b - 1) (c' := c + 1) hb hc (by omega) (by omega) (by omega) hk4 hk'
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.5 (separating coordinates of capacity one).** Let `d = 4` (four bins of positive
capacity), and let `u ≠ v` be vertices such that every separating coordinate has capacity one. Then
`u` and `v` are joined by a path with `k` vertices for every `k` from `dist(u, v) + 1` to the
order: a path of every length from `dist(u, v)` to `n - 1`. The proof is `Panconnected.step_unit`
with the strip step replaced by the printed one. (`delta u v` is the distance, by
`Panconnected` and Lemma 2.1; `s` is proper whenever two distinct vertices exist.) -/
theorem lemma_4_5 {a : ι → ℕ} {s : ℕ} (h4 : bins a = 4) {u v : ι → ℕ} (hu : Vert a s u)
    (hv : Vert a s v) (hne : u ≠ v) (hone : ∀ i, u i ≠ v i → a i ≤ 1) {k : ℕ}
    (hk : delta u v + 1 ≤ k) (hk' : k ≤ order a s) : PathIn (Vert a s) Adj u v k := by
  obtain ⟨b1, h1⟩ := exists_lt_of_ne hv hu hne.symm
  obtain ⟨b2, h2⟩ := exists_lt_of_ne hu hv hne
  have hb12 : b1 ≠ b2 := by rintro rfl; omega
  have a1 := hone b1 (by omega); have a2 := hone b2 (by omega)
  have u1 := hu.1 b1; have u2 := hu.1 b2; have v1 := hv.1 b1; have v2 := hv.1 b2
  -- the other two bins
  obtain ⟨b3, b4, hb34, hset⟩ := card_eq_two.mp (show
      (((univ.filter fun i => 0 < a i).erase b1).erase b2).card = 2 by
    rw [card_erase_of_mem (by simp [hb12.symm]; omega), card_erase_of_mem (by simp; omega)]
    unfold bins at h4; omega)
  have hmem : ∀ i, (i ≠ b2 ∧ i ≠ b1 ∧ 0 < a i) ↔ (i = b3 ∨ i = b4) := by
    intro i
    have := Finset.ext_iff.mp hset i
    simpa using this
  obtain ⟨h32, h31, a3⟩ := (hmem b3).mpr (Or.inl rfl)
  obtain ⟨h42, h41, a4⟩ := (hmem b4).mpr (Or.inr rfl)
  -- the main computation, for the last two bins in either order
  have main : ∀ b3 b4, b3 ≠ b4 → b3 ≠ b1 → b3 ≠ b2 → b4 ≠ b1 → b4 ≠ b2 → 0 < a b3 → 0 < a b4 →
      (∀ i, i ≠ b1 → i ≠ b2 → i ≠ b3 → i ≠ b4 → a i = 0) → v b3 ≤ u b3 →
      PathIn (Vert a s) Adj u v k := by
    intro b3 b4 hb34 h31 h32 h41 h42 a3 a4 hoff hle
    let b : Fin 4 → ι := ![b1, b2, b3, b4]
    have hb : Function.Injective b := by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp [b] at h ⊢ <;> first | exact absurd h (by assumption) |
        exact absurd h.symm (by assumption)
    have ha : ∀ i, (¬ ∃ j, b j = i) → a i = 0 := by
      intro i hi
      push Not at hi
      exact hoff i (hi 0).symm (hi 1).symm (hi 2).symm (hi 3).symm
    have hu' : Vert (a ∘ b) s (u ∘ b) := (vert_ext hb).mpr (by rw [ext_comp hb ha hu]; exact hu)
    have hv' : Vert (a ∘ b) s (v ∘ b) := (vert_ext hb).mpr (by rw [ext_comp hb ha hv]; exact hv)
    have su : u b1 + u b2 + u b3 + u b4 = s := by
      have := hu'.2; simpa [Fin.sum_univ_succ, b, add_assoc] using this
    have sv : v b1 + v b2 + v b3 + v b4 = s := by
      have := hv'.2; simpa [Fin.sum_univ_succ, b, add_assoc] using this
    refine PathIn.ext hb ha hu hv ?_
    rw [← order_ext hb ha s] at hk'
    have ea : a ∘ b = ![1, 1, a b3, a b4] := by
      funext i; fin_cases i <;> simp [b] <;> omega
    have u3 := hu.1 b3; have u4 := hu.1 b4
    rcases Nat.eq_or_lt_of_le hle with h3 | h3
    · have eu : u ∘ b = ![1, 0, u b3, u b4] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have ev : v ∘ b = ![0, 1, u b3, u b4] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have es : s = 1 + u b3 + u b4 := by omega
      rw [ea, es] at hk' ⊢
      rw [eu, ev]
      exact unit_two a3 a4 u3 u4 (by have := delta_pos hu hv hne; omega) hk'
    · have o3 := hone b3 (by omega)
      have o4 := hone b4 (by omega)
      have v4 := hv.1 b4
      have ea' : a ∘ b = ![1, 1, 1, 1] := by
        rw [ea, show a b3 = 1 by omega, show a b4 = 1 by omega]
      have eu : u ∘ b = ![1, 0, 1, 0] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have ev : v ∘ b = ![0, 1, 0, 1] := by
        funext i; fin_cases i <;> simp [b] <;> omega
      have es : s = 2 := by omega
      rw [ea', es] at hk' ⊢
      rw [eu, ev]
      refine path_unit_four ?_ hk'
      have hd : 2 ≤ delta u v := by
        have h : (u b1 - v b1) + (u b3 - v b3) ≤ delta u v := by
          unfold delta
          rw [← sum_pair (f := fun i => u i - v i) h31.symm]
          exact sum_le_sum_of_subset (subset_univ _)
        omega
      omega
  have hoff : ∀ i, i ≠ b1 → i ≠ b2 → i ≠ b3 → i ≠ b4 → a i = 0 := by
    intro i h1 h2 h3 h4
    by_contra h0
    rcases (hmem i).mp ⟨h2, h1, Nat.pos_of_ne_zero h0⟩ with h | h
    · exact h3 h
    · exact h4 h
  by_cases h : v b3 ≤ u b3
  · exact main b3 b4 hb34 h31 h32 h41 h42 a3 a4 hoff h
  · refine main b4 b3 hb34.symm h41 h42 h31 h32 a4 a3
      (fun i h1 h2 h3 h4 => hoff i h1 h2 h4 h3) ?_
    -- the sums agree, so the other bin has no more balls in `v`
    by_contra h'
    have hlt : ∑ i, u i < ∑ i, v i := by
      have split : ∀ x : ι → ℕ, Vert a s x → x b1 + x b2 + x b3 + x b4 = ∑ i, x i := by
        intro x hx
        have hz : ∀ i ∈ (univ : Finset ι), i ∉ ({b1, b2, b3, b4} : Finset ι) → x i = 0 := by
          intro i _ hi
          simp only [mem_insert, mem_singleton, not_or] at hi
          have := hx.1 i
          rw [hoff i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2] at this
          omega
        rw [← sum_subset (subset_univ _) hz,
          sum_insert (by simp [hb12, h31.symm, h41.symm]),
          sum_insert (by simp [h32.symm, h42.symm]), sum_pair hb34]
        omega
      rw [← split u hu, ← split v hv]
      omega
    rw [hu.2, hv.2] at hlt
    omega

end BrualdiInterchange.TraversalT2.ShortUnitBins
