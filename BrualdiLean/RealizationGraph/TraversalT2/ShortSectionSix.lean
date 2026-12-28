import Mathlib.Combinatorics.SimpleGraph.Basic
import BrualdiLean.RealizationGraph.TraversalT2.PaperNumbering

/-!
# Lemma 2.9 and Section 6 of Paper-compositions at the printed strength

The formal proof of Theorem 1.3 (`ThreeBins.suff`, written by the contingency_tables lane) uses
Lemmas 2.9 and 6.1 only in the special cases it needs (`ThreeBins.strip2`, `ThreeBins.covL`,
`ThreeBins.covU`). This file states and proves the two lemmas as printed. It also proves that the
two formal definitions of blocked pairs agree: the eighteen profile entries (`BadStar`,
`SmallFactorStar`) used by the paper-numbered statements, and the coordinate definition
(`ThreeBins.Blocked`, `ThreeBins.Exceptional`), which is Definition 2.5 on actively normalized
presentations.

Notation. Indices of a strip start at `0` here, at `1` in the paper. In a view `(a, b, e)` of the
three coordinates, `Ly c s` is the graph `Γ(c, s)`, its row `R_t` is `{x ∈ Ly c s | x a = t}`, and
`Q a b 0 t 0 (c b) 0 (c e) s` is `G_{≤t}`, the subgraph induced by the rows `R_0, ..., R_t`.
Vertices of a row are ordered by the column coordinate `x b`. `Trav St P x y` says that `P` has a
Hamilton path from `x` to `y` whose steps are unit transfers.
-/

namespace BrualdiInterchange.TraversalT2.SectionSix

open NaturalCut ThreeBins

/-- A **strip** (Section 2.4): a sequence of distinct vertices in which any two terms whose
indices differ by one or two are adjacent. -/
def IsStrip {V : Type*} (G : SimpleGraph V) (z : List V) : Prop :=
  z.Nodup ∧ ∀ (i j : ℕ) (x y : V), z[i]? = some x → z[j]? = some y → (j = i + 1 ∨ j = i + 2) →
    G.Adj x y

-- Construct the three parts on the indices, with m the last index.
private theorem strip_indices {m c d : ℕ} (hd : d ≤ m) (hcd : c < d)
    (h : c + 2 ≤ d ∨ c = 0 ∨ d = m) :
    Trav (fun i j : ℕ => i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2) (Set.Icc 0 m) c d := by
  let step := fun i j : ℕ => i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2
  have rev : ∀ i j, step i j → step j i := fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩
  have single (i : ℕ) : Trav step (Set.Icc i i) i i := by
    rw [Set.Icc_self]
    exact Trav.single step i
  have join {l k n a x y b : ℕ} (L : Trav step (Set.Icc l k) a x)
      (R : Trav step (Set.Icc (k + 1) n) y b) (edge : step x y) :
      Trav step (Set.Icc l n) a b := by
    refine (L.append edge R ?_).congr ?_
    · exact Set.disjoint_left.mpr fun i hi hj => Nat.not_succ_le_self k (hj.1.trans hi.2)
    · have hl := Set.mem_Icc.mp L.right_mem
      have hr := Set.mem_Icc.mp R.left_mem
      ext i
      simp only [Set.mem_union, Set.mem_Icc]
      omega
  -- Reversing after each extension makes the two passes in steps of two.
  have left (k : ℕ) : Trav step (Set.Icc 0 k) k (k - 1) := by
    induction k with
    | zero => exact single 0
    | succ k ih => exact (join ih (single (k + 1)) (by unfold step; omega)).symm rev
  have right (k : ℕ) (hk : k ≤ m) : Trav step (Set.Icc k m) (min (k + 1) m) k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [min_eq_right (by omega)]
      exact single m
    | of_succ k hkm ih =>
      rw [min_eq_left hkm]
      exact (join (single k) ih (by unfold step; omega)).symm rev
  have middle (k : ℕ) (hk : c + 1 ≤ k) : Trav step (Set.Icc (c + 1) k) (c + 1) k := by
    induction k, hk using Nat.le_induction with
    | base => exact single (c + 1)
    | succ k _ ih => exact join ih (single (k + 1)) (by unfold step; omega)
  cases d with
  | zero => omega
  | succ k =>
    by_cases gap : c < k
    · have L := join (left c) (middle k gap) (by unfold step; omega)
      exact join L (right (k + 1) hd) (by unfold step; omega)
    · -- No middle. At least one of the two parts is a singleton.
      have hk : k = c := by omega
      subst k
      exact join (left c) (right (c + 1) hd) (by unfold step; omega)

/-- **Lemma 2.9 (strips).** Let `z` be a strip with `M` terms, and let `c < d` be indices. If
`d ≥ c + 2`, or `c` is the first index, or `d` is the last, then there is a path from the term at
`c` to the term at `d` through all the terms of the strip. (Indices from `0`: the printed `c = 1`
and `d = M` are `c = 0` and `d + 1 = z.length`.) -/
theorem lemma_2_9 {V : Type*} {G : SimpleGraph V} {z : List V} (hz : IsStrip G z) {c d : ℕ}
    {zc zd : V} (hc : z[c]? = some zc) (hd : z[d]? = some zd) (hcd : c < d)
    (h : c + 2 ≤ d ∨ c = 0 ∨ d + 1 = z.length) :
    Trav G.Adj {x | x ∈ z} zc zd := by
  obtain ⟨hdlt, _⟩ := List.getElem?_eq_some_iff.mp hd
  have path := strip_indices (m := z.length - 1) (by omega) hcd (by omega)
  -- Only indices in the interval are used, so the default value is immaterial.
  let f := fun i : ℕ => z[i]?.getD zc
  have get (i : ℕ) (hi : i ∈ Set.Icc 0 (z.length - 1)) : z[i]? = some (f i) := by
    rw [Set.mem_Icc] at hi
    simp [f, List.getElem?_eq_getElem (show i < z.length by omega)]
  have inj : Set.InjOn f (Set.Icc 0 (z.length - 1)) := by
    intro i hi j hj eq
    obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.mp (get i hi)
    obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.mp (get j hj)
    exact hz.1.getElem_inj_iff.mp (ei.trans (eq.trans ej.symm))
  have edges : ∀ i ∈ Set.Icc 0 (z.length - 1), ∀ j ∈ Set.Icc 0 (z.length - 1),
      (i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2) → G.Adj (f i) (f j) := by
    intro i hi j hj step
    rcases lt_or_gt_of_ne step.1 with lt | gt
    · exact hz.2 i j _ _ (get i hi) (get j hj) (by omega)
    · exact (hz.2 j i _ _ (get j hj) (get i hi) (by omega)).symm
  have result := path.image f inj edges
  rw [show f c = zc by simp [f, hc], show f d = zd by simp [f, hd]] at result
  refine result.congr (Set.ext fun x => ?_)
  change (∃ i ∈ Set.Icc 0 (z.length - 1), f i = x) ↔ x ∈ z
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, get i hi⟩
  · rintro ⟨i, hi⟩
    have hlt := (List.getElem?_eq_some_iff.mp hi).choose
    exact ⟨i, Set.mem_Icc.mpr (by omega), by simp [f, hi]⟩

variable {c : Fin 3 → ℕ} {s : ℕ} {a b e : Fin 3}

-- The column bounds in the statement identify the ends supplied by first_ex and last_ex.
-- This also works when the two ends coincide.
private theorem row_of_bounds (h : Dist a b e) {t : ℕ} {u p : Fin 3 → ℕ}
    (hu : u ∈ Ly c s) (hp : p ∈ Ly c s) (hut : u a = t) (hpt : p a = t)
    (bounds : ∀ x ∈ Ly c s, x a = t → u b ≤ x b ∧ x b ≤ p b) :
    Trav St (Q a b t t 0 (c b) 0 (c e) s) u p := by
  rw [Ly_Q h] at hu hp bounds
  obtain ⟨l, hl, hla, hlb, first⟩ := first_ex h hu
  obtain ⟨r, hr, hra, hrb, last⟩ := last_ex h hp
  have hleft := (bounds l hl (hla.trans hut)).1
  have hright := (bounds r hr (hra.trans hpt)).2
  rw [mem_Q h] at hu hp hl hr
  have el : l = u := (eq3 h).mpr (by omega)
  have er : r = p := (eq3 h).mpr (by omega)
  subst l r
  exact ThreeBins.row h ((mem_Q h).mpr (by omega)) ((mem_Q h).mpr (by omega)) first last

/-- **Lemma 6.1 (the rows on one side), for `G_{≤t}`.** Let `Γ(c, s)` be given by an actively
normalized presentation (`Norm c s`), fix the view `(a, b, e)`, and let `u` and `p` be vertices of
the row `R_t`. If `t > 0` and `p ≠ u`, then `G_{≤t}` has a Hamilton path from `u` to `p`. If
`t = 0`, it has one when `u` and `p` are the two ends of `R_0`, or when `R_0 = {u}` and `p = u`. -/
theorem lemma_6_1_lower (h : Dist a b e) (N : Norm c s) {t : ℕ} {u p : Fin 3 → ℕ}
    (hu : u ∈ Ly c s) (hp : p ∈ Ly c s) (hut : u a = t) (hpt : p a = t) :
    (0 < t → p ≠ u → Trav St (Q a b 0 t 0 (c b) 0 (c e) s) u p) ∧
    (t = 0 →
      ((u ≠ p ∧ ((∀ x ∈ Ly c s, x a = 0 → u b ≤ x b ∧ x b ≤ p b) ∨
                  (∀ x ∈ Ly c s, x a = 0 → p b ≤ x b ∧ x b ≤ u b))) ∨
       ((∀ x ∈ Ly c s, x a = 0 → x = u) ∧ p = u)) →
      Trav St (Q a b 0 t 0 (c b) 0 (c e) s) u p) := by
  constructor
  · intro ht hne
    rw [Ly_Q h, mem_Q h] at hu hp
    have hs := (N a).2.2
    rw [h.sum] at hs
    refine ThreeBins.top h ((mem_Q h).mpr (by omega)) ((mem_Q h).mpr (by omega))
      hut hpt hne.symm ⟨P a b s 0 (s - c e), P_mem h (by omega) (by omega), ?_⟩
    rw [(P_n h _ _).1]
    exact ht
  · rintro rfl (⟨_, he | he⟩ | ⟨hall, hpu⟩)
    · exact row_of_bounds h hu hp hut hpt he
    · exact sy (row_of_bounds h hp hu hpt hut he)
    · apply row_of_bounds h hu hp hut hpt
      intro x hx hxt
      rw [hall x hx hxt, hpu]
      exact ⟨le_rfl, le_rfl⟩

/-- **Lemma 6.1 (the rows on one side), for `G_{≥t}`**: the last sentence of the lemma, with
`t < a_i` and `t = a_i` in place of `t > 0` and `t = 0`. `G_{≥t}` is
`Q a b t (c a) 0 (c b) 0 (c e) s`. -/
theorem lemma_6_1_upper (h : Dist a b e) (N : Norm c s) {t : ℕ} {u p : Fin 3 → ℕ}
    (hu : u ∈ Ly c s) (hp : p ∈ Ly c s) (hut : u a = t) (hpt : p a = t) :
    (t < c a → p ≠ u → Trav St (Q a b t (c a) 0 (c b) 0 (c e) s) u p) ∧
    (t = c a →
      ((u ≠ p ∧ ((∀ x ∈ Ly c s, x a = c a → u b ≤ x b ∧ x b ≤ p b) ∨
                  (∀ x ∈ Ly c s, x a = c a → p b ≤ x b ∧ x b ≤ u b))) ∨
       ((∀ x ∈ Ly c s, x a = c a → x = u) ∧ p = u)) →
      Trav St (Q a b t (c a) 0 (c b) 0 (c e) s) u p) := by
  constructor
  · intro ht hne
    rw [Ly_Q h, mem_Q h] at hu hp
    have hcap := (N a).2.1
    have hs := (N e).2.2
    rw [h.sum] at hs
    refine ThreeBins.bot h ((mem_Q h).mpr (by omega)) ((mem_Q h).mpr (by omega))
      hut hpt hne.symm ⟨P a b s (c a) (s - c a), P_mem h (by omega) (by omega), ?_⟩
    rw [(P_n h _ _).1]
    exact ht
  · rintro rfl (⟨_, he | he⟩ | ⟨hall, hpu⟩)
    · exact row_of_bounds h hu hp hut hpt he
    · exact sy (row_of_bounds h hp hu hpt hut he)
    · apply row_of_bounds h hu hp hut hpt
      intro x hx hxt
      rw [hall x hx hxt, hpu]
      exact ⟨le_rfl, le_rfl⟩

variable {u v : Fin 3 → ℕ}

/-- **The two definitions of blocked pairs agree.** On every input of Theorem 1.3 (positive
capacities, proper sum, distinct vertices), the pair is blocked in the sense of the eighteen
profile entries (`BadStar`) exactly when it is blocked in the coordinate sense
(`ThreeBins.Blocked`). Both are the pairs that are not the ends of a Hamilton path:
`theorem_1_3` and `ThreeBins.three_bins`. -/
theorem blocked_agreement (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i)
    (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v) :
    (lay c s).BadStar (List.ofFn u) (List.ofFn v) ↔ Blocked c s u v := by
  have hd : (lay c s).dimension = 3 := by simp [BoundedCompositionLayer.dimension, lay]
  have hp : (lay c s).PositiveCapacities := by
    intro i
    have hi : i.val < 3 := Nat.lt_of_lt_of_eq i.isLt hd
    have he : (lay c s).capacity i.val = c ⟨i.val, hi⟩ := lay_cap ⟨i.val, hi⟩
    rw [he]
    exact hc _
  have hr : (lay c s).ProperRank := ⟨h0, by
    change s < (List.ofFn c).sum
    rwa [List.sum_ofFn]⟩
  have hh := (lay c s).theorem_1_3 hp hr hd _ _ (lay_mem.mpr hu) (lay_mem.mpr hv)
    (fun e => hne (List.ofFn_injective e))
  rw [lay_path hu hv, three_bins hc h0 h1 hu hv hne] at hh
  exact not_iff_not.mp hh.symm

/-- The two vertices of a corridor pair are adjacent. -/
theorem corridor_step (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v)
    (h : Corridor (Ly c s) u v) : St u v := by
  obtain ⟨i, hi, _, _, all⟩ := h
  let j := i.succAbove 0
  let k := i.succAbove 1
  have d : Dist i j k := ⟨Fin.ne_succAbove _ _, Fin.ne_succAbove _ _,
    Fin.succAbove_right_injective.ne (by simp)⟩
  rw [Ly_Q d, mem_Q d] at hu hv
  have hd : u j ≠ v j := fun he => hne ((eq3 d).mpr (by omega))
  have no : ∀ y, min (u j) (v j) < y → y < max (u j) (v j) → False := by
    intro y hy hy'
    have m : P i j s (u i) y ∈ Ly c s := by
      rw [Ly_Q d]
      exact P_mem d (by omega) (by omega)
    obtain ⟨p1, p2, _⟩ := P_n (s := s) d (u i) y
    rcases all _ m p1 with q | q <;> rw [q] at p2 <;> omega
  have hgap : max (u j) (v j) ≤ min (u j) (v j) + 1 := by
    by_contra! hgap
    exact no _ (Nat.lt_succ_self _) hgap
  exact st3 d (by omega) (by omega) (Or.inl hi)

/-- **The two definitions of exceptional pairs agree.** On every input of Theorem 1.3, the pair
is exceptional in the sense of the eighteen profile entries (`SmallFactorStar`) exactly when its
actively normalized form is a pair of Table 1 up to the order of the coordinates, the complement
map and the order of the pair (`ThreeBins.Exceptional`), which is Definition 2.5. -/
theorem exceptional_agreement (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i)
    (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v) :
    (lay c s).SmallFactorStar (List.ofFn u) (List.ofFn v) ↔
      Exceptional (ThreeBins.cap c s) (rk c s) (fun i => u i - lo c s i)
        (fun i => v i - lo c s i) := by
  constructor
  · intro h
    rcases (blocked_agreement hc h0 h1 hu hv hne).mp (Or.inr h) with hcor | hex
    · exact False.elim (h.2.2.2.2.1 ⟨lay_mem.mpr hu, lay_mem.mpr hv,
        Or.inl (lay_transfer.mpr (corridor_step hu hv hne hcor))⟩)
    · exact hex
  · rintro ⟨a, b, e, d, h | h⟩
    · exact table_bad d hc h0 h1 hu hv h
    · exact small_symm (table_bad d hc h0 h1 hv hu h)

end BrualdiInterchange.TraversalT2.SectionSix
