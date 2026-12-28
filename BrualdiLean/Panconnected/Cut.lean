/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Graph

/-! # Case 1 of the printed proof: a cut whose upper half has at least four bins -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BrualdiInterchange.Panconnected

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Hamilton cycle, listed from the placement `u`. -/
def CycleFrom (a : ι → ℕ) (s : ℕ) (u : ι → ℕ) : Prop :=
  ∃ l : List (ι → ℕ), 3 ≤ l.length ∧ l.Nodup ∧ l.IsChain Adj ∧ l.head? = some u ∧
    (∀ w, l.getLast? = some w → Adj w u) ∧ ∀ x, x ∈ l ↔ Vert a s x

theorem CycleFrom.length_eq {a : ι → ℕ} {s : ℕ} {l : List (ι → ℕ)} (hnd : l.Nodup)
    (hl : ∀ x, x ∈ l ↔ Vert a s x) : l.length = order a s := by
  rw [order, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [hl]

/-- A border placement all of whose neighbors in the upper half are the placement `v`. -/
def Bad (i : ι) (p : ℕ) (v x : ι → ℕ) : Prop := x i = p ∧ ∀ l, l ≠ i → 0 < x l → mv x l i = v

/-- A border placement has a ball outside bin `i`. -/
theorem exists_ball {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} {x : ι → ℕ} (hx : Vert a s x)
    (hxi : x i = p) (hs : p + 1 ≤ s) : ∃ l, l ≠ i ∧ 0 < x l := by
  by_contra hno
  push Not at hno
  have h : ∑ l, x l = x i := sum_eq_single_of_mem i (mem_univ i) fun l _ hl => by
    have := hno l hl; omega
  rw [hx.2] at h
  omega

/-- The shape of a bad placement. -/
theorem Bad.shape {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} {v x : ι → ℕ} (hx : Vert a s x)
    (hs : p + 1 ≤ s) (h : Bad i p v x) :
    ∃ l, l ≠ i ∧ x l = s - p ∧ (∀ m, m ≠ i → m ≠ l → x m = 0) ∧ v = mv x l i := by
  obtain ⟨l, hl, hxl⟩ := exists_ball hx h.1 hs
  have hv := h.2 l hl hxl
  have hzero : ∀ m, m ≠ i → m ≠ l → x m = 0 := by
    intro m hmi hml
    by_contra h0
    have h1 := (h.2 m hmi (Nat.pos_of_ne_zero h0)).trans hv.symm
    have h2 := congrFun h1 l
    simp only [mv, if_neg hl, if_neg hml.symm, if_true] at h2
    omega
  refine ⟨l, hl, ?_, hzero, hv.symm⟩
  have h1 := hx.2
  rw [← add_sum_erase univ x (mem_univ i), ← add_sum_erase (univ.erase i) x
    (mem_erase.mpr ⟨hl, mem_univ l⟩), sum_eq_zero (fun m hm => by
      obtain ⟨h1, h2⟩ := mem_erase.mp hm
      exact hzero m (ne_of_mem_erase h2) h1), h.1] at h1
  omega

/-- **(b)** At most one border placement is bad. -/
theorem Bad.unique {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} {v x y : ι → ℕ} (hx : Vert a s x)
    (hy : Vert a s y) (hs : p + 2 ≤ s) (h : Bad i p v x) (h' : Bad i p v y) : x = y := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h.shape hx (by omega)
  obtain ⟨m, g1, g2, g3, g4⟩ := h'.shape hy (by omega)
  have hlm : l = m := by
    by_contra hne
    have e1 : v l = s - p - 1 := by rw [h4]; simp [mv, h2]
    have e2 : v l = y l := by rw [g4]; simp [mv, hne, h1]
    rw [g3 l h1 hne] at e2
    omega
  subst hlm
  funext t
  by_cases ht : t = i
  · rw [ht, h.1, h'.1]
  by_cases ht' : t = l
  · rw [ht', h2, g2]
  rw [h3 t ht ht', g3 t ht ht']

/-- **(a)** Among the neighbors of a border placement that is not bad is one that is not `v`. -/
theorem exists_cross {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p + 1 ≤ a i) {v x : ι → ℕ}
    (hx : Vert a s x) (hxi : x i = p) (h : ¬ Bad i p v x) :
    ∃ w, Vert a s w ∧ w i = p + 1 ∧ Adj x w ∧ w ≠ v ∧ ∃ l, l ≠ i ∧ 0 < x l ∧ w = mv x l i := by
  have : ∃ l, l ≠ i ∧ 0 < x l ∧ mv x l i ≠ v := by
    by_contra hno
    push Not at hno
    exact h ⟨hxi, hno⟩
  obtain ⟨l, hl, hxl, hne⟩ := this
  exact ⟨_, vert_mv hx hl hxl (by omega), by simp [mv, hl.symm, hxi], adj_mv hl hxl, hne,
    l, hl, hxl, rfl⟩

/-- A ball that goes through bin `j`. -/
theorem mv_mv {x : ι → ℕ} {i j l : ι} (hl : l ≠ i) (hjl : j ≠ l) (hji : j ≠ i) :
    mv (mv x l j) j i = mv x l i := by
  funext m
  by_cases h1 : m = j
  · subst h1; simp [mv, hjl, hji]
  · by_cases h2 : m = i
    · subst h2; simp [mv, hl.symm, hji.symm]
    · by_cases h3 : m = l
      · subst h3; simp [mv, h1, h2]
      · simp [mv, h1, h2, h3]

/-- Neighbors across the cut come from one ball moved into bin `i`. -/
theorem eq_mv_of_adj {i : ι} {p : ℕ} {x v : ι → ℕ} (hxi : x i = p) (hvi : p + 1 ≤ v i)
    (h : Adj x v) : ∃ l, l ≠ i ∧ 0 < x l ∧ v = mv x l i := by
  obtain ⟨l, j, hlj, h⟩ := h
  have hi := Adj.apply h i
  have hj : i = j := by
    by_contra hne
    rw [if_neg hne] at hi
    split_ifs at hi <;> omega
  subst hj
  obtain ⟨h1, h2⟩ := Adj.eq_mv hlj h
  exact ⟨l, hlj, h1, h2⟩

/-- Along a Hamilton cycle, a path of any number of placements. -/
theorem CycleFrom.walk {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (h : CycleFrom a s u) {t : ℕ}
    (ht : 1 ≤ t) (ht' : t ≤ order a s) : ∃ x, PathIn (Vert a s) Adj u x t := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  have hlen := CycleFrom.length_eq h2 h6
  have := pathIn_take h2 h3 h4 (fun x hx => (h6 x).mp hx) (t := t - 1) (by omega)
  exact ⟨_, by rwa [show t - 1 + 1 = t by omega] at this⟩

/-- **(c)** for `p = 0`: along a Hamilton cycle, a path of `t` or `t + 1` placements whose last one
is not bad. -/
theorem CycleFrom.exists_walk {a : ι → ℕ} {s : ℕ} {u : ι → ℕ} (h : CycleFrom a s u)
    {B : (ι → ℕ) → Prop} (hB : ∀ x y, Vert a s x → Vert a s y → B x → B y → x = y) {t : ℕ}
    (ht : 2 ≤ t) (ht' : t ≤ order a s) :
    ∃ x, ¬ B x ∧ (PathIn (Vert a s) Adj u x t ∨
      (t + 1 ≤ order a s ∧ PathIn (Vert a s) Adj u x (t + 1))) := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  have hlen := CycleFrom.length_eq h2 h6
  have hP : ∀ x ∈ l, Vert a s x := fun x hx => (h6 x).mp hx
  have take : ∀ q (hq : q < l.length), PathIn (Vert a s) Adj u l[q] (q + 1) := fun q hq =>
    pathIn_take h2 h3 h4 hP hq
  have inj : ∀ q r (hq : q < l.length) (hr : r < l.length), B l[q] → B l[r] → q = r := by
    intro q r hq hr hbq hbr
    exact (List.Nodup.getElem_inj_iff h2).mp
      (hB _ _ (hP _ (List.getElem_mem hq)) (hP _ (List.getElem_mem hr)) hbq hbr)
  by_cases hb : B (l[t - 1]'(by omega))
  · by_cases htl : t < order a s
    · refine ⟨l[t]'(by omega), fun hb' => ?_, Or.inr ⟨htl, take t (by omega)⟩⟩
      have := inj _ _ _ _ hb hb'
      omega
    · -- the last placement: go round the cycle the other way
      have hr : PathIn (Vert a s) Adj u (l[1]'(by omega)) t := by
        obtain ⟨rest, rfl⟩ : ∃ rest, l = u :: rest := by
          cases l with
          | nil => simp at h4
          | cons b rest => simp at h4; exact ⟨rest, by rw [h4]⟩
        have hrest : rest ≠ [] := by rintro rfl; simp at h1
        have hlast : (u :: rest).getLast? = some (rest.getLast hrest) := by
          rw [List.getLast?_cons, List.getLast?_eq_some_getLast hrest]; rfl
        refine ⟨u :: rest.reverse, by simp at hlen ⊢; omega, ?_, ?_, rfl, ?_, ?_⟩
        · rw [List.nodup_cons] at h2 ⊢
          exact ⟨by simpa using h2.1, by simpa using h2.2⟩
        · rw [List.isChain_cons]
          refine ⟨?_, ?_⟩
          · intro y hy
            rw [List.head?_reverse, List.getLast?_eq_some_getLast hrest] at hy
            simp only [Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact adj_symm _ _ (h5 _ hlast)
          · rw [List.isChain_reverse]
            exact (List.IsChain.tail h3).imp fun x y hxy => adj_symm x y hxy
        · cases rest with
          | nil => simp at hrest
          | cons b rest => simp [List.getLast?_cons]
        · intro x hx
          exact hP x (by simpa using hx)
      refine ⟨_, fun hb' => ?_, Or.inl hr⟩
      have := inj _ _ _ _ hb hb'
      omega
  · refine ⟨_, hb, Or.inl ?_⟩
    have := take (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this

/-- A step towards `v` that raises a given bin. -/
theorem exists_toward {a : ι → ℕ} {s : ℕ} {w v : ι → ℕ} (hw : Vert a s w) (hv : Vert a s v)
    {i : ι} (hi : w i < v i) :
    ∃ l, l ≠ i ∧ 0 < w l ∧ Vert a s (mv w l i) ∧ delta (mv w l i) v + 1 = delta w v := by
  obtain ⟨l, hl⟩ : ∃ l, v l < w l := by
    by_contra hno
    push Not at hno
    have := sum_lt_sum (fun l _ => hno l) ⟨i, mem_univ i, hi⟩
    rw [hw.2, hv.2] at this
    omega
  have hli : l ≠ i := by rintro rfl; omega
  refine ⟨l, hli, by omega, vert_mv hw hli (by omega) (lt_of_lt_of_le hi (hv.1 i)), ?_⟩
  unfold delta
  rw [← add_sum_erase univ _ (mem_univ l),
    ← add_sum_erase univ (fun j => w j - v j) (mem_univ l)]
  have : ∑ j ∈ univ.erase l, (mv w l i j - v j) = ∑ j ∈ univ.erase l, (w j - v j) := by
    refine sum_congr rfl fun j hj => ?_
    have hjl := ne_of_mem_erase hj
    simp only [mv, if_neg hjl]
    split_ifs with h
    · subst h; omega
    · rfl
  rw [this]
  simp only [mv, if_true]
  omega

theorem exists_lt_of_ne {a : ι → ℕ} {s : ℕ} {w v : ι → ℕ} (hw : Vert a s w) (hv : Vert a s v)
    (h : w ≠ v) : ∃ i, w i < v i := by
  by_contra hno
  push Not at hno
  have h1 := delta_pos hv hw h.symm
  have : delta v w = 0 := sum_eq_zero fun i _ => by have := hno i; omega
  omega

/-- A shortest path: apart from its first vertex, every vertex is nearer to `v`. -/
theorem geodesic {a : ι → ℕ} {s : ℕ} {v : ι → ℕ} (hv : Vert a s v) : ∀ (n : ℕ) (w : ι → ℕ),
    Vert a s w → delta w v = n →
    PathIn (fun x => Vert a s x ∧ (x = w ∨ delta x v < n)) Adj w v (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro w hw h
      have : w = v := by
        by_contra hne
        have := delta_pos hw hv hne; omega
      subst this
      exact pathIn_single ⟨hw, Or.inl rfl⟩
  | succ n ih =>
      intro w hw h
      have hne : w ≠ v := by rintro rfl; rw [delta_self] at h; omega
      obtain ⟨i, hi⟩ := exists_lt_of_ne hw hv hne
      obtain ⟨l, hl, hwl, hw1, hd⟩ := exists_toward hw hv hi
      have h1 := (pathIn_single (P := fun x => x = w) (R := Adj) rfl).join
        (ih _ hw1 (by omega)) (adj_mv hl hwl) (by
          rintro x rfl ⟨-, hx | hx⟩
          · rw [← hx] at hd; omega
          · omega)
      rw [Nat.add_comm 1] at h1
      refine h1.mono ?_
      rintro x (rfl | ⟨hxv, rfl | hx⟩)
      · exact ⟨hw, Or.inl rfl⟩
      · exact ⟨hxv, Or.inr (by omega)⟩
      · exact ⟨hxv, Or.inr (by omega)⟩

/-- The distance is less than the number of placements. -/
theorem delta_lt_order {a : ι → ℕ} {s : ℕ} {w v : ι → ℕ} (hw : Vert a s w) (hv : Vert a s v) :
    delta w v + 1 ≤ order a s := by
  obtain ⟨l, h1, h2, -, -, -, h6⟩ := geodesic hv _ w hw rfl
  rw [← h1, ← List.toFinset_card_of_nodup h2]
  exact card_le_card fun x hx => mem_verts.mpr (h6 x (List.mem_toFinset.mp hx)).1

/-- A proper box has a ball to move and a place to move it to. -/
theorem exists_two_neighbors {a : ι → ℕ} {s : ℕ} (h3 : 3 ≤ bins a) (hs : 0 < s)
    (hs' : s < ∑ i, a i) {w : ι → ℕ} (hw : Vert a s w) :
    ∃ y y', y ≠ y' ∧ Vert a s y ∧ Vert a s y' ∧ Adj w y ∧ Adj w y' := by
  obtain ⟨y, y', hyy, hy, hy', hay, hay', -, -⟩ :=
    exists_two_moves (S := univ.filter fun i => 0 < a i) hw h3
    (fun i hi => (mem_filter.mp hi).2) (by
      by_contra hno
      push Not at hno
      have : ∑ i, w i = 0 := sum_eq_zero fun i _ => by
        by_cases h : 0 < a i
        · have := hno i (by simpa using h); omega
        · have := hw.1 i; omega
      rw [hw.2] at this; omega) (by
      by_contra hno
      push Not at hno
      have : ∑ i, a i ≤ ∑ i, w i := sum_le_sum fun i _ => by
        by_cases h : 0 < a i
        · exact hno i (by simpa using h)
        · omega
      rw [hw.2] at this; omega)
  exact ⟨y, y', hyy, hy, hy', hay, hay'⟩

/-- In a proper box with three or more bins the distance is at most the order minus two. -/
theorem delta_add_two_le {a : ι → ℕ} {s : ℕ} (h3 : 3 ≤ bins a) (hs : 0 < s)
    (hs' : s < ∑ i, a i) {w v : ι → ℕ} (hw : Vert a s w) (hv : Vert a s v) (hne : w ≠ v) :
    delta w v + 2 ≤ order a s := by
  obtain ⟨y, y', hyy, hy, hy', hay, hay'⟩ := exists_two_neighbors h3 hs hs' hw
  obtain ⟨i, hi⟩ := exists_lt_of_ne hw hv hne
  obtain ⟨l, hl, hwl, hw1, hd⟩ := exists_toward hw hv hi
  -- a neighbor `z` of `w` that is not the first step of the shortest path
  obtain ⟨z, hz, haz, hzw⟩ : ∃ z, Vert a s z ∧ Adj w z ∧ z ≠ mv w l i := by
    by_cases h : y = mv w l i
    · exact ⟨y', hy', hay', fun h' => hyy (h.trans h'.symm)⟩
    · exact ⟨y, hy, hay, h⟩
  have hzd : delta w v ≤ 1 + delta z v := by
    have := delta_triangle w z v; rwa [delta_adj haz] at this
  obtain ⟨o, h1, h2, -, -, -, h6⟩ := geodesic hv (delta (mv w l i) v) _ hw1 rfl
  have hwo : w ∉ o := by
    intro h
    rcases (h6 w h).2 with h | h
    · rw [← h] at hd; omega
    · omega
  have hzo : z ∉ o := by
    intro h
    rcases (h6 z h).2 with h | h
    · exact hzw h
    · omega
  have hcard : (z :: w :: o).toFinset.card = delta w v + 2 := by
    rw [List.toFinset_card_of_nodup]
    · simp only [List.length_cons]; omega
    · simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨haz.ne.symm, hzo⟩, hwo, h2⟩
  rw [← hcard]
  refine card_le_card fun x hx => mem_verts.mpr ?_
  simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hx
  rcases hx with rfl | rfl | hx
  · exact hz
  · exact hw
  · exact (h6 x hx).1

/-! ## The case itself -/

/-- Paths in the upper half. -/
theorem Pan.high {a : ι → ℕ} {s : ℕ} {i : ι} {p : ℕ} (hp : p + 1 ≤ a i) (hs : p + 1 ≤ s)
    (h : Pan (highCap a i p) (s - (p + 1))) {w v : ι → ℕ} (hw : Vert a s w) (hwi : p + 1 ≤ w i)
    (hv : Vert a s v) (hvi : p + 1 ≤ v i) (hne : w ≠ v) {k : ℕ} (hk : delta w v + 1 ≤ k)
    (hk' : k ≤ order (highCap a i p) (s - (p + 1))) :
    PathIn (fun x => Vert a s x ∧ p + 1 ≤ x i) Adj w v k := by
  obtain ⟨w, hw', rfl⟩ := exists_lift hp hs hw hwi
  obtain ⟨v, hv', rfl⟩ := exists_lift hp hs hv hvi
  rw [delta_lift] at hk
  refine (h w v hw' hv' (fun h => hne (by rw [h])) k hk hk').map (lift i p)
    (fun x y _ _ h => lift_injective i p h) (fun x hx => ⟨(vert_lift hp hs).mp hx, ?_⟩)
    (fun x y _ _ h => adj_lift.mpr h)
  rw [lift_apply_self]; omega

/-- **Case 1.**  The cut `x i ≤ p` between `u` and `v`, with `u i = p`. -/
theorem cut_step {a : ι → ℕ} {s : ℕ} {u v : ι → ℕ} (hu : Vert a s u) (hv : Vert a s v) {i : ι}
    {p : ℕ} (hui : u i = p) (hvi : p + 1 ≤ v i)
    (hothers : 3 ≤ (univ.filter fun l => l ≠ i ∧ 0 < a l).card)
    (hlow : order (lowCap a i p) s = 1 ∨ (p = 0 ∧ CycleFrom (lowCap a i p) s u) ∨
      (1 ≤ p ∧ Pan (lowCap a i p) s))
    (hhigh : p + 2 ≤ s → Pan (highCap a i p) (s - (p + 1)) ∧ 3 ≤ bins (highCap a i p) ∧
      s - (p + 1) < ∑ l, highCap a i p l)
    {k : ℕ} (hk : delta u v + 1 ≤ k) (hk' : k ≤ order a s) : PathIn (Vert a s) Adj u v k := by
  have hp : p + 1 ≤ a i := hvi.trans (hv.1 i)
  have hs : p + 1 ≤ s := by
    rw [← hv.2]; exact hvi.trans (single_le_sum (fun l _ => Nat.zero_le (v l)) (mem_univ i))
  have hne : u ≠ v := by rintro rfl; omega
  have hd := delta_pos hu hv hne
  have hord := order_eq hp hs (a := a) (s := s) (i := i)
  have hulow : Vert (lowCap a i p) s u := (vert_low (by omega)).mpr ⟨hu, by omega⟩
  have lowmono : ∀ {x t}, PathIn (Vert (lowCap a i p) s) Adj u x t →
      PathIn (fun x => Vert a s x ∧ x i ≤ p) Adj u x t := fun h =>
    h.mono fun x hx => (vert_low (by omega)).mp hx
  have glue : ∀ {x w t t'}, PathIn (fun x => Vert a s x ∧ x i ≤ p) Adj u x t →
      PathIn (fun x => Vert a s x ∧ p + 1 ≤ x i) Adj w v t' → Adj x w → t + t' = k →
      PathIn (Vert a s) Adj u v k := by
    intro x w t t' h1 h2 h3 h4
    rw [← h4]
    exact (h1.join h2 h3 (by rintro x ⟨-, hx⟩ ⟨-, hx'⟩; omega)).mono
      (by rintro x (h | h) <;> exact h.1)
  have hself : PathIn (fun x => Vert a s x ∧ x i ≤ p) Adj u u 1 := pathIn_single ⟨hu, by omega⟩
  -- two border neighbors of `u`, when the lower half has a second placement
  have two : order (lowCap a i p) s ≠ 1 → ∃ y y', y ≠ y' ∧ Vert a s y ∧ Vert a s y' ∧ Adj u y ∧
      Adj u y' ∧ y i = p ∧ y' i = p := by
    intro h1
    obtain ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_two_moves (S := univ.filter fun l => l ≠ i ∧ 0 < a l) hu hothers
      (fun l hl => (mem_filter.mp hl).2.2) (by
        obtain ⟨l, hl, hl'⟩ := exists_ball hu hui hs
        exact ⟨l, by simpa using ⟨hl, lt_of_lt_of_le hl' (hu.1 l)⟩, hl'⟩) (by
        by_contra hno
        push Not at hno
        refine h1 (order_eq_one hulow (Or.inr ?_))
        rw [← hulow.2]
        refine sum_congr rfl fun l _ => ?_
        by_cases h : l = i
        · subst h; simp [lowCap, hui]
        · rw [lowCap, Function.update_of_ne h]
          have := hu.1 l
          by_cases h' : 0 < a l
          · have := hno l (by simpa using ⟨h, h'⟩); omega
          · omega)
    exact ⟨y, y', h1, h2, h3, h4, h5, by rw [h6 i (by simp), hui], by rw [h7 i (by simp), hui]⟩
  have hlowpos := order_pos hulow
  rcases (by omega : s = p + 1 ∨ p + 2 ≤ s) with hs1 | hs2
  · -- the upper half is the single placement `v`
    have hvshape : ∀ l, l ≠ i → v l = 0 := by
      intro l hl
      have h1 := hv.2
      rw [← add_sum_erase univ v (mem_univ i)] at h1
      have h2 : ∑ x ∈ univ.erase i, v x = 0 := by omega
      exact (sum_eq_zero_iff.mp h2) l (mem_erase.mpr ⟨hl, mem_univ l⟩)
    have hhone : order (highCap a i p) (s - (p + 1)) = 1 := by
      obtain ⟨z, hz, -⟩ := exists_lift hp hs hv hvi
      exact order_eq_one hz (Or.inl (by omega))
    have border : ∀ x, Vert a s x → x i = p → Adj x v := by
      intro x hx hxi
      obtain ⟨l, hl, hxl⟩ := exists_ball hx hxi hs
      have h1 := adj_mv hl hxl
      have h2 := vert_mv hx hl hxl (by omega)
      have : mv x l i = v := by
        have h3 : ∑ m, mv x l i m = ∑ m, v m := h2.2.trans hv.2.symm
        have h4 : ∀ m, v m ≤ mv x l i m := by
          intro m
          by_cases hm : m = i
          · subst hm
            have h5 : v m ≤ s := by
              rw [← hv.2]; exact single_le_sum (fun l _ => Nat.zero_le (v l)) (mem_univ m)
            simp [mv, hl.symm, hxi]; omega
          · rw [hvshape m hm]; omega
        funext m
        exact ((sum_eq_sum_iff_of_le fun m _ => h4 m).mp h3.symm m (mem_univ m)).symm
      rwa [this] at h1
    have hend : PathIn (fun x => Vert a s x ∧ p + 1 ≤ x i) Adj v v 1 := pathIn_single ⟨hv, hvi⟩
    rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
    · exact glue hself hend (border u hu hui) rfl
    · obtain ⟨x, hxi, hx⟩ : ∃ x, x i = p ∧ PathIn (Vert (lowCap a i p) s) Adj u x (k - 1) := by
        rcases hlow with h | ⟨hp0, h⟩ | ⟨hp1, h⟩
        · omega
        · obtain ⟨x, h⟩ := h.walk (t := k - 1) (by omega) (by omega)
          have := h.end_mem.1 i
          simp only [lowCap, Function.update_self] at this
          exact ⟨x, by omega, h⟩
        · obtain ⟨y, -, -, hy, -, hay, -, hyi, -⟩ := two (by omega)
          have hylow : Vert (lowCap a i p) s y := (vert_low (by omega)).mpr ⟨hy, by omega⟩
          exact ⟨y, hyi, h u y hulow hylow hay.ne _ (by rw [delta_adj hay]; omega) (by omega)⟩
      have hxv := (vert_low (by omega)).mp hx.end_mem
      exact glue (lowmono hx) hend (border x hxv.1 hxi) (by omega)
  · -- the upper half is panconnected
    obtain ⟨hH, hHb, hHs⟩ := hhigh hs2
    have up : ∀ {w}, Vert a s w → p + 1 ≤ w i → w ≠ v → ∀ {t}, delta w v + 1 ≤ t →
        t ≤ order (highCap a i p) (s - (p + 1)) →
        PathIn (fun x => Vert a s x ∧ p + 1 ≤ x i) Adj w v t := fun hw hwi hne _ h h' =>
      hH.high hp hs hw hwi hv hvi hne h h'
    have slack : ∀ {w}, Vert a s w → p + 1 ≤ w i → w ≠ v →
        delta w v + 2 ≤ order (highCap a i p) (s - (p + 1)) := by
      intro w hw hwi hne
      obtain ⟨w', hw', rfl⟩ := exists_lift hp hs hw hwi
      obtain ⟨v', hv', rfl⟩ := exists_lift hp hs hv hvi
      rw [delta_lift]
      exact delta_add_two_le hHb (by omega) hHs hw' hv' (fun h => hne (by rw [h]))
    -- neighbors of `x` across the cut are near `v` when `x` is a neighbor of `v`
    rcases Nat.lt_or_ge (order (highCap a i p) (s - (p + 1)) + 1) k with hlong | hshort
    · -- long paths
      have : ∃ x, x i = p ∧ Vert a s x ∧ ¬ Bad i p v x ∧
          (PathIn (Vert (lowCap a i p) s) Adj u x (k - order (highCap a i p) (s - (p + 1))) ∨
          PathIn (Vert (lowCap a i p) s) Adj u x
            (k - order (highCap a i p) (s - (p + 1)) + 1)) := by
        rcases hlow with h | ⟨hp0, h⟩ | ⟨hp1, h⟩
        · omega
        · obtain ⟨x, hx, h⟩ := h.exists_walk (B := Bad i p v)
            (fun x y hx hy hbx hby => Bad.unique ((vert_low (by omega)).mp hx).1
              ((vert_low (by omega)).mp hy).1 hs2 hbx hby)
            (t := k - order (highCap a i p) (s - (p + 1))) (by omega) (by omega)
          have hxl : Vert (lowCap a i p) s x := by
            rcases h with h | ⟨-, h⟩ <;> exact h.end_mem
          have h2 := (vert_low (by omega)).mp hxl
          exact ⟨x, by omega, h2.1, hx, h.imp id And.right⟩
        · obtain ⟨y, y', hyy, hy, hy', hay, hay', hyi, hyi'⟩ := two (by omega)
          have : ∃ x, x i = p ∧ Vert a s x ∧ ¬ Bad i p v x ∧ Adj u x := by
            by_cases hb : Bad i p v y
            · exact ⟨y', hyi', hy', fun hb' => hyy (hb.unique hy hy' hs2 hb'), hay'⟩
            · exact ⟨y, hyi, hy, hb, hay⟩
          obtain ⟨x, hxi, hx, hb, hax⟩ := this
          exact ⟨x, hxi, hx, hb, Or.inl (h u x hulow ((vert_low (by omega)).mpr ⟨hx, by omega⟩)
            hax.ne _ (by rw [delta_adj hax]; omega) (by omega))⟩
      obtain ⟨x, hxi, hx, hb, hpath⟩ := this
      obtain ⟨w, hw, hwi, haw, hwv, -⟩ := exists_cross hp hx hxi hb
      have hsl := slack hw (by omega) hwv
      rcases hpath with h | h
      · exact glue (lowmono h) (up hw (by omega) hwv (by omega) le_rfl) haw (by omega)
      · exact glue (lowmono h) (up hw (by omega) hwv
          (t := order (highCap a i p) (s - (p + 1)) - 1) (by omega) (by omega)) haw (by omega)
    · rcases (by omega : delta u v = 1 ∨ 2 ≤ delta u v) with h1 | h2
      · have hauv := adj_of_delta_one hu hv h1
        rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
        · exact glue hself (pathIn_single ⟨hv, hvi⟩) hauv rfl
        by_cases hb : Bad i p v u
        · -- `u` has no other neighbor across the cut: go round a neighbor
          obtain ⟨l, hl, hul, hzero, hvl⟩ := hb.shape hu hs
          obtain ⟨j, hjs, hjl⟩ := exists_mem_ne (by omega) l (s := univ.filter fun l => l ≠ i ∧ 0 < a l)
          obtain ⟨-, hji, haj⟩ := mem_filter.mp hjs
          have huj := hzero j hji hjl
          have hy := vert_mv hu hjl.symm (by omega) (by omega : u j < a j)
          have hyi : mv u l j i = p := by simp [mv, hl.symm, hji.symm, hui]
          have hyl : mv u l j l = s - p - 1 := by simp [mv, hul]
          have hyj : mv u l j j = 1 := by simp [mv, hjl, huj]
          have hya : Adj u (mv u l j) := adj_mv hjl.symm (by omega)
          have hyp : PathIn (fun x => Vert a s x ∧ x i ≤ p) Adj u (mv u l j) (1 + 1) :=
            ((pathIn_single (P := fun x => x = u) rfl).join
              (pathIn_single (P := fun x => x = mv u l j) rfl) hya
              (by rintro x rfl h; exact hya.ne h)).mono
              (by rintro x (rfl | rfl)
                  · exact ⟨hu, by omega⟩
                  · exact ⟨hy, by omega⟩)
          have hyv : mv (mv u l j) j i = v := by
            rw [hvl]
            exact mv_mv hl hjl hji
          rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
          · refine glue hyp (pathIn_single ⟨hv, hvi⟩) ?_ rfl
            have := adj_mv hji (by omega : 0 < mv u l j j)
            rwa [hyv] at this
          · have hw := vert_mv hy hl (by omega) (by omega : mv u l j i < a i)
            have hwv : Adj (mv (mv u l j) l i) v := by
              have := adj_mv_mv hl hji hjl.symm (by omega : 0 < mv u l j l) (by omega)
              rwa [hyv] at this
            have hwi : mv (mv u l j) l i i = p + 1 := by simp [mv, hl.symm, hji.symm, hui]
            exact glue hyp (up hw (by omega) hwv.ne (t := k - 2)
              (by rw [delta_adj hwv]; omega) (by omega)) (adj_mv hl (by omega)) (by omega)
        · obtain ⟨w, hw, hwi, haw, hwv, l, hl, hul, rfl⟩ := exists_cross hp hu hui hb
          obtain ⟨m, hm, hum, rfl⟩ := eq_mv_of_adj hui hvi hauv
          have hww : Adj (mv u l i) (mv u m i) :=
            adj_mv_mv hl hm (by rintro rfl; exact hwv rfl) hul hum
          exact glue hself (up hw (by omega) hwv (t := k - 1) (by rw [delta_adj hww]; omega)
            (by omega)) haw (by omega)
      · obtain ⟨l, hl, hul, hw, hd'⟩ := exists_toward hu hv (by omega : u i < v i)
        have hwi : mv u l i i = p + 1 := by simp [mv, hl.symm, hui]
        have hwv : mv u l i ≠ v := by
          intro h; rw [h, delta_self] at hd'; omega
        exact glue hself (up hw (by omega) hwv (t := k - 1) (by omega) (by omega)) (adj_mv hl hul)
          (by omega)

end BrualdiInterchange.Panconnected
