/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Shorten
import BrualdiLean.Panconnected.Theorem

/-! # Theorem C, and the complete answer to "which path lengths occur?"

With three bins the bounded-composition graph is a convex part of the triangular lattice, so
`all_lengths` applies.  Fewer bins are three bins of which some have capacity zero.  With Theorem B
this gives `pathLengths_interval`: in every bounded-composition graph, for every two placements, every
length between their distance and the length of some path between them occurs.  The printed proof is
`topics/flipgraphs/pancyclicity/panconnected/THREE_BINS.md`. -/

set_option autoImplicit false

namespace BrualdiInterchange.Panconnected

open Finset Lattice

/-! ## Three bins as lattice points -/

/-- The lattice point of a placement in three bins. -/
def pt (x : Fin 3 → ℕ) : Pt := (x 0, x 1)

/-- The placement of a lattice point. -/
def back (s : ℕ) (z : Pt) : Fin 3 → ℕ := ![z.1.toNat, z.2.toNat, ((s : ℤ) - z.1 - z.2).toNat]

/-- The part of the lattice that the capacities cut out. -/
def Box (a : Fin 3 → ℕ) (s : ℕ) (z : Pt) : Prop :=
  (0 ≤ z.1 ∧ z.1 ≤ a 0) ∧ (0 ≤ z.2 ∧ z.2 ≤ a 1) ∧
    0 ≤ (s : ℤ) - z.1 - z.2 ∧ (s : ℤ) - z.1 - z.2 ≤ a 2

theorem box_convex (a : Fin 3 → ℕ) (s : ℕ) : Convex (Box a s) := by
  rintro ⟨x, y⟩ k r h1 h2 q hq
  simp only [Box] at h1
  revert h2
  fin_cases k <;> simp [Box, ray, dx, dy] <;> omega

variable {a : Fin 3 → ℕ} {s : ℕ}

theorem box_pt {x : Fin 3 → ℕ} (h : Vert a s x) : Box a s (pt x) := by
  obtain ⟨h1, h2⟩ := h
  rw [Fin.sum_univ_three] at h2
  have := h1 0; have := h1 1; have := h1 2
  simp only [Box, pt]
  omega

theorem vert_back {z : Pt} (h : Box a s z) : Vert a s (back s z) := by
  obtain ⟨z1, z2⟩ := z
  simp only [Box] at h
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [back] <;> omega
  · rw [Fin.sum_univ_three]; simp [back]; omega

theorem back_pt {x : Fin 3 → ℕ} (h : Vert a s x) : back s (pt x) = x := by
  obtain ⟨-, h2⟩ := h
  rw [Fin.sum_univ_three] at h2
  funext i
  fin_cases i <;> simp [back, pt]
  omega

theorem pt_back {z : Pt} (h : Box a s z) : pt (back s z) = z := by
  obtain ⟨z1, z2⟩ := z
  simp only [Box] at h
  simp only [pt, back, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  omega

theorem step_of_adj {x y : Fin 3 → ℕ} (h : Adj x y) : ∃ k, pt y = step (pt x) k := by
  obtain ⟨i, j, hij, h⟩ := h
  have h0 := Adj.apply h 0
  have h1 := Adj.apply h 1
  revert h0 h1 hij
  fin_cases i <;> fin_cases j <;> simp [pt, step] <;> intro h0 h1
  · exact ⟨2, by simp [dx, dy]; omega⟩
  · exact ⟨3, by simp [dx, dy]; omega⟩
  · exact ⟨5, by simp [dx, dy]; omega⟩
  · exact ⟨4, by simp [dx, dy]; omega⟩
  · exact ⟨0, by simp [dx, dy]; omega⟩
  · exact ⟨1, by simp [dx, dy]; omega⟩

theorem adj_of_step {z w : Pt} (hz : Box a s z) (hw : Box a s w) {k : Fin 6} (h : w = step z k) :
    Adj (back s z) (back s w) := by
  subst h
  obtain ⟨z1, z2⟩ := z
  simp only [Box, step] at hz hw
  have key : ∀ i j : Fin 3, i ≠ j → (∀ t, back s (z1, z2) t + (if t = j then 1 else 0) =
      back s (step (z1, z2) k) t + (if t = i then 1 else 0)) →
      Adj (back s (z1, z2)) (back s (step (z1, z2) k)) := by
    intro i j hij h
    refine ⟨i, j, hij, funext fun t => ?_⟩
    simpa [Pi.single_apply] using h t
  revert hw key
  fin_cases k <;> intro hw key
  · refine key 2 0 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega
  · refine key 2 1 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega
  · refine key 0 1 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega
  · refine key 0 2 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega
  · refine key 1 2 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega
  · refine key 1 0 (by decide) fun t => ?_
    revert hw; fin_cases t <;> simp [back, step, dx, dy] <;> omega

theorem hexDist_pt {x y : Fin 3 → ℕ} (hx : Vert a s x) (hy : Vert a s y) :
    hexDist (pt x) (pt y) = delta x y := by
  have h1 := hx.2
  have h2 := hy.2
  rw [Fin.sum_univ_three] at h1 h2
  simp only [hexDist, pt, delta, Fin.sum_univ_three, abs_eq_max_neg]
  push_cast
  omega

theorem linked_of_pathIn {u v : Fin 3 → ℕ} {n : ℕ} (h : PathIn (Vert a s) Adj u v (n + 1)) :
    Linked (Box a s) (pt u) (pt v) n := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  let p : ℕ → Pt := fun t => pt (l.getD t 0)
  have hp : ∀ t (ht : t ≤ n), p t = pt (l[t]'(by omega)) := fun t ht => by
    simp only [p]; rw [List.getD_eq_getElem _ _ (by omega)]
  have hnext : ∀ t, t < n → ∃ k, p (t + 1) = step (p t) k := by
    intro t ht
    rw [hp _ (by omega), hp _ (by omega)]
    exact step_of_adj (List.isChain_iff_getElem.mp h3 t (by omega))
  choose! e he using hnext
  refine ⟨p, e, ⟨he, fun i hi j hj hij => ?_⟩, ?_, ?_, fun t ht => ?_⟩
  · rw [hp i hi, hp j hj] at hij
    have h7 := congrArg (back s) hij
    rw [back_pt (h6 _ (List.getElem_mem _)), back_pt (h6 _ (List.getElem_mem _))] at h7
    exact (h2.getElem_inj_iff).mp h7
  · rw [hp 0 (by omega)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h4
    rw [Option.some.inj h4]
  · rw [hp n le_rfl]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h5
    rw [← Option.some.inj h5]
    simp [h1]
  · rw [hp t ht]; exact box_pt (h6 _ (List.getElem_mem _))

theorem pathIn_of_linked {u v : Fin 3 → ℕ} (hu : Vert a s u) (hv : Vert a s v) {n : ℕ}
    (h : Linked (Box a s) (pt u) (pt v) n) : PathIn (Vert a s) Adj u v (n + 1) := by
  obtain ⟨p, e, P, h1, h2, h3⟩ := h
  refine ⟨(List.range (n + 1)).map fun t => back s (p t), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_range.map_on fun i hi j hj hij => ?_
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have h4 := congrArg pt hij
    rw [pt_back (h3 i (by omega)), pt_back (h3 j (by omega))] at h4
    exact P.inj i (by omega) j (by omega) h4
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact adj_of_step (h3 i (by omega)) (h3 (i + 1) (by omega)) (P.next i (by omega))
  · rw [List.head?_map, List.head?_range]
    simp [h1, back_pt hu]
  · rw [List.getLast?_map, List.getLast?_range]
    simp [h2, back_pt hv]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact vert_back (h3 t (by have := List.mem_range.mp ht; omega))

/-- **Theorem C** for three bins. -/
theorem three_bins {u v : Fin 3 → ℕ} {n k : ℕ} (h : PathIn (Vert a s) Adj u v (n + 1))
    (h1 : delta u v ≤ k) (h2 : k ≤ n) : PathIn (Vert a s) Adj u v (k + 1) := by
  have hu := h.start_mem
  have hv := h.end_mem
  refine pathIn_of_linked hu hv (all_lengths (box_convex a s) (linked_of_pathIn h) k h2 ?_)
  rw [hexDist_pt hu hv]
  exact_mod_cast h1

/-! ## At most three bins of positive capacity -/

section Restrict

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
theorem adj_restrict {b : κ → ι} (hb : Function.Injective b) {c : ι → ℕ}
    (hc : ∀ i, (¬ ∃ j, b j = i) → c i = 0) {s : ℕ} {x y : ι → ℕ} (hx : Vert c s x)
    (hy : Vert c s y) (h : Adj x y) : Adj (x ∘ b) (y ∘ b) := by
  obtain ⟨i, j, hij, h⟩ := h
  have hi : ∃ m, b m = i := by
    by_contra hcon
    have h1 := Adj.apply h i
    have h2 := hx.1 i
    rw [hc i hcon] at h2
    simp [hij] at h1
    omega
  have hj : ∃ m, b m = j := by
    by_contra hcon
    have h1 := Adj.apply h j
    have h2 := hy.1 j
    rw [hc j hcon] at h2
    simp [hij.symm] at h1
    omega
  obtain ⟨i, rfl⟩ := hi
  obtain ⟨j, rfl⟩ := hj
  refine ⟨i, j, fun h' => hij (by rw [h']), funext fun t => ?_⟩
  have := Adj.apply h (b t)
  simpa [Pi.single_apply, hb.eq_iff] using this

theorem PathIn.restrict {b : κ → ι} (hb : Function.Injective b) {c : ι → ℕ}
    (hc : ∀ i, (¬ ∃ j, b j = i) → c i = 0) {s : ℕ} {u v : ι → ℕ} {k : ℕ}
    (h : PathIn (Vert c s) Adj u v k) : PathIn (Vert (c ∘ b) s) Adj (u ∘ b) (v ∘ b) k :=
  h.map (P' := Vert (c ∘ b) s) (R' := Adj) (fun x => x ∘ b)
    (fun x y hx hy h => by
      have h : x ∘ b = y ∘ b := h
      rw [← ext_comp hb hc hx, ← ext_comp hb hc hy, h])
    (fun x hx => (vert_ext hb).mpr (by rw [ext_comp hb hc hx]; exact hx))
    (fun x y hx hy h => adj_restrict hb hc hx hy h)

theorem delta_restrict {b : κ → ι} (hb : Function.Injective b) {c : ι → ℕ}
    (hc : ∀ i, (¬ ∃ j, b j = i) → c i = 0) {s : ℕ} {x y : ι → ℕ} (hx : Vert c s x) :
    delta (x ∘ b) (y ∘ b) = delta x y := by
  unfold delta
  refine Fintype.sum_of_injective b hb _ _ (fun i hi => ?_) fun j => rfl
  have h1 := hx.1 i
  rw [hc i (by simpa using hi)] at h1
  omega

end Restrict

/-- **Theorem C** for at most three bins of positive capacity, among any number of bins. -/
theorem few_bins {d : ℕ} {a : Fin d → ℕ} {s : ℕ} (h3 : bins a ≤ 3) {u v : Fin d → ℕ} {n k : ℕ}
    (h : PathIn (Vert a s) Adj u v (n + 1)) (h1 : delta u v ≤ k) (h2 : k ≤ n) :
    PathIn (Vert a s) Adj u v (k + 1) := by
  classical
  have hu := h.start_mem
  have hv := h.end_mem
  -- three more bins, of capacity zero
  let c : Fin d ⊕ Fin 3 → ℕ := Sum.elim a 0
  have hl : Function.Injective (Sum.inl : Fin d → Fin d ⊕ Fin 3) := Sum.inl_injective
  have hcl : ∀ i, (¬ ∃ j, (Sum.inl j : Fin d ⊕ Fin 3) = i) → c i = 0 := by
    rintro (i | i) hi
    · exact absurd ⟨i, rfl⟩ hi
    · rfl
  -- three bins that contain all of positive capacity
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Finset (Fin d ⊕ Fin 3),
      (univ.filter fun i => 0 < a i).map ⟨Sum.inl, hl⟩ ⊆ T ∧ T.card = 3 :=
    exists_superset_card_eq (by rw [card_map]; exact h3) (by simp)
  let e : Fin 3 ≃ {i // i ∈ T} := (Finset.equivFinOfCardEq hT2).symm
  let b : Fin 3 → Fin d ⊕ Fin 3 := fun j => (e j).1
  have hb : Function.Injective b := fun x y h => e.injective (Subtype.ext h)
  have hcb : ∀ i, (¬ ∃ j, b j = i) → c i = 0 := by
    intro i hi
    by_contra h0
    refine hi ⟨e.symm ⟨i, hT1 ?_⟩, by simp [b]⟩
    rcases i with i | i
    · exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h0⟩, rfl⟩
    · exact absurd rfl h0
  have hu' : Vert c s (ext Sum.inl u) := (vert_ext hl).mp hu
  have hv' : Vert c s (ext Sum.inl v) := (vert_ext hl).mp hv
  have hul : ext (Sum.inl : Fin d → Fin d ⊕ Fin 3) u ∘ Sum.inl = u := funext fun j => ext_apply hl u j
  have hvl : ext (Sum.inl : Fin d → Fin d ⊕ Fin 3) v ∘ Sum.inl = v := funext fun j => ext_apply hl v j
  have g1 : PathIn (Vert c s) Adj (ext Sum.inl u) (ext Sum.inl v) (n + 1) :=
    PathIn.ext hl hcl hu' hv' (by rw [hul, hvl]; exact h)
  have g2 := three_bins (g1.restrict hb hcb) (k := k) (by
    rw [delta_restrict hb hcb hu', ← delta_restrict hl hcl hu', hul, hvl]; exact h1) h2
  have g3 := (PathIn.ext hb hcb hu' hv' g2).restrict hl hcl
  rwa [hul, hvl] at g3

/-- **Theorems B and C together**, for functions. -/
theorem interval {d : ℕ} {a : Fin d → ℕ} {s : ℕ} {u v : Fin d → ℕ} {n k : ℕ}
    (h : PathIn (Vert a s) Adj u v (n + 1)) (h1 : delta u v ≤ k) (h2 : k ≤ n) :
    PathIn (Vert a s) Adj u v (k + 1) := by
  classical
  rcases Nat.lt_or_ge 3 (bins a) with h4 | h3
  · have hu := h.start_mem
    have hv := h.end_mem
    by_cases huv : u = v
    · -- a path from a placement to itself has no edge
      subst huv
      obtain ⟨l, g1, g2, -, g4, g5, -⟩ := h
      have : n = 0 := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at g4
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at g5
        have := (g2.getElem_inj_iff).mp ((Option.some.inj g4).trans (Option.some.inj g5).symm)
        omega
      rw [show k = 0 by omega]
      exact pathIn_single hu
    · obtain ⟨l, g1, g2, -, -, -, g6⟩ := h
      have hsum := hu.2
      have hord : n + 1 ≤ order a s := by
        rw [← g1, ← List.toFinset_card_of_nodup g2]
        exact card_le_card fun x hx => mem_verts.mpr (g6 x (List.mem_toFinset.mp hx))
      have hle : ∑ i, u i ≤ ∑ i, a i := sum_le_sum fun i _ => hu.1 i
      have hs : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | h0
        · refine absurd (funext fun i => ?_) huv
          have e1 := (sum_eq_zero_iff.mp hu.2) i (mem_univ i)
          have e2 := (sum_eq_zero_iff.mp hv.2) i (mem_univ i)
          rw [e1, e2]
        · exact h0
      have hs' : s < ∑ i, a i := by
        rcases Nat.lt_or_ge s (∑ i, a i) with h0 | h0
        · exact h0
        · refine absurd (funext fun i => ?_) huv
          have e1 := (sum_eq_sum_iff_of_le fun i _ => hu.1 i).mp (by rw [hu.2]; omega) i (mem_univ i)
          have e2 := (sum_eq_sum_iff_of_le fun i _ => hv.1 i).mp (by
            have : ∑ i, v i ≤ ∑ i, a i := sum_le_sum fun i _ => hv.1 i
            rw [hv.2] at this ⊢; omega) i (mem_univ i)
          rw [e1, e2]
      exact pan a s h4 hs hs' u v hu hv huv (k + 1) (by omega) (by omega)
  · exact few_bins h3 h h1 h2

end BrualdiInterchange.Panconnected

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open Panconnected

/-- No path is shorter than the distance. -/
theorem transferDistance_le (layer : BoundedCompositionLayer) {start finish : Vertex} {n : Nat}
    (h : layer.HasPathOfLength start finish n) : transferDistance start finish ≤ n := by
  obtain ⟨l, h1, -, h3, h4, h5, h6⟩ := h
  rw [listConsecutive_iff_isChain_t2] at h6
  have hstart : layer.IsVertex start := h5 _ (List.mem_of_mem_head? h3)
  have hfinish : layer.IsVertex finish := h5 _ (List.mem_of_getLast? h4)
  have h := delta_le_of_chain (v := coords layer finish) (l.map (coords layer))
    (coords layer start) (by
      rw [List.isChain_map]; exact h6.imp fun x y hxy => adj_coords layer hxy)
    (by rw [List.head?_map, h3]; rfl) (by rw [List.getLast?_map, h4]; rfl)
  rw [delta_coords layer hstart hfinish, List.length_map, h1] at h
  omega

/-- **Which path lengths occur between two placements?**  In every bounded-composition graph, with any
number of bins and any capacities: if there is a path of length `n` from `start` to `finish`, there is
one of every length from their distance to `n`.  (Paper-compositions, Section 9.) -/
theorem pathLengths_interval (layer : BoundedCompositionLayer) {start finish : Vertex} {n k : Nat}
    (h : layer.HasPathOfLength start finish n) (h1 : transferDistance start finish ≤ k)
    (h2 : k ≤ n) : layer.HasPathOfLength start finish k := by
  obtain ⟨l, g1, g2, g3, g4, g5, g6⟩ := h
  have hstart : layer.IsVertex start := g5 _ (List.mem_of_mem_head? g3)
  have hfinish : layer.IsVertex finish := g5 _ (List.mem_of_getLast? g4)
  have hu := vert_coords layer hstart
  have hv := vert_coords layer hfinish
  have hP : PathIn (Vert (caps layer) layer.rank) Adj (coords layer start) (coords layer finish)
      (n + 1) := by
    refine PathIn.map (P := layer.IsVertex) (R := layer.Adjacent) (coords layer)
      (fun x y hx hy hxy => ?_) (fun x hx => vert_coords layer hx)
      (fun x y _ _ hxy => adj_coords layer hxy)
      ⟨l, g1, g2, (listConsecutive_iff_isChain_t2 _ _).mp g6, g3, g4, g5⟩
    rw [← ofFn_coords layer hx, ← ofFn_coords layer hy, hxy]
  have hQ := interval hP (k := k) (by rw [delta_coords layer hstart hfinish]; exact h1) h2
  obtain ⟨l, g1, g2, g3, g4, g5, g6⟩ := hQ.map (P' := layer.IsVertex) (R' := layer.Adjacent)
    List.ofFn (fun x y _ _ h => List.ofFn_injective h)
    (fun x hx => (isVertex_ofFn layer x).mpr hx) (fun x y hx hy h => adjacent_ofFn layer hx hy h)
  rw [ofFn_coords layer hstart] at g4
  rw [ofFn_coords layer hfinish] at g5
  exact ⟨l, g1, g2, g4, g5, g6, (listConsecutive_iff_isChain_t2 _ _).mpr g3⟩

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
