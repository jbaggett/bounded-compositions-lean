/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2

/-!
# Cyclic-list and block-chain infrastructure for T2

This module contains the list-level bookkeeping missing after Wave 2.  In
particular, it proves that a selected edge of a Hamilton-cycle word can be
rotated to the front and that every unconsumed edge of either input cycle is
retained by `marked_lozenge_splice`.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem cyclePairsAux_eq_zipWith {V : Type*} (first previous : V) (xs : List V) :
    cyclePairsAux first previous xs =
      List.zipWith (fun x y => (x, y)) (previous :: xs) (xs ++ [first]) := by
  induction xs generalizing previous with
  | nil => simp [cyclePairsAux]
  | cons x xs ih => simp [cyclePairsAux, ih]

theorem cyclePairs_eq_zipWith_rotate {V : Type*} (cyc : List V) :
    cyclePairs cyc =
      List.zipWith (fun x y => (x, y)) cyc (cyc.rotate 1) := by
  cases cyc with
  | nil => simp [cyclePairs]
  | cons x xs =>
      rw [cyclePairs, cyclePairsAux_eq_zipWith]
      simp

@[simp]
theorem length_cyclePairs {V : Type*} (cyc : List V) :
    (cyclePairs cyc).length = cyc.length := by
  rw [cyclePairs_eq_zipWith_rotate]
  rw [List.length_zipWith, List.length_rotate, min_self]

theorem cyclePairs_rotate {V : Type*} (cyc : List V) (n : ℕ) :
    cyclePairs (cyc.rotate n) = (cyclePairs cyc).rotate n := by
  rw [cyclePairs_eq_zipWith_rotate, cyclePairs_eq_zipWith_rotate]
  rw [List.zipWith_rotate_distrib _ cyc (cyc.rotate 1) n (by
    rw [List.length_rotate])]
  simp only [List.rotate_rotate]
  rw [Nat.add_comm n 1]

theorem isHamiltonCycle_rotate {V : Type*} [DecidableEq V]
    {G : ListedGraph V} {cyc : List V} (hcyc : IsHamiltonCycle G cyc)
    (n : ℕ) : IsHamiltonCycle G (cyc.rotate n) := by
  refine ⟨List.nodup_rotate.mpr hcyc.1, ?_, ?_, ?_⟩
  · simpa using hcyc.2.1
  · intro x
    rw [List.mem_rotate]
    exact hcyc.2.2.1 x
  · intro p hp
    rw [cyclePairs_rotate] at hp
    exact hcyc.2.2.2 p (List.mem_rotate.mp hp)

theorem edgeOnCycle_rotate_iff {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (cyc : List (Fin d → ℕ)) (n : ℕ) :
    EdgeOnCycle e (cyc.rotate n) ↔ EdgeOnCycle e cyc := by
  unfold EdgeOnCycle
  rw [cyclePairs_rotate]
  simp only [List.mem_rotate]

theorem mem_cyclePairs_isRotated_iff {V : Type*} {p : V × V}
    {cyc cyc' : List V} (hrot : cyc ~r cyc') :
    p ∈ cyclePairs cyc ↔ p ∈ cyclePairs cyc' := by
  rcases hrot with ⟨n, rfl⟩
  rw [cyclePairs_rotate, List.mem_rotate]

theorem edgeOnCycle_isRotated_iff {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) {cyc cyc' : List (Fin d → ℕ)}
    (hrot : cyc ~r cyc') : EdgeOnCycle e cyc ↔ EdgeOnCycle e cyc' := by
  unfold EdgeOnCycle
  rw [mem_cyclePairs_isRotated_iff hrot,
    mem_cyclePairs_isRotated_iff hrot]

theorem expose_pair_of_mem_cyclePairs {V : Type*} [DecidableEq V]
    {G : ListedGraph V} {cyc : List V} {u v : V}
    (hcyc : IsHamiltonCycle G cyc) (hp : (u, v) ∈ cyclePairs cyc) :
    ∃ rest, IsHamiltonCycle G (u :: v :: rest) ∧
      u :: v :: rest ~r cyc := by
  obtain ⟨n, hn, hget⟩ := List.getElem_of_mem hp
  have hhead : (cyclePairs (cyc.rotate n)).head? = some (u, v) := by
    rw [cyclePairs_rotate, List.head?_rotate hn]
    rw [List.getElem?_eq_getElem hn, hget]
  have hlen : 3 ≤ (cyc.rotate n).length := by
    simpa using hcyc.2.1
  cases hrot : cyc.rotate n with
  | nil => simp [hrot] at hlen
  | cons x xs =>
      cases xs with
      | nil => simp [hrot] at hlen
      | cons y ys =>
          have hxy : (x, y) = (u, v) := by
            simpa [hrot, cyclePairs, cyclePairsAux] using hhead
          have hx : x = u := congrArg Prod.fst hxy
          have hy : y = v := congrArg Prod.snd hxy
          subst x
          subst y
          refine ⟨ys, ?_, ?_⟩
          · simpa [hrot] using isHamiltonCycle_rotate hcyc n
          · exact (show cyc ~r u :: v :: ys from ⟨n, hrot⟩).symm

/-- Rotate a Hamilton-cycle word so that either orientation of a selected
undirected edge is its displayed first edge. -/
theorem expose_edge_on_hamilton_cycle {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {cyc : List (Fin d → ℕ)} (e : LayerEdge c r)
    (hcyc : IsHamiltonCycle (Gamma c r) cyc) (he : EdgeOnCycle e cyc) :
    (∃ rest, IsHamiltonCycle (Gamma c r) (e.left :: e.right :: rest) ∧
        e.left :: e.right :: rest ~r cyc) ∨
      (∃ rest, IsHamiltonCycle (Gamma c r) (e.right :: e.left :: rest) ∧
        e.right :: e.left :: rest ~r cyc) := by
  rcases he with he | he
  · exact Or.inl (expose_pair_of_mem_cyclePairs hcyc he)
  · exact Or.inr (expose_pair_of_mem_cyclePairs hcyc he)

def sameUndirectedPair {V : Type*} (x y u v : V) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem sameUndirectedPair_symm {V : Type*} {x y u v : V}
    (h : sameUndirectedPair x y u v) : sameUndirectedPair u v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem sameEdge_iff_sameUndirectedPair {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e f : LayerEdge c r) :
    sameEdge e f ↔
      sameUndirectedPair e.left e.right f.left f.right := by
  rfl

theorem cyclePairsAux_suffix {V : Type*} {first initial previous : V}
    {pre suffix : List V} {p : V × V}
    (hp : p ∈ cyclePairsAux first previous suffix) :
    p ∈ cyclePairsAux first initial (pre ++ previous :: suffix) := by
  induction pre generalizing initial with
  | nil =>
      simp only [List.nil_append, cyclePairsAux, List.mem_cons]
      exact Or.inr hp
  | cons x pre ih =>
      simp only [List.cons_append, cyclePairsAux, List.mem_cons]
      exact Or.inr (ih (initial := x))

theorem pair_mem_cyclePairs_of_append {V : Type*}
    (pre suffix : List V) (u v : V) :
    (u, v) ∈ cyclePairs (pre ++ u :: v :: suffix) := by
  cases pre with
  | nil => simp [cyclePairs, cyclePairsAux]
  | cons first pre =>
      simp only [List.cons_append, cyclePairs]
      exact pair_mem_cyclePairsAux_append first first u v pre suffix

private theorem closing_pair_mem_cyclePairsAux {V : Type*}
    (first previous : V) (xs : List V) :
    (xs.getLast?.getD previous, first) ∈
      cyclePairsAux first previous xs := by
  induction xs generalizing first previous with
  | nil => simp [cyclePairsAux]
  | cons x xs ih =>
      rw [List.getLast?_cons]
      simp only [Option.getD_some, cyclePairsAux, List.mem_cons]
      exact Or.inr (ih first x)

theorem closing_pair_mem_cyclePairs {V : Type*} (first : V) (xs : List V) :
    (xs.getLast?.getD first, first) ∈ cyclePairs (first :: xs) := by
  exact closing_pair_mem_cyclePairsAux first first xs

theorem edgeOnCycle_congr {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {e f : LayerEdge c r} (hef : sameEdge e f) (cyc : List (Fin d → ℕ)) :
    EdgeOnCycle e cyc ↔ EdgeOnCycle f cyc := by
  rcases hef with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    simp only [EdgeOnCycle] <;> simp [hl, hr, or_comm]

/-- Every edge of the left input cycle other than its displayed first edge
survives the lozenge splice. -/
theorem edgeOnCycle_lozengeSplice_left {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (a₀ a₁ : Fin d → ℕ) (as : List (Fin d → ℕ))
    (b₀ b₁ : Fin d → ℕ) (bs : List (Fin d → ℕ))
    (he : EdgeOnCycle e (a₀ :: a₁ :: as))
    (hne : ¬ sameUndirectedPair e.left e.right a₀ a₁) :
    EdgeOnCycle e (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) := by
  have lift (p : (Fin d → ℕ) × (Fin d → ℕ))
      (hp : p ∈ cyclePairsAux a₀ a₁ as) :
      p ∈ cyclePairs (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) := by
    simp only [lozengeSpliceWord, cyclePairs]
    simpa only [List.singleton_append, List.cons_append, List.append_assoc,
      List.nil_append]
      using (cyclePairsAux_suffix
        (initial := a₀) (pre := b₀ :: bs.reverse ++ [b₁]) hp)
  rcases he with he | he
  · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at he
    rcases he with he | he
    · exact (hne (Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)).elim
    · exact Or.inl (lift _ he)
  · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at he
    rcases he with he | he
    · exact (hne (Or.inr ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩)).elim
    · exact Or.inr (lift _ he)

/-- The non-closed consecutive pairs of a list. -/
def pathPairs {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: xs => (x, y) :: pathPairs (y :: xs)

theorem pair_mem_pathPairs_of_append {V : Type*}
    (pre suffix : List V) (u v : V) :
    (u, v) ∈ pathPairs (pre ++ u :: v :: suffix) := by
  induction pre with
  | nil => simp [pathPairs]
  | cons x pre ih =>
      cases pre with
      | nil => simp [pathPairs]
      | cons y pre =>
          simp only [List.cons_append, pathPairs, List.mem_cons]
          exact Or.inr ih

theorem mem_pathPairs_iff_append {V : Type*} {p : V × V} {word : List V} :
    p ∈ pathPairs word ↔
      ∃ pre suffix, word = pre ++ p.1 :: p.2 :: suffix := by
  constructor
  · intro hp
    induction word with
    | nil => simp [pathPairs] at hp
    | cons x xs ih =>
        cases xs with
        | nil => simp [pathPairs] at hp
        | cons y ys =>
            simp only [pathPairs, List.mem_cons] at hp
            rcases hp with hp | hp
            · subst p
              exact ⟨[], ys, by simp⟩
            · obtain ⟨pre, suffix, hword⟩ := ih hp
              exact ⟨x :: pre, suffix, by simp [hword]⟩
  · rintro ⟨pre, suffix, rfl⟩
    exact pair_mem_pathPairs_of_append pre suffix p.1 p.2

theorem pathPairs_mem_of_append_right {V : Type*} {p : V × V}
    {word : List V} (suffix : List V) (hp : p ∈ pathPairs word) :
    p ∈ pathPairs (word ++ suffix) := by
  obtain ⟨pre, post, rfl⟩ := mem_pathPairs_iff_append.mp hp
  rw [List.append_assoc]
  exact pair_mem_pathPairs_of_append pre (post ++ suffix) p.1 p.2

theorem pathPairs_mem_of_cons {V : Type*} {p : V × V}
    (x : V) {word : List V} (hp : p ∈ pathPairs word) :
    p ∈ pathPairs (x :: word) := by
  obtain ⟨pre, post, rfl⟩ := mem_pathPairs_iff_append.mp hp
  exact pair_mem_pathPairs_of_append (x :: pre) post p.1 p.2

theorem pathPairs_subset_cyclePairs {V : Type*} {p : V × V}
    {word : List V} (hp : p ∈ pathPairs word) : p ∈ cyclePairs word := by
  obtain ⟨pre, suffix, rfl⟩ := mem_pathPairs_iff_append.mp hp
  exact pair_mem_cyclePairs_of_append pre suffix p.1 p.2

theorem reverse_cyclePairsAux_mem_pathPairs {V : Type*}
    (first previous : V) (xs : List V) {u v : V}
    (hp : (u, v) ∈ cyclePairsAux first previous xs) :
    (v, u) ∈ pathPairs (first :: xs.reverse ++ [previous]) := by
  induction xs generalizing previous with
  | nil =>
      simp only [cyclePairsAux, List.mem_singleton] at hp
      have huv : u = previous ∧ v = first :=
        ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      rcases huv with ⟨rfl, rfl⟩
      simp [pathPairs]
  | cons x xs ih =>
      simp only [cyclePairsAux, List.mem_cons] at hp
      rcases hp with hp | hp
      · have huv : u = previous ∧ v = x :=
          ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        rw [huv.1, huv.2]
        rw [List.reverse_cons]
        simpa only [List.cons_append, List.nil_append, List.append_assoc]
          using (pair_mem_pathPairs_of_append
            (first :: xs.reverse) [] x previous)
      · have hi := ih x hp
        rw [List.reverse_cons]
        simpa only [List.cons_append, List.nil_append, List.append_assoc]
          using (pathPairs_mem_of_append_right [previous] hi)

private theorem reverse_mem_cyclePairs {V : Type*} {cyc : List V} {u v : V}
    (hp : (u, v) ∈ cyclePairs cyc) :
    (v, u) ∈ cyclePairs cyc.reverse := by
  cases cyc with
  | nil => simp [cyclePairs] at hp
  | cons first xs =>
      cases xs with
      | nil =>
          simp [cyclePairs, cyclePairsAux] at hp ⊢
          exact ⟨hp.2, hp.1⟩
      | cons previous xs =>
          simp only [cyclePairs, cyclePairsAux, List.mem_cons] at hp
          rcases hp with hp | hp
          · have huv : u = first ∧ v = previous :=
              ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
            rw [huv.1, huv.2, List.reverse_cons]
            simpa only [List.reverse_cons, List.cons_append, List.nil_append,
              List.append_assoc]
              using (pair_mem_cyclePairs_of_append
                xs.reverse [] previous first)
          · have hpPath :=
              reverse_cyclePairsAux_mem_pathPairs first previous xs hp
            have hpCycle := pathPairs_subset_cyclePairs hpPath
            have hrot : (first :: xs.reverse ++ [previous]) ~r
                (first :: previous :: xs).reverse := by
              rw [List.reverse_cons, List.reverse_cons]
              simpa only [List.cons_append, List.nil_append, List.append_assoc]
                using (List.IsRotated.cons_append_singleton
                  (a := first) (l := xs.reverse ++ [previous]))
            exact (mem_cyclePairs_isRotated_iff hrot).mp hpCycle

theorem mem_cyclePairs_reverse_iff {V : Type*} {cyc : List V} {u v : V} :
    (u, v) ∈ cyclePairs cyc.reverse ↔
      (v, u) ∈ cyclePairs cyc := by
  constructor
  · intro hp
    have := reverse_mem_cyclePairs hp
    simpa using this
  · exact reverse_mem_cyclePairs

theorem edgeOnCycle_reverse_iff {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (cyc : List (Fin d → ℕ)) :
    EdgeOnCycle e cyc.reverse ↔ EdgeOnCycle e cyc := by
  unfold EdgeOnCycle
  rw [mem_cyclePairs_reverse_iff, mem_cyclePairs_reverse_iff]
  tauto

theorem isHamiltonCycle_reverse {V : Type*} [DecidableEq V]
    {G : ListedGraph V} {cyc : List V} (hcyc : IsHamiltonCycle G cyc) :
    IsHamiltonCycle G cyc.reverse := by
  refine ⟨List.nodup_reverse.mpr hcyc.1, ?_, ?_, ?_⟩
  · simpa using hcyc.2.1
  · intro x
    rw [List.mem_reverse]
    exact hcyc.2.2.1 x
  · intro p hp
    have hp' : (p.2, p.1) ∈ cyclePairs cyc := by
      exact mem_cyclePairs_reverse_iff.mp hp
    exact G.adj_symm (hcyc.2.2.2 (p.2, p.1) hp')

/-- Expose a selected undirected edge in one prescribed orientation. -/
theorem expose_edge_oriented {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {G : ListedGraph (Fin d → ℕ)} {cyc : List (Fin d → ℕ)}
    (e : LayerEdge c r) (hcyc : IsHamiltonCycle G cyc)
    (he : EdgeOnCycle e cyc) :
    ∃ rest, IsHamiltonCycle G (e.left :: e.right :: rest) ∧
      ∀ f : LayerEdge c r,
        EdgeOnCycle f (e.left :: e.right :: rest) ↔ EdgeOnCycle f cyc := by
  rcases he with he | he
  · obtain ⟨rest, hrest, hrot⟩ := expose_pair_of_mem_cyclePairs hcyc he
    exact ⟨rest, hrest, fun f => edgeOnCycle_isRotated_iff f hrot⟩
  · have heRev : (e.left, e.right) ∈ cyclePairs cyc.reverse :=
      mem_cyclePairs_reverse_iff.mpr he
    obtain ⟨rest, hrest, hrot⟩ :=
      expose_pair_of_mem_cyclePairs (isHamiltonCycle_reverse hcyc) heRev
    refine ⟨rest, hrest, fun f => ?_⟩
    exact (edgeOnCycle_isRotated_iff f hrot).trans
      (edgeOnCycle_reverse_iff f cyc)

/-- Every edge of the right input cycle other than its displayed first edge
survives the lozenge splice (with its orientation reversed inside the merged
word). -/
theorem edgeOnCycle_lozengeSplice_right {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) (a₀ a₁ : Fin d → ℕ) (as : List (Fin d → ℕ))
    (b₀ b₁ : Fin d → ℕ) (bs : List (Fin d → ℕ))
    (he : EdgeOnCycle e (b₀ :: b₁ :: bs))
    (hne : ¬ sameUndirectedPair e.left e.right b₀ b₁) :
    EdgeOnCycle e (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) := by
  have lift {u v : Fin d → ℕ}
      (hp : (u, v) ∈ cyclePairsAux b₀ b₁ bs) :
      (v, u) ∈ cyclePairs
        (lozengeSpliceWord a₀ a₁ as b₀ b₁ bs) := by
    have hpPath := reverse_cyclePairsAux_mem_pathPairs b₀ b₁ bs hp
    have hpCons := pathPairs_mem_of_cons a₀ hpPath
    have hpAppend := pathPairs_mem_of_append_right (a₁ :: as) hpCons
    simpa only [lozengeSpliceWord, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append] using
        pathPairs_subset_cyclePairs hpAppend
  rcases he with he | he
  · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at he
    rcases he with he | he
    · exact (hne (Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)).elim
    · exact Or.inr (lift he)
  · simp only [cyclePairs, cyclePairsAux, List.mem_cons] at he
    rcases he with he | he
    · exact (hne (Or.inr ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩)).elim
    · exact Or.inl (lift he)

#print axioms cyclePairsAux_eq_zipWith
#print axioms cyclePairs_eq_zipWith_rotate
#print axioms length_cyclePairs
#print axioms cyclePairs_rotate
#print axioms isHamiltonCycle_rotate
#print axioms edgeOnCycle_rotate_iff
#print axioms expose_pair_of_mem_cyclePairs
#print axioms expose_edge_on_hamilton_cycle
#print axioms edgeOnCycle_congr
#print axioms edgeOnCycle_lozengeSplice_left
#print axioms edgeOnCycle_lozengeSplice_right
#print axioms mem_cyclePairs_reverse_iff
#print axioms isHamiltonCycle_reverse
#print axioms expose_edge_oriented

end Brualdi.RealizationGraph.CycleTheorem
