/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BufferLift

/-!
# Selecting unused edges of a Hamilton cycle

The stable lifts first mark two distinct ports and then need either one or
two further cycle edges.  These lemmas make the elementary finite-cycle
selection explicit, using the first three or four directed edges after
opening the cycle word.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace Brualdi.RealizationGraph.CycleTheorem

theorem hamilton_length_eq_card {V : Type*} [DecidableEq V]
    {G : ListedGraph V} {cyc : List V} (hcyc : IsHamiltonCycle G cyc) :
    cyc.length = G.vertices.card := by
  rw [← List.toFinset_card_of_nodup hcyc.1]
  congr 1
  ext x
  simp only [List.mem_toFinset]
  exact hcyc.2.2.1 x

theorem sameEdge_trans_generic {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {e f g : LayerEdge c r} (hef : sameEdge e f) (hfg : sameEdge f g) :
    sameEdge e g := by
  rcases hef with hef | hef <;> rcases hfg with hfg | hfg
  · exact Or.inl ⟨hef.1.trans hfg.1, hef.2.trans hfg.2⟩
  · exact Or.inr ⟨hef.1.trans hfg.1, hef.2.trans hfg.2⟩
  · exact Or.inr ⟨hef.1.trans hfg.2, hef.2.trans hfg.1⟩
  · exact Or.inl ⟨hef.1.trans hfg.2, hef.2.trans hfg.1⟩

theorem sameEdge_refl_generic {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : LayerEdge c r) : sameEdge e e :=
  Or.inl ⟨rfl, rfl⟩

theorem sameEdge_ne_symm_generic {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {e f : LayerEdge c r} (h : ¬ sameEdge e f) : ¬ sameEdge f e :=
  fun h' => h (sameEdge_symm_generic h')

private theorem four_edges_avoid_three {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    (e : Fin 4 → LayerEdge c r)
    (hpair : ∀ {i j}, i ≠ j → ¬ sameEdge (e i) (e j))
    (p q u : LayerEdge c r) :
    ∃ i, ¬ sameEdge (e i) p ∧ ¬ sameEdge (e i) q ∧
      ¬ sameEdge (e i) u := by
  classical
  by_contra h
  let marks : Fin 3 → LayerEdge c r := ![p, q, u]
  have hcovered : ∀ i, ∃ j, sameEdge (e i) (marks j) := by
    intro i
    by_cases hp : sameEdge (e i) p
    · exact ⟨0, by simpa [marks] using hp⟩
    · by_cases hq : sameEdge (e i) q
      · exact ⟨1, by simpa [marks] using hq⟩
      · have hu : sameEdge (e i) u := by
          by_contra hnu
          exact h ⟨i, hp, hq, hnu⟩
        exact ⟨2, by simpa [marks] using hu⟩
  let pick : Fin 4 → Fin 3 := fun i => Classical.choose (hcovered i)
  have hpick : ∀ i, sameEdge (e i) (marks (pick i)) := fun i =>
    Classical.choose_spec (hcovered i)
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    apply hpair hne
    exact sameEdge_trans_generic (hpick i)
      (sameEdge_symm_generic (hij ▸ hpick j))
  have hcard := Fintype.card_le_of_injective pick hinj
  norm_num at hcard

/-- A Hamilton cycle has an edge different from two distinct marked edges. -/
theorem exists_cycle_edge_avoiding_two {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {cyc : List (Fin d → ℕ)} (hcyc : IsHamiltonCycle (Gamma c r) cyc)
    (p q : LayerEdge c r) (hpq : ¬ sameEdge p q) :
    ∃ e : LayerEdge c r, EdgeOnCycle e cyc ∧
      ¬ sameEdge e p ∧ ¬ sameEdge e q := by
  cases cyc with
  | nil => simp [IsHamiltonCycle] at hcyc
  | cons a tail =>
    cases tail with
    | nil => simp [IsHamiltonCycle] at hcyc
    | cons b tail =>
      cases tail with
      | nil => simp [IsHamiltonCycle] at hcyc
      | cons z rest =>
  have hnd : (a :: b :: z :: rest).Nodup := hcyc.1
  have hab : (Gamma c r).Adj a b := hcyc.2.2.2 (a, b) (by
    simp [cyclePairs, cyclePairsAux])
  have hbz : (Gamma c r).Adj b z := hcyc.2.2.2 (b, z) (by
    simp [cyclePairs, cyclePairsAux])
  let e0 : LayerEdge c r :=
    { left := a
      right := b
      left_mem := (hcyc.2.2.1 a).mp (by simp)
      right_mem := (hcyc.2.2.1 b).mp (by simp)
      adjacent := hab }
  let e1 : LayerEdge c r :=
    { left := b
      right := z
      left_mem := (hcyc.2.2.1 b).mp (by simp)
      right_mem := (hcyc.2.2.1 z).mp (by simp)
      adjacent := hbz }
  have he0 : EdgeOnCycle e0 (a :: b :: z :: rest) := by
    exact Or.inl (by simp [e0, cyclePairs, cyclePairsAux])
  have he1 : EdgeOnCycle e1 (a :: b :: z :: rest) := by
    exact Or.inl (by simp [e1, cyclePairs, cyclePairsAux])
  have h01 : ¬ sameEdge e0 e1 := by
    simp at hnd
    simp_all [e0, e1, sameEdge]
  have finish (e2 : LayerEdge c r)
      (he2 : EdgeOnCycle e2 (a :: b :: z :: rest))
      (h02 : ¬ sameEdge e0 e2) (h12 : ¬ sameEdge e1 e2) :
      ∃ e : LayerEdge c r, EdgeOnCycle e (a :: b :: z :: rest) ∧
        ¬ sameEdge e p ∧ ¬ sameEdge e q := by
    by_cases h0p : sameEdge e0 p
    · have h0q : ¬ sameEdge e0 q := by
        intro h
        exact hpq (sameEdge_trans_generic (sameEdge_symm_generic h0p) h)
      have h1p : ¬ sameEdge e1 p := by
        intro h
        exact h01 (sameEdge_trans_generic h0p (sameEdge_symm_generic h))
      have h2p : ¬ sameEdge e2 p := by
        intro h
        exact h02 (sameEdge_trans_generic h0p (sameEdge_symm_generic h))
      by_cases h1q : sameEdge e1 q
      · have h2q : ¬ sameEdge e2 q := by
          intro h
          exact h12 (sameEdge_trans_generic h1q (sameEdge_symm_generic h))
        exact ⟨e2, he2, h2p, h2q⟩
      · exact ⟨e1, he1, h1p, h1q⟩
    · by_cases h0q : sameEdge e0 q
      · have h1q : ¬ sameEdge e1 q := by
          intro h
          exact h01 (sameEdge_trans_generic h0q (sameEdge_symm_generic h))
        have h2q : ¬ sameEdge e2 q := by
          intro h
          exact h02 (sameEdge_trans_generic h0q (sameEdge_symm_generic h))
        by_cases h1p : sameEdge e1 p
        · have h2p : ¬ sameEdge e2 p := by
            intro h
            exact h12 (sameEdge_trans_generic h1p (sameEdge_symm_generic h))
          exact ⟨e2, he2, h2p, h2q⟩
        · exact ⟨e1, he1, h1p, h1q⟩
      · exact ⟨e0, he0, h0p, h0q⟩
  cases rest with
  | nil =>
      have hza : (Gamma c r).Adj z a := hcyc.2.2.2 (z, a) (by
        simp [cyclePairs, cyclePairsAux])
      let e2 : LayerEdge c r :=
        { left := z
          right := a
          left_mem := (hcyc.2.2.1 z).mp (by simp)
          right_mem := (hcyc.2.2.1 a).mp (by simp)
          adjacent := hza }
      have he2 : EdgeOnCycle e2 [a, b, z] := by
        exact Or.inl (by simp [e2, cyclePairs, cyclePairsAux])
      have h02 : ¬ sameEdge e0 e2 := by
        simp at hnd
        simp_all [e0, e2, sameEdge]
      have h12 : ¬ sameEdge e1 e2 := by
        simp at hnd
        simp [e1, e2, sameEdge]
        exact ⟨fun h => (hnd.2 h).elim,
          fun h => hnd.1.1 h.symm⟩
      exact finish e2 he2 h02 h12
  | cons w rest =>
      have hzw : (Gamma c r).Adj z w := hcyc.2.2.2 (z, w) (by
        simp [cyclePairs, cyclePairsAux])
      let e2 : LayerEdge c r :=
        { left := z
          right := w
          left_mem := (hcyc.2.2.1 z).mp (by simp)
          right_mem := (hcyc.2.2.1 w).mp (by simp)
          adjacent := hzw }
      have he2 : EdgeOnCycle e2 (a :: b :: z :: w :: rest) := by
        exact Or.inl (by simp [e2, cyclePairs, cyclePairsAux])
      have h02 : ¬ sameEdge e0 e2 := by
        simp at hnd
        simp_all [e0, e2, sameEdge]
      have h12 : ¬ sameEdge e1 e2 := by
        simp at hnd
        simp_all [e1, e2, sameEdge]
      exact finish e2 he2 h02 h12

/-- Four cycle vertices provide two cycle edges avoiding two distinct marks. -/
theorem exists_two_cycle_edges_avoiding_two {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {cyc : List (Fin d → ℕ)} (hcyc : IsHamiltonCycle (Gamma c r) cyc)
    (hlen : 4 ≤ cyc.length) (p q : LayerEdge c r) (hpq : ¬ sameEdge p q) :
    ∃ e f : LayerEdge c r, EdgeOnCycle e cyc ∧ EdgeOnCycle f cyc ∧
      ¬ sameEdge e f ∧ ¬ sameEdge e p ∧ ¬ sameEdge e q ∧
      ¬ sameEdge f p ∧ ¬ sameEdge f q := by
  cases cyc with
  | nil => simp at hlen
  | cons a tail =>
    cases tail with
    | nil => simp at hlen
    | cons b tail =>
      cases tail with
      | nil => simp at hlen
      | cons z tail =>
        cases tail with
        | nil => simp at hlen
        | cons w rest =>
  have hnd : (a :: b :: z :: w :: rest).Nodup := hcyc.1
  have hab : (Gamma c r).Adj a b := hcyc.2.2.2 (a, b) (by
    simp [cyclePairs, cyclePairsAux])
  have hbz : (Gamma c r).Adj b z := hcyc.2.2.2 (b, z) (by
    simp [cyclePairs, cyclePairsAux])
  have hzw : (Gamma c r).Adj z w := hcyc.2.2.2 (z, w) (by
    simp [cyclePairs, cyclePairsAux])
  let e0 : LayerEdge c r :=
    { left := a
      right := b
      left_mem := (hcyc.2.2.1 a).mp (by simp)
      right_mem := (hcyc.2.2.1 b).mp (by simp)
      adjacent := hab }
  let e1 : LayerEdge c r :=
    { left := b
      right := z
      left_mem := (hcyc.2.2.1 b).mp (by simp)
      right_mem := (hcyc.2.2.1 z).mp (by simp)
      adjacent := hbz }
  let e2 : LayerEdge c r :=
    { left := z
      right := w
      left_mem := (hcyc.2.2.1 z).mp (by simp)
      right_mem := (hcyc.2.2.1 w).mp (by simp)
      adjacent := hzw }
  have he0 : EdgeOnCycle e0 (a :: b :: z :: w :: rest) :=
    Or.inl (by simp [e0, cyclePairs, cyclePairsAux])
  have he1 : EdgeOnCycle e1 (a :: b :: z :: w :: rest) :=
    Or.inl (by simp [e1, cyclePairs, cyclePairsAux])
  have he2 : EdgeOnCycle e2 (a :: b :: z :: w :: rest) :=
    Or.inl (by simp [e2, cyclePairs, cyclePairsAux])
  have finish (e3 : LayerEdge c r)
      (he3 : EdgeOnCycle e3 (a :: b :: z :: w :: rest))
      (h03 : ¬ sameEdge e0 e3) (h13 : ¬ sameEdge e1 e3)
      (h23 : ¬ sameEdge e2 e3)
      (h01 : ¬ sameEdge e0 e1) (h02 : ¬ sameEdge e0 e2)
      (h12 : ¬ sameEdge e1 e2) :
      ∃ e f : LayerEdge c r,
        EdgeOnCycle e (a :: b :: z :: w :: rest) ∧
        EdgeOnCycle f (a :: b :: z :: w :: rest) ∧
        ¬ sameEdge e f ∧ ¬ sameEdge e p ∧ ¬ sameEdge e q ∧
        ¬ sameEdge f p ∧ ¬ sameEdge f q := by
    let es : Fin 4 → LayerEdge c r := ![e0, e1, e2, e3]
    have hes : ∀ i, EdgeOnCycle (es i) (a :: b :: z :: w :: rest) := by
      intro i
      fin_cases i <;> simp [es, he0, he1, he2, he3]
    have hespair : ∀ {i j}, i ≠ j → ¬ sameEdge (es i) (es j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [es] at hij ⊢ <;>
        first | exact h01 | exact h02 | exact h03 |
          exact h12 | exact h13 | exact h23 |
          exact sameEdge_ne_symm_generic h01 |
          exact sameEdge_ne_symm_generic h02 |
          exact sameEdge_ne_symm_generic h03 |
          exact sameEdge_ne_symm_generic h12 |
          exact sameEdge_ne_symm_generic h13 |
          exact sameEdge_ne_symm_generic h23
    obtain ⟨i, hip, hiq, _⟩ := four_edges_avoid_three es hespair p q p
    obtain ⟨j, hjp, hjq, hji⟩ := four_edges_avoid_three es hespair p q (es i)
    exact ⟨es i, es j, hes i, hes j, sameEdge_ne_symm_generic hji,
      hip, hiq, hjp, hjq⟩
  cases rest with
  | nil =>
      have hwa : (Gamma c r).Adj w a := hcyc.2.2.2 (w, a) (by
        simp [cyclePairs, cyclePairsAux])
      let e3 : LayerEdge c r :=
        { left := w
          right := a
          left_mem := (hcyc.2.2.1 w).mp (by simp)
          right_mem := (hcyc.2.2.1 a).mp (by simp)
          adjacent := hwa }
      have he3 : EdgeOnCycle e3 [a, b, z, w] :=
        Or.inl (by simp [e3, cyclePairs, cyclePairsAux])
      have habne : a ≠ b := by intro h; subst b; simp at hnd
      have hazne : a ≠ z := by intro h; subst z; simp at hnd
      have hawne : a ≠ w := by intro h; subst w; simp at hnd
      have hbzne : b ≠ z := by intro h; subst z; simp at hnd
      have hbwne : b ≠ w := by intro h; subst w; simp at hnd
      have hzwne : z ≠ w := by intro h; subst w; simp at hnd
      have h01 : ¬sameEdge e0 e1 := by
        simp [e0, e1, sameEdge, habne, hazne, hbzne]
      have h02 : ¬sameEdge e0 e2 := by
        simp [e0, e2, sameEdge, hazne, hawne, hbzne, hbwne]
      have h03 : ¬sameEdge e0 e3 := by
        simp [e0, e3, sameEdge, hawne, hbwne]
      have h12 : ¬sameEdge e1 e2 := by
        simp [e1, e2, sameEdge, hbzne, hbwne, hzwne]
      have h13 : ¬sameEdge e1 e3 := by
        simp [e1, e3, sameEdge, hbwne]
        exact fun h _ => habne h.symm
      have h23 : ¬sameEdge e2 e3 := by
        simp [e2, e3, sameEdge, hzwne]
        exact Ne.symm hazne
      exact finish e3 he3 h03 h13 h23 h01 h02 h12
  | cons v rest =>
      have hwv : (Gamma c r).Adj w v := hcyc.2.2.2 (w, v) (by
        simp [cyclePairs, cyclePairsAux])
      let e3 : LayerEdge c r :=
        { left := w
          right := v
          left_mem := (hcyc.2.2.1 w).mp (by simp)
          right_mem := (hcyc.2.2.1 v).mp (by simp)
          adjacent := hwv }
      have he3 : EdgeOnCycle e3 (a :: b :: z :: w :: v :: rest) :=
        Or.inl (by simp [e3, cyclePairs, cyclePairsAux])
      have habne : a ≠ b := by intro h; subst b; simp at hnd
      have hazne : a ≠ z := by intro h; subst z; simp at hnd
      have hawne : a ≠ w := by intro h; subst w; simp at hnd
      have havne : a ≠ v := by intro h; subst v; simp at hnd
      have hbzne : b ≠ z := by intro h; subst z; simp at hnd
      have hbwne : b ≠ w := by intro h; subst w; simp at hnd
      have hbvne : b ≠ v := by intro h; subst v; simp at hnd
      have hzwne : z ≠ w := by intro h; subst w; simp at hnd
      have hzvne : z ≠ v := by intro h; subst v; simp at hnd
      have h01 : ¬sameEdge e0 e1 := by
        simp [e0, e1, sameEdge, habne, hazne, hbzne]
      have h02 : ¬sameEdge e0 e2 := by
        simp [e0, e2, sameEdge, hazne, hawne, hbzne, hbwne]
      have h03 : ¬sameEdge e0 e3 := by
        simp [e0, e3, sameEdge, hawne, havne, hbwne, hbvne]
      have h12 : ¬sameEdge e1 e2 := by
        simp [e1, e2, sameEdge, hbzne, hbwne, hzwne]
      have h13 : ¬sameEdge e1 e3 := by
        simp [e1, e3, sameEdge, hbwne, hbvne, hzwne, hzvne]
      have h23 : ¬sameEdge e2 e3 := by
        simp [e2, e3, sameEdge, hzwne, hzvne]
      exact finish e3 he3 h03 h13 h23 h01 h02 h12

#print axioms hamilton_length_eq_card
#print axioms exists_cycle_edge_avoiding_two
#print axioms exists_two_cycle_edges_avoiding_two

end Brualdi.RealizationGraph.CycleTheorem
