/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.BlockChain

/-!
# Slab embeddings for the tower lift

This module records the literal embedding of an old layer in a slab of an
appended box.  The edge and cycle translations below are the bookkeeping
foundation for Lemma T2.1 of the cycle-tower supplement.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Place an old vector in final-coordinate slab `t`. -/
def slabVertex {d : ℕ} (x : Fin d → ℕ) (t : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc x t

@[simp]
theorem slabVertex_castSucc {d : ℕ} (x : Fin d → ℕ) (t : ℕ) (i : Fin d) :
    slabVertex x t i.castSucc = x i := by
  simp [slabVertex]

@[simp]
theorem slabVertex_last {d : ℕ} (x : Fin d → ℕ) (t : ℕ) :
    slabVertex x t (Fin.last d) = t := by
  simp [slabVertex]

theorem slabVertex_injective {d : ℕ} (t : ℕ) :
    Function.Injective (fun x : Fin d → ℕ => slabVertex x t) := by
  intro x y hxy
  funext i
  simpa using congrFun hxy i.castSucc

theorem slabVertex_injective_fixed {d : ℕ} {x y : Fin d → ℕ} {t u : ℕ}
    (h : slabVertex x t = slabVertex y u) : x = y ∧ t = u := by
  constructor
  · funext i
    simpa using congrFun h i.castSucc
  · simpa using congrFun h (Fin.last d)

@[simp]
theorem sum_slabVertex {d : ℕ} (x : Fin d → ℕ) (t : ℕ) :
    (∑ i, slabVertex x t i) = (∑ i, x i) + t := by
  rw [Fin.sum_univ_castSucc]
  simp

@[simp]
theorem capacity_appendCapacity {d : ℕ} (c : Fin d → ℕ) (A : ℕ) :
    capacity (appendCapacity c A) = capacity c + A := by
  change (∑ i, Fin.snoc c A i) = (∑ i, c i) + A
  rw [Fin.sum_univ_castSucc]
  simp

theorem slabVertex_inLayer {d : ℕ} {c : Fin d → ℕ} {A s t : ℕ}
    {x : Fin d → ℕ}
    (hx : InLayer c s x) (ht : t ≤ A) :
    InLayer (appendCapacity c A) (s + t) (slabVertex x t) := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [appendCapacity] using ht
    | cast i => simpa [appendCapacity] using hx.1 i
  · simp [hx.2]

/-- The old rank-`s` population embedded in final-coordinate slab `t`. -/
def slabVertices {d : ℕ} (c : Fin d → ℕ) (s t : ℕ) :
    Finset (Fin (d + 1) → ℕ) :=
  (layerVertices c s).image fun x => slabVertex x t

@[simp]
theorem mem_slabVertices_iff {d : ℕ} {c : Fin d → ℕ} {s t : ℕ}
    {z : Fin (d + 1) → ℕ} :
    z ∈ slabVertices c s t ↔ ∃ x ∈ layerVertices c s, slabVertex x t = z := by
  simp [slabVertices]

theorem slabVertices_disjoint {d : ℕ} {c : Fin d → ℕ} {s q t u : ℕ}
    (htu : t ≠ u) : Disjoint (slabVertices c s t) (slabVertices c q u) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨x, _, hx⟩ := mem_slabVertices_iff.mp hz
  obtain ⟨y, _, hy⟩ := mem_slabVertices_iff.mp hz'
  apply htu
  have hxy : slabVertex x t = slabVertex y u := hx.trans hy.symm
  exact (slabVertex_injective_fixed hxy).2

theorem slabVertex_directedUnitTransfer {d : ℕ} {x y : Fin d → ℕ}
    (t : ℕ) (hxy : DirectedUnitTransfer x y) :
    DirectedUnitTransfer (slabVertex x t) (slabVertex y t) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := hxy
  refine ⟨i.castSucc, j.castSucc, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hij (Fin.castSucc_injective _ h)
  · simpa using hi
  · simpa using hj
  · intro k hki hkj
    induction k using Fin.lastCases with
    | last => simp
    | cast k =>
        simp only [slabVertex_castSucc]
        exact hrest k (fun h => by subst k; exact hki rfl)
          (fun h => by subst k; exact hkj rfl)

/-- Raising only the appended coordinate by one. -/
theorem slabVertex_lessDot_succ {d : ℕ} (x : Fin d → ℕ) (t : ℕ) :
    LessDot (slabVertex x t) (slabVertex x (t + 1)) := by
  refine ⟨Fin.last d, by simp, ?_⟩
  intro j hj
  induction j using Fin.lastCases with
  | last => exact (hj rfl).elim
  | cast j => simp

/-- A cover relation in the old box remains a cover relation inside one
fixed appended-coordinate slab. -/
theorem slabVertex_lessDot_fixed {d : ℕ} {x y : Fin d → ℕ}
    (h : LessDot x y) (t : ℕ) :
    LessDot (slabVertex x t) (slabVertex y t) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨i.castSucc, ?_, ?_⟩
  · simpa using hi
  · intro j hji
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
        simp only [slabVertex_castSucc]
        exact hrest j (fun h => by subst j; exact hji rfl)

@[simp]
theorem slabVertex_zero_zero {d : ℕ} :
    slabVertex (fun _ : Fin d => 0) 0 = (fun _ : Fin (d + 1) => 0) := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- A cover in the old box becomes a cross-slab unit-transfer edge when the
old rank falls by one and the new coordinate rises by one. -/
theorem cross_directedUnitTransfer_of_lessDot {d : ℕ}
    {low high : Fin d → ℕ} {t : ℕ} (h : LessDot low high) :
    DirectedUnitTransfer (slabVertex high t) (slabVertex low (t + 1)) := by
  obtain ⟨j, hj, hrest⟩ := h
  refine ⟨Fin.last d, j.castSucc, (Fin.castSucc_lt_last j).ne', by simp, ?_, ?_⟩
  · simpa using hj
  · intro k hklast hkj
    induction k using Fin.lastCases with
    | last => exact (hklast rfl).elim
    | cast k =>
        simp only [slabVertex_castSucc]
        exact (hrest k (fun hk => by subst k; exact hkj rfl)).symm

/-- Translate an old layer edge into slab `t`; the ambient rank is written
as `s+t` to keep the arithmetic definitional at construction sites. -/
def liftLayerEdge {d : ℕ} {c : Fin d → ℕ} {A s : ℕ}
    (e : LayerEdge c s) (t : ℕ) (ht : t ≤ A) :
    LayerEdge (appendCapacity c A) (s + t) where
  left := slabVertex e.left t
  right := slabVertex e.right t
  left_mem := mem_layerVertices_iff.mpr <|
    slabVertex_inLayer (mem_layerVertices_iff.mp e.left_mem) ht
  right_mem := mem_layerVertices_iff.mpr <|
    slabVertex_inLayer (mem_layerVertices_iff.mp e.right_mem) ht
  adjacent := slabVertex_directedUnitTransfer t e.adjacent

/-- Rank-cast a translated edge along an arithmetic equality. -/
def liftLayerEdgeAt {d : ℕ} {c : Fin d → ℕ} {A s t r : ℕ}
    (e : LayerEdge c s) (ht : t ≤ A) (h : s + t = r) :
    LayerEdge (appendCapacity c A) r := by
  subst r
  exact liftLayerEdge e t ht

theorem liftLayerEdgeAt_endpoints {d : ℕ} {c : Fin d → ℕ}
    {A s t r : ℕ} (e : LayerEdge c s) (ht : t ≤ A) (h : s + t = r) :
    (liftLayerEdgeAt e ht h).left = slabVertex e.left t ∧
      (liftLayerEdgeAt e ht h).right = slabVertex e.right t := by
  subst r
  simp [liftLayerEdgeAt, liftLayerEdge]

theorem sameEdge_liftLayerEdgeAt_iff {d : ℕ} {c : Fin d → ℕ}
    {A s t r : ℕ} (e f : LayerEdge c s) (ht : t ≤ A) (h : s + t = r) :
    sameEdge (liftLayerEdgeAt e ht h) (liftLayerEdgeAt f ht h) ↔ sameEdge e f := by
  subst r
  simp only [liftLayerEdgeAt, liftLayerEdge, sameEdge]
  constructor
  · rintro (hef | hef)
    · exact Or.inl ⟨(slabVertex_injective_fixed hef.1).1,
        (slabVertex_injective_fixed hef.2).1⟩
    · exact Or.inr ⟨(slabVertex_injective_fixed hef.1).1,
        (slabVertex_injective_fixed hef.2).1⟩
  · rintro (hef | hef)
    · exact Or.inl ⟨congrArg (fun x => slabVertex x t) hef.1,
        congrArg (fun x => slabVertex x t) hef.2⟩
    · exact Or.inr ⟨congrArg (fun x => slabVertex x t) hef.1,
        congrArg (fun x => slabVertex x t) hef.2⟩

theorem liftedEdges_ne_of_slab_ne {d : ℕ} {c : Fin d → ℕ}
    {A s q t u r : ℕ} (e : LayerEdge c s) (f : LayerEdge c q)
    (ht : t ≤ A) (hu : u ≤ A) (hsum : s + t = r) (hqsum : q + u = r)
    (htu : t ≠ u) :
    ¬sameEdge (liftLayerEdgeAt e ht hsum) (liftLayerEdgeAt f hu hqsum) := by
  intro hsame
  have he := liftLayerEdgeAt_endpoints e ht hsum
  have hf := liftLayerEdgeAt_endpoints f hu hqsum
  rcases hsame with hsame | hsame
  · have hlast := congrFun (he.1.symm.trans (hsame.1.trans hf.1)) (Fin.last d)
    exact htu (by simpa using hlast)
  · have hlast := congrFun (he.1.symm.trans (hsame.1.trans hf.2)) (Fin.last d)
    exact htu (by simpa using hlast)

theorem sameEdge_symm_generic {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {e f : LayerEdge c r} (h : sameEdge e f) : sameEdge f e := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0.symm, h1.symm⟩
  · exact Or.inr ⟨h1.symm, h0.symm⟩

private theorem cyclePairsAux_map {V W : Type*} (f : V → W)
    (first previous : V) (xs : List V) :
    cyclePairsAux (f first) (f previous) (xs.map f) =
      (cyclePairsAux first previous xs).map fun p => (f p.1, f p.2) := by
  induction xs generalizing previous with
  | nil => simp [cyclePairsAux]
  | cons x xs ih => simp [cyclePairsAux, ih]

theorem cyclePairs_map {V W : Type*} (f : V → W) (word : List V) :
    cyclePairs (word.map f) =
      (cyclePairs word).map fun p => (f p.1, f p.2) := by
  cases word with
  | nil => rfl
  | cons x xs =>
      simp only [List.map_cons, cyclePairs]
      exact cyclePairsAux_map f x x xs

/-- A Hamilton cycle remains a Hamilton cycle on its embedded slab. -/
theorem liftCycle_hamilton {d : ℕ} {c : Fin d → ℕ} {A s t : ℕ}
    {cyc : List (Fin d → ℕ)} (ht : t ≤ A)
    (hcyc : IsHamiltonCycle (Gamma c s) cyc) :
    IsHamiltonCycle
      (inducedListedGraph (Gamma (appendCapacity c A) (s + t))
        (slabVertices c s t))
      (cyc.map fun x => slabVertex x t) := by
  refine ⟨hcyc.1.map (slabVertex_injective t), ?_, ?_, ?_⟩
  · simpa using hcyc.2.1
  · intro z
    constructor
    · rw [List.mem_map]
      rintro ⟨x, hx, rfl⟩
      exact mem_slabVertices_iff.mpr ⟨x, (hcyc.2.2.1 x).mp hx, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_slabVertices_iff.mp hz
      rw [List.mem_map]
      exact ⟨x, (hcyc.2.2.1 x).mpr hx, rfl⟩
  · intro p hp
    rw [cyclePairs_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact slabVertex_directedUnitTransfer t (hcyc.2.2.2 q hq)

theorem edgeOnCycle_lift {d : ℕ} {c : Fin d → ℕ} {A s t r : ℕ}
    (e : LayerEdge c s) (cyc : List (Fin d → ℕ))
    (ht : t ≤ A) (h : s + t = r) (he : EdgeOnCycle e cyc) :
    EdgeOnCycle (liftLayerEdgeAt e ht h)
      (cyc.map fun x => slabVertex x t) := by
  subst r
  simp only [liftLayerEdgeAt, liftLayerEdge]
  rcases he with he | he
  · exact Or.inl (by rw [cyclePairs_map]; exact List.mem_map.mpr ⟨_, he, rfl⟩)
  · exact Or.inr (by rw [cyclePairs_map]; exact List.mem_map.mpr ⟨_, he, rfl⟩)

/-- One chosen endpoint matching for compatible consecutive old ports. -/
structure PortMatching {d : ℕ} {c : Fin d → ℕ} {s : ℕ}
    (low : LayerEdge c s) (high : LayerEdge c (s + 1)) where
  low0 : Fin d → ℕ
  low1 : Fin d → ℕ
  high0 : Fin d → ℕ
  high1 : Fin d → ℕ
  low_pair : low0 = low.left ∧ low1 = low.right ∨
    low0 = low.right ∧ low1 = low.left
  high_pair : high0 = high.left ∧ high1 = high.right
  cover0 : LessDot low0 high0
  cover1 : LessDot low1 high1

theorem portMatching_nonempty {d : ℕ} {c : Fin d → ℕ} {s : ℕ}
    (low : LayerEdge c s) (high : LayerEdge c (s + 1))
    (h : EdgeCompatible low high) : Nonempty (PortMatching low high) := by
  rcases h with h | h
  · exact ⟨⟨low.left, low.right, high.left, high.right,
      Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h.1, h.2⟩⟩
  · exact ⟨⟨low.right, low.left, high.left, high.right,
      Or.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h.2, h.1⟩⟩

noncomputable def portMatching {d : ℕ} {c : Fin d → ℕ} {s : ℕ}
    (low : LayerEdge c s) (high : LayerEdge c (s + 1))
    (h : EdgeCompatible low high) : PortMatching low high :=
  Classical.choice (portMatching_nonempty low high h)

/-- The first cross edge installed at a compatible slab interface. -/
noncomputable def seamEdgeAt {d : ℕ} {c : Fin d → ℕ} {A s t r : ℕ}
    (low : LayerEdge c s) (high : LayerEdge c (s + 1))
    (hcompat : EdgeCompatible low high) (ht : t + 1 ≤ A)
    (hr : (s + 1) + t = r) : LayerEdge (appendCapacity c A) r := by
  let M := portMatching low high hcompat
  subst r
  refine {
    left := slabVertex M.high0 t
    right := slabVertex M.low0 (t + 1)
    left_mem := mem_layerVertices_iff.mpr ?_
    right_mem := mem_layerVertices_iff.mpr ?_
    adjacent := cross_directedUnitTransfer_of_lessDot M.cover0 }
  · apply slabVertex_inLayer (s := s + 1) (t := t)
      (A := A) (mem_layerVertices_iff.mp ?_) (by omega)
    rcases M.high_pair with ⟨h0, _⟩
    rw [h0]
    exact high.left_mem
  · have hlow : InLayer (appendCapacity c A) (s + (t + 1))
        (slabVertex M.low0 (t + 1)) := by
      apply slabVertex_inLayer (s := s) (t := t + 1)
        (A := A) (mem_layerVertices_iff.mp ?_) ht
      rcases M.low_pair with hpair | hpair
      · rw [hpair.1]
        exact low.left_mem
      · rw [hpair.1]
        exact low.right_mem
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlow

theorem seamEdgeAt_endpoints {d : ℕ} {c : Fin d → ℕ} {A s t r : ℕ}
    (low : LayerEdge c s) (high : LayerEdge c (s + 1))
    (hcompat : EdgeCompatible low high) (ht : t + 1 ≤ A)
    (hr : (s + 1) + t = r) :
    (seamEdgeAt low high hcompat ht hr).left =
        slabVertex (portMatching low high hcompat).high0 t ∧
      (seamEdgeAt low high hcompat ht hr).right =
        slabVertex (portMatching low high hcompat).low0 (t + 1) := by
  subst r
  exact ⟨rfl, rfl⟩

theorem seamEdgeAt_compatible_translate {d : ℕ} {c : Fin d → ℕ}
    {A s t r : ℕ} (low : LayerEdge c s) (high : LayerEdge c (s + 1))
    (hcompat : EdgeCompatible low high) (ht : t + 2 ≤ A)
    (hr : (s + 1) + t = r) :
    EdgeCompatible (seamEdgeAt low high hcompat (by omega) hr)
      (seamEdgeAt low high hcompat ht (by omega : (s + 1) + (t + 1) = r + 1)) := by
  left
  constructor
  · rw [(seamEdgeAt_endpoints low high hcompat (by omega) hr).1,
      (seamEdgeAt_endpoints low high hcompat ht
        (by omega : (s + 1) + (t + 1) = r + 1)).1]
    exact slabVertex_lessDot_succ _ _
  · rw [(seamEdgeAt_endpoints low high hcompat (by omega) hr).2,
      (seamEdgeAt_endpoints low high hcompat ht
        (by omega : (s + 1) + (t + 1) = r + 1)).2]
    exact slabVertex_lessDot_succ _ _

#print axioms slabVertex
#print axioms capacity_appendCapacity
#print axioms slabVertex_inLayer
#print axioms slabVertex_directedUnitTransfer
#print axioms slabVertex_lessDot_fixed
#print axioms cross_directedUnitTransfer_of_lessDot
#print axioms liftLayerEdgeAt
#print axioms liftCycle_hamilton
#print axioms edgeOnCycle_lift
#print axioms portMatching
#print axioms seamEdgeAt
#print axioms seamEdgeAt_compatible_translate

end Brualdi.RealizationGraph.CycleTheorem
