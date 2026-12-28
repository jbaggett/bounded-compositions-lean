/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Panconnected.Main
import BrualdiLean.RealizationGraph.TraversalT2.ShortCycleBridge
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSufficiencySkeleton

/-! # Theorem B for the bounded-composition layers of the library

The printed proof is `topics/flipgraphs/pancyclicity/panconnected/PROOF.md`.  This file fixes the
statement boundary (`transferDistance`, `HasPathOfLength`, `pathLengths_iff`), supplies the three-bin
Hamilton cycles, which are Lemma 3.1 of Paper-compositions, and carries the result over from
functions to the coordinate words of `BoundedCompositionLayer`. -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- Half of the total difference of two placements with the same number of balls: the number of
balls that `source` has in excess of `target`, bin by bin. -/
def transferDistance (source target : Vertex) : Nat :=
  (List.zipWith (fun x y => x - y) source target).sum

/-- A path of length `k`, that is, with `k` edges and `k + 1` distinct placements. -/
def HasPathOfLength (layer : BoundedCompositionLayer) (start finish : Vertex) (k : Nat) : Prop :=
  ∃ order : List Vertex, order.length = k + 1 ∧ order.Nodup ∧
    order.head? = some start ∧ order.getLast? = some finish ∧
    (∀ word ∈ order, layer.IsVertex word) ∧ ListConsecutive layer.Adjacent order

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer

namespace BrualdiInterchange.Panconnected

open Finset BrualdiInterchange.TraversalT2 BoundedCompositionLayer
open Brualdi.RealizationGraph.CycleTheorem (DirectedUnitTransfer Gamma IsHamiltonCycle
  mem_layerVertices_iff hasHamiltonCycle_of_dimension_three cyclePairs isChain_of_cyclePairs_adj
  close_of_cyclePairs_adj)

/-! ## Three bins -/

theorem adj_of_directed {d : ℕ} {x y : Fin d → ℕ} (h : DirectedUnitTransfer x y) : Adj x y := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := h
  refine ⟨j, i, hij.symm, ?_⟩
  funext t
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases h1 : t = i
  · subst h1; simp [hij, hi]
  · by_cases h2 : t = j
    · subst h2; simp [h1, hj]
    · simp [h1, h2, hrest t h1 h2]

theorem directed_of_adj {d : ℕ} {x y : Fin d → ℕ} (h : Adj x y) : DirectedUnitTransfer x y := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨j, i, hij.symm, ?_, ?_, fun k hkj hki => ?_⟩
  · have := Adj.apply h j; simpa [hij.symm] using this.symm
  · have := Adj.apply h i; simpa [hij] using this
  · have := Adj.apply h k; simpa [hkj, hki] using this.symm

/-- A Hamilton cycle of the library, started at a given placement. -/
theorem cycleFrom_of_isHamiltonCycle {d : ℕ} {c : Fin d → ℕ} {s : ℕ} {cyc : List (Fin d → ℕ)}
    (h : IsHamiltonCycle (Gamma c s) cyc) {u : Fin d → ℕ} (hu : Vert c s u) :
    CycleFrom c s u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmem : ∀ x, x ∈ cyc ↔ Vert c s x := fun x => (h3 x).trans mem_layerVertices_iff
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hmem u).mpr hu)
  have hrot : (pre ++ u :: post).rotate pre.length = u :: (post ++ pre) := by
    rw [List.rotate_append_length_eq]; rfl
  have hpairs : ∀ p ∈ cyclePairs (u :: (post ++ pre)), Adj p.1 p.2 := by
    intro p hp
    rw [← hrot, Brualdi.RealizationGraph.CycleTheorem.cyclePairs_rotate, List.mem_rotate] at hp
    exact adj_of_directed (h4 p hp)
  have hperm : (u :: (post ++ pre)).Perm (pre ++ u :: post) := by
    rw [← hrot]; exact List.rotate_perm _ _
  refine ⟨u :: (post ++ pre), by rw [hperm.length_eq]; exact h2, hperm.nodup_iff.mpr h1,
    isChain_of_cyclePairs_adj u (post ++ pre) hpairs, rfl, ?_, fun x => ?_⟩
  · intro w hw
    have hclose := close_of_cyclePairs_adj u (post ++ pre) hpairs
    have : (post ++ pre).getLast?.getD u = w := by
      cases hxs : (post ++ pre).getLast? <;> simpa [List.getLast?_cons, hxs] using hw
    rwa [this] at hclose
  · rw [hperm.mem_iff]; exact hmem x

/-- Lemma 3.1 of Paper-compositions, for three bins of positive capacity among any number. -/
theorem threeBinCycles (d : ℕ) : ThreeBinCycles (Fin d) := by
  intro a s h3 hs hs' u hu
  let e : Fin 3 ≃ {i // i ∈ univ.filter fun i => 0 < a i} :=
    (Finset.equivFinOfCardEq h3).symm
  let b : Fin 3 → Fin d := fun j => (e j).1
  have hb : Function.Injective b := fun x y h => e.injective (Subtype.ext h)
  have hpos : ∀ j, 0 < (a ∘ b) j := fun j => (mem_filter.mp (e j).2).2
  have hoff : ∀ i, (¬ ∃ j, b j = i) → a i = 0 := by
    intro i hi
    by_contra h0
    refine hi ⟨e.symm ⟨i, by simpa using Nat.pos_of_ne_zero h0⟩, ?_⟩
    simp [b]
  have hsum : ∑ j, (a ∘ b) j = ∑ i, a i := by
    rw [← sum_ext hb (a ∘ b)]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : ∃ j, b j = i
    · obtain ⟨j, rfl⟩ := h; rw [ext_apply hb]; rfl
    · rw [ext_off _ h, hoff i h]
  obtain ⟨cyc, hcyc⟩ := hasHamiltonCycle_of_dimension_three 3 (a ∘ b) rfl hpos s hs
    (by change s < ∑ j, (a ∘ b) j; omega)
  exact CycleFrom.ext hb hoff hu (cycleFrom_of_isHamiltonCycle hcyc
    ((vert_ext hb).mpr (by rw [ext_comp hb hoff hu]; exact hu)))

/-- **Theorem B** for functions. -/
theorem pan {d : ℕ} (a : Fin d → ℕ) (s : ℕ) (h4 : 4 ≤ bins a) (hs : 0 < s)
    (hs' : s < ∑ i, a i) : Pan a s := pan_of_three (threeBinCycles d) _ a s rfl h4 hs hs'

/-- No path is shorter than the distance. -/
theorem delta_le_of_chain {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℕ} :
    ∀ (l : List (ι → ℕ)) (u : ι → ℕ), l.IsChain Adj → l.head? = some u → l.getLast? = some v →
      delta u v + 1 ≤ l.length := by
  intro l
  induction l with
  | nil => intro u _ h; simp at h
  | cons x l ih =>
      intro u hc hu hv
      obtain rfl : x = u := by simpa using hu
      cases l with
      | nil =>
          obtain rfl : x = v := by simpa using hv
          simp [delta_self]
      | cons y l =>
          obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.mp hc
          have h1 := ih y hc rfl (by simpa [List.getLast?_cons] using hv)
          have h2 := delta_triangle x y v
          rw [delta_adj hxy] at h2
          simp only [List.length_cons] at h1 ⊢
          omega

/-! ## The layers of the library -/

section Layer

variable (layer : BoundedCompositionLayer)

/-- The coordinates of a word. -/
def coords (word : Vertex) : Fin layer.dimension → ℕ := fun i => layer.coordinate word i

/-- The capacities of a layer. -/
def caps : Fin layer.dimension → ℕ := fun i => layer.capacity i

theorem ofFn_coords {word : Vertex} (h : layer.IsVertex word) :
    List.ofFn (coords layer word) = word :=
  short_ofFn_coordinate layer word _ (layer.isVertex_length word h)

theorem isVertex_ofFn (x : Fin layer.dimension → ℕ) :
    layer.IsVertex (List.ofFn x) ↔ Vert (caps layer) layer.rank x :=
  short_vector_vertex layer rfl x

theorem coords_ofFn (x : Fin layer.dimension → ℕ) : coords layer (List.ofFn x) = x := by
  funext i; simp [coords, coordinate_ofFn]

theorem vert_coords {word : Vertex} (h : layer.IsVertex word) :
    Vert (caps layer) layer.rank (coords layer word) :=
  (isVertex_ofFn layer _).mp (by rwa [ofFn_coords layer h])

theorem adjacent_ofFn {x y : Fin layer.dimension → ℕ} (hx : Vert (caps layer) layer.rank x)
    (hy : Vert (caps layer) layer.rank y) (h : Adj x y) :
    layer.Adjacent (List.ofFn x) (List.ofFn y) :=
  ⟨(isVertex_ofFn layer x).mpr hx, (isVertex_ofFn layer y).mpr hy,
    Or.inl (short_vector_transfer layer rfl x y (directed_of_adj h))⟩

theorem adj_coords {w z : Vertex} (h : layer.Adjacent w z) :
    Adj (coords layer w) (coords layer z) := by
  have key : ∀ w z, layer.UnitTransfer w z → Adj (coords layer w) (coords layer z) := by
    intro w z h
    obtain ⟨i, j, hij, hi, hj, hrest⟩ := (unitTransfer_iff_fin layer rfl w z).mp h
    refine adj_of_directed ⟨i, j, hij, hi, hj, fun k hki hkj => ?_⟩
    rcases hrest k with h | h | h
    · exact absurd h hki
    · exact absurd h hkj
    · exact h.symm
  rcases h.2.2 with h | h
  · exact key w z h
  · exact adj_symm _ _ (key z w h)

theorem order_layer : order (caps layer) layer.rank = layer.vertices.length := by
  rw [← List.toFinset_card_of_nodup layer.vertices_nodup, order]
  refine card_bij' (fun x _ => List.ofFn x) (fun w _ => coords layer w) ?_ ?_ ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr ((isVertex_ofFn layer x).mpr (mem_verts.mp hx))
  · intro w hw
    exact mem_verts.mpr (vert_coords layer (List.mem_toFinset.mp hw))
  · intro x _; exact coords_ofFn layer x
  · intro w hw; exact ofFn_coords layer (List.mem_toFinset.mp hw)

theorem sum_caps : ∑ i, caps layer i = layer.totalCapacity := by
  have h := congrArg List.sum (short_ofFn_coordinate layer layer.capacities layer.dimension rfl)
  simpa only [List.sum_ofFn, coordinate_capacities, totalCapacity, caps] using h

theorem bins_caps (hpositive : layer.PositiveCapacities) : bins (caps layer) = layer.dimension := by
  unfold bins
  rw [filter_true_of_mem (p := fun i => 0 < caps layer i) fun i _ => hpositive i]
  simp

theorem delta_coords {u v : Vertex} (hu : layer.IsVertex u) (hv : layer.IsVertex v) :
    delta (coords layer u) (coords layer v) = transferDistance u v := by
  have key : ∀ (n : ℕ) (x y : Fin n → ℕ),
      transferDistance (List.ofFn x) (List.ofFn y) = ∑ i, (x i - y i) := by
    intro n
    induction n with
    | zero => intro x y; simp [transferDistance]
    | succ n ih =>
        intro x y
        have := ih (fun i => x i.succ) (fun i => y i.succ)
        simp only [transferDistance] at this ⊢
        rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, this,
          Fin.sum_univ_succ]
  conv_rhs => rw [← ofFn_coords layer hu, ← ofFn_coords layer hv]
  rw [key]; rfl

end Layer

end BrualdiInterchange.Panconnected

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open Panconnected

/-- **Theorem B.**  Let a bounded-composition graph have at least four bins of positive capacity and
a proper number of balls.  Two distinct placements are joined by a path of length `k` exactly when
`k` is at least their distance and at most the number of placements minus one. -/
theorem pathLengths_iff (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : 4 ≤ layer.dimension) {start finish : Vertex}
    (hstart : layer.IsVertex start) (hfinish : layer.IsVertex finish) (hne : start ≠ finish)
    (k : Nat) : layer.HasPathOfLength start finish k ↔
      transferDistance start finish ≤ k ∧ k + 1 ≤ layer.vertices.length := by
  have hu := vert_coords layer hstart
  have hv := vert_coords layer hfinish
  constructor
  · rintro ⟨l, h1, h2, h3, h4, h5, h6⟩
    rw [listConsecutive_iff_isChain_t2] at h6
    constructor
    · have h := delta_le_of_chain (v := coords layer finish) (l.map (coords layer))
        (coords layer start) (by
          rw [List.isChain_map]; exact h6.imp fun x y hxy => adj_coords layer hxy)
        (by rw [List.head?_map, h3]; rfl) (by rw [List.getLast?_map, h4]; rfl)
      rw [delta_coords layer hstart hfinish, List.length_map, h1] at h
      omega
    · rw [← h1]
      exact (h2.subperm fun x hx => h5 x hx).length_le
  · rintro ⟨h1, h2⟩
    have hP := pan (caps layer) layer.rank (by rw [bins_caps layer hpositive]; exact hdimension)
      hproper.1 (by rw [sum_caps]; exact hproper.2) (coords layer start) (coords layer finish) hu hv
      (fun h => hne (by rw [← ofFn_coords layer hstart, ← ofFn_coords layer hfinish, h])) (k + 1)
      (by rw [delta_coords layer hstart hfinish]; omega) (by rw [order_layer]; exact h2)
    obtain ⟨l, g1, g2, g3, g4, g5, g6⟩ := hP.map (P' := layer.IsVertex) (R' := layer.Adjacent)
      List.ofFn (fun x y _ _ h => List.ofFn_injective h)
      (fun x hx => (isVertex_ofFn layer x).mpr hx) (fun x y hx hy h => adjacent_ofFn layer hx hy h)
    rw [ofFn_coords layer hstart] at g4
    rw [ofFn_coords layer hfinish] at g5
    exact ⟨l, g1, g2, g4, g5, g6, (listConsecutive_iff_isChain_t2 _ _).mpr g3⟩

/-- Theorem 1.2 of Paper-compositions: a Hamilton path between any two placements. -/
theorem hamiltonConnected_of_pathLengths (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : 4 ≤ layer.dimension) : layer.HamiltonConnected := by
  intro start finish hstart hfinish hne
  have hpos : 0 < layer.vertices.length := List.length_pos_of_mem hstart
  have hd : transferDistance start finish + 1 ≤ layer.vertices.length := by
    rw [← delta_coords layer hstart hfinish, ← order_layer]
    exact delta_lt_order (vert_coords layer hstart) (vert_coords layer hfinish)
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := (pathLengths_iff layer hpositive hproper hdimension hstart hfinish
    hne (layer.vertices.length - 1)).mpr ⟨by omega, by omega⟩
  refine ⟨l, hstart, hfinish, h3, h4, h2, h6, fun x => ⟨h5 x, fun hx => ?_⟩⟩
  have hperm := (h2.subperm fun x hx => h5 x hx : List.Subperm l layer.vertices).perm_of_length_le
    (by omega)
  exact hperm.mem_iff.mpr hx

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
