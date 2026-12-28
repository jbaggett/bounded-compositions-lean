/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T1

/-!
# Exact row form for three-coordinate layers

This file formalizes Section 1.2 of `t1_t2_attack.md`: framed row points,
the interval `[ℓ_t,u_t]`, consecutive nonempty rows, (1.9), and the two
possible cross-edge orientations.  It uses the explicit lists from
`Definitions.lean`; no subtype enumeration or graph instance is introduced.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

@[simp]
theorem rowPoint_rowCoord (F : RowFrame) (t y z : ℕ) :
    rowPoint F t y z F.rowCoord = t := by
  simp [rowPoint, F.row_ne_horizontal, F.row_ne_remaining]

@[simp]
theorem rowPoint_horizontalCoord (F : RowFrame) (t y z : ℕ) :
    rowPoint F t y z F.horizontalCoord = y := by
  simp [rowPoint, F.row_ne_horizontal, F.horizontal_ne_remaining]

@[simp]
theorem rowPoint_remainingCoord (F : RowFrame) (t y z : ℕ) :
    rowPoint F t y z F.remainingCoord = z := by
  simp [rowPoint, F.row_ne_remaining, F.horizontal_ne_remaining]

/-- The three labels in a row frame exhaust `Fin 3`. -/
theorem RowFrame.eq_coord (F : RowFrame) (q : Fin 3) :
    q = F.rowCoord ∨ q = F.horizontalCoord ∨ q = F.remainingCoord := by
  exact fin_three_eq_one_of_pairwise_ne F.row_ne_horizontal
    F.row_ne_remaining F.horizontal_ne_remaining

theorem rowPoint_eq_iff (F : RowFrame) {t y z t' y' z' : ℕ} :
    rowPoint F t y z = rowPoint F t' y' z' ↔
      t = t' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h F.rowCoord,
      by simpa using congrFun h F.horizontalCoord,
      by simpa using congrFun h F.remainingCoord⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem rowPoint_injective (F : RowFrame) :
    Function.Injective (fun p : ℕ × ℕ × ℕ => rowPoint F p.1 p.2.1 p.2.2) := by
  intro p q h
  rcases p with ⟨t, y, z⟩
  rcases q with ⟨t', y', z'⟩
  simp only [Prod.fst, Prod.snd] at h ⊢
  exact (rowPoint_eq_iff F).mp h |>.elim fun ht hyz => by
    rcases hyz with ⟨hy, hz⟩
    subst t'
    subst y'
    subst z'
    rfl

/-- Coordinate sum in a framed point. -/
theorem sum_rowPoint (F : RowFrame) (t y z : ℕ) :
    ∑ q, rowPoint F t y z q = t + y + z := by
  simp [rowPoint, Finset.sum_add_distrib]

/-- Every vector is recovered from its three framed coordinates. -/
theorem rowPoint_coordinates (F : RowFrame) (x : Fin 3 → ℕ) :
    rowPoint F (x F.rowCoord) (x F.horizontalCoord) (x F.remainingCoord) = x := by
  funext q
  rcases F.eq_coord q with rfl | rfl | rfl <;> simp

/-- Literal membership in a listed interval. -/
@[simp]
theorem mem_rowValues_iff {a : Fin 3 → ℕ} {s : ℕ} {F : RowFrame}
    {t y : ℕ} :
    y ∈ rowValues a s F t ↔
      t ≤ a F.rowCoord ∧ t ≤ s ∧ InRowInterval a s F t y := by
  unfold rowValues
  by_cases hguard : t ≤ a F.rowCoord ∧ t ≤ s
  · rw [if_pos hguard]
    constructor
    · intro hy
      rcases List.mem_range'.mp hy with ⟨i, hi, rfl⟩
      refine ⟨hguard.1, hguard.2, by omega, ?_⟩
      omega
    · rintro ⟨_, _, hlo, hhi⟩
      apply List.mem_range'.mpr
      refine ⟨y - rowLower a s F t, by omega, ?_⟩
      omega
  · rw [if_neg hguard]
    simp only [List.not_mem_nil, false_iff]
    intro h
    exact hguard ⟨h.1, h.2.1⟩

/-- Formula (1.7)--(1.8): a framed point is feasible exactly when its
within-row coordinate lies in `[ℓ_t,u_t]` and the fixed coordinate is
feasible. -/
theorem rowPoint_inLayer_iff {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} :
    InLayer a s (rowPoint F t y (s - t - y)) ↔
      t ≤ a F.rowCoord ∧ t ≤ s ∧ InRowInterval a s F t y := by
  constructor
  · intro h
    have htcap := h.1 F.rowCoord
    have hycap := h.1 F.horizontalCoord
    have hzcap := h.1 F.remainingCoord
    have hsum : t + y + (s - t - y) = s := by
      rw [← sum_rowPoint]
      exact h.2
    constructor
    · simpa using htcap
    constructor
    · omega
    · constructor
      · simp only [rowLower]
        simp at hzcap
        omega
      · simp only [rowUpper, le_min_iff]
        constructor
        · simpa using hycap
        · omega
  · rintro ⟨htcap, hts, hlo, hhi⟩
    have hycap : y ≤ a F.horizontalCoord := by
      exact (le_min_iff.mp hhi).1
    have hyt : y ≤ s - t := (le_min_iff.mp hhi).2
    have hzcap : s - t - y ≤ a F.remainingCoord := by
      simp only [rowLower] at hlo
      omega
    constructor
    · intro q
      rcases F.eq_coord q with rfl | rfl | rfl
      · simpa using htcap
      · simpa using hycap
      · simpa using hzcap
    · rw [sum_rowPoint]
      omega

/-- Exact row decomposition: list membership is layer membership together
with the chosen row coordinate. -/
theorem mem_rowVertices_iff {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t : ℕ} {x : Fin 3 → ℕ} :
    x ∈ rowVertices a s F t ↔
      x ∈ layerVertices a s ∧ x F.rowCoord = t := by
  constructor
  · intro hx
    rw [rowVertices, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨mem_layerVertices_iff.mpr ?_, by simp⟩
    exact (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy)
  · rintro ⟨hxlayer, hxt⟩
    have hx := mem_layerVertices_iff.mp hxlayer
    let y := x F.horizontalCoord
    let z := x F.remainingCoord
    have hrepr : x = rowPoint F t y z := by
      rw [← rowPoint_coordinates F x, hxt]
    have hsum : t + y + z = s := by
      calc
        t + y + z = ∑ q, rowPoint F t y z q := (sum_rowPoint F t y z).symm
        _ = ∑ q, x q := by rw [hrepr]
        _ = s := hx.2
    have hz : z = s - t - y := by omega
    have hpoint : x = rowPoint F t y (s - t - y) := by
      rw [hrepr, hz]
    rw [rowVertices, List.mem_map]
    refine ⟨y, ?_, hpoint.symm⟩
    rw [mem_rowValues_iff]
    have hin : InLayer a s (rowPoint F t y (s - t - y)) := by
      simpa [hpoint] using hx
    exact (rowPoint_inLayer_iff F).mp hin

theorem rowValues_nodup (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    (rowValues a s F t).Nodup := by
  simp only [rowValues]
  split_ifs
  · exact List.nodup_range'
  · exact List.nodup_nil

theorem rowVertices_nodup (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    (rowVertices a s F t).Nodup := by
  rw [rowVertices]
  apply List.Nodup.map
  · intro y y' h
    simpa using congrFun h F.horizontalCoord
  · exact rowValues_nodup a s F t

/-- The nonempty rows form the consecutive interval
`[s-(a_j+a_k), min(a_i,s)]`. -/
theorem nonemptyRow_iff {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) {t : ℕ} :
    NonemptyRow a s F t ↔ rowFirst a s F ≤ t ∧ t ≤ rowLast a s F := by
  simp only [NonemptyRow, rowFirst, rowLast, rowLower, rowUpper,
    le_min_iff]
  omega

theorem nonempty_rows_consecutive {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t u v : ℕ} (htu : t ≤ u) (huv : u ≤ v)
    (ht : NonemptyRow a s F t) (hv : NonemptyRow a s F v) :
    NonemptyRow a s F u := by
  rw [nonemptyRow_iff F] at ht hv ⊢
  omega

/-- The lower-endpoint half of (1.9). -/
theorem rowLower_succ (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    rowLower a s F (t + 1) = rowLower a s F t ∨
      rowLower a s F t = rowLower a s F (t + 1) + 1 := by
  simp only [rowLower]
  omega

/-- The upper-endpoint half of (1.9). -/
theorem rowUpper_succ (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ) :
    rowUpper a s F (t + 1) = rowUpper a s F t ∨
      rowUpper a s F t = rowUpper a s F (t + 1) + 1 := by
  simp only [rowUpper]
  omega

/-- Horizontal edges are unit transfers from the remaining coordinate to
the within-row coordinate. -/
theorem horizontal_directedUnitTransfer (F : RowFrame) {s t y : ℕ}
    (ht : t ≤ s) (hy : y + 1 ≤ s - t) :
    DirectedUnitTransfer
      (rowPoint F t y (s - t - y))
      (rowPoint F t (y + 1) (s - t - (y + 1))) := by
  refine ⟨F.horizontalCoord, F.remainingCoord,
    F.horizontal_ne_remaining, by simp, ?_, ?_⟩
  · simp
    omega
  · intro q hqy hqz
    rcases F.eq_coord q with rfl | rfl | rfl
    · simp
    · exact (hqy rfl).elim
    · exact (hqz rfl).elim

/-- The first cross-edge orientation in (1.11): `y` is unchanged and one
unit moves from the remaining coordinate to the row coordinate. -/
theorem straightCross_directedUnitTransfer (F : RowFrame) {s t y : ℕ}
    (ht : t + 1 ≤ s) (hy : y ≤ s - (t + 1)) :
    DirectedUnitTransfer
      (rowPoint F t y (s - t - y))
      (rowPoint F (t + 1) y (s - (t + 1) - y)) := by
  refine ⟨F.rowCoord, F.remainingCoord, F.row_ne_remaining, by simp, ?_, ?_⟩
  · simp
    omega
  · intro q hqr hqz
    rcases F.eq_coord q with rfl | rfl | rfl
    · exact (hqr rfl).elim
    · simp
    · exact (hqz rfl).elim

/-- The second, skew cross-edge orientation in (1.11): one unit moves from
the within-row coordinate to the row coordinate. -/
theorem skewCross_directedUnitTransfer (F : RowFrame) {s t y : ℕ}
    (ht : t + 1 ≤ s) (hy : 0 < y) (hys : y ≤ s - t) :
    DirectedUnitTransfer
      (rowPoint F t y (s - t - y))
      (rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1))) := by
  refine ⟨F.rowCoord, F.horizontalCoord, F.row_ne_horizontal,
    by simp, ?_, ?_⟩
  · simp
    omega
  · intro q hqr hqy
    rcases F.eq_coord q with rfl | rfl | rfl
    · exact (hqr rfl).elim
    · exact (hqy rfl).elim
    · simp
      omega

/-! ## Literal horizontal and cross edges -/

/-- The horizontal edge at positions `y,y+1` of row `t`. -/
def horizontalLayerEdge {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y + 1 ∈ rowValues a s F t) : LayerEdge a s where
  left := rowPoint F t y (s - t - y)
  right := rowPoint F t (y + 1) (s - t - (y + 1))
  left_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy)
  right_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy')
  adjacent := horizontal_directedUnitTransfer F
    (mem_rowValues_iff.mp hy).2.1
    (le_min_iff.mp (mem_rowValues_iff.mp hy').2.2.2).2

/-- The straight cross-edge `(t,y)--(t+1,y)`. -/
def straightCrossLayerEdge {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y ∈ rowValues a s F (t + 1)) : LayerEdge a s where
  left := rowPoint F t y (s - t - y)
  right := rowPoint F (t + 1) y (s - (t + 1) - y)
  left_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy)
  right_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy')
  adjacent := straightCross_directedUnitTransfer F
    (mem_rowValues_iff.mp hy').2.1
    (le_min_iff.mp (mem_rowValues_iff.mp hy').2.2.2).2

/-- The skew cross-edge `(t,y)--(t+1,y-1)`.  This is the orientation needed
in the lead-verified overlap-one lozenge case. -/
def skewCrossLayerEdge {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y - 1 ∈ rowValues a s F (t + 1)) (hypos : 0 < y) :
    LayerEdge a s where
  left := rowPoint F t y (s - t - y)
  right := rowPoint F (t + 1) (y - 1) (s - (t + 1) - (y - 1))
  left_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy)
  right_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp hy')
  adjacent := skewCross_directedUnitTransfer F
    (mem_rowValues_iff.mp hy').2.1 hypos
    (le_min_iff.mp (mem_rowValues_iff.mp hy).2.2.2).2

/-- A straight cross-edge is on the perimeter precisely when its fixed
horizontal coordinate is on a horizontal facet. -/
theorem perimeter_straightCross_iff {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y ∈ rowValues a s F (t + 1)) :
    PerimeterEdge (straightCrossLayerEdge F hy hy') ↔
      y = 0 ∨ y = a F.horizontalCoord := by
  have ht1 : t + 1 ≤ s := (mem_rowValues_iff.mp hy').2.1
  have hys : y ≤ s - (t + 1) :=
    (le_min_iff.mp (mem_rowValues_iff.mp hy').2.2.2).2
  constructor
  · rintro ⟨q, hq⟩
    rcases F.eq_coord q with rfl | rfl | rfl
    · simp [straightCrossLayerEdge] at hq
      omega
    · simp [straightCrossLayerEdge] at hq
      omega
    · simp [straightCrossLayerEdge] at hq
      omega
  · intro h
    refine ⟨F.horizontalCoord, ?_⟩
    rcases h with rfl | hcap
    · exact Or.inl (by simp [straightCrossLayerEdge])
    · exact Or.inr (by simp [straightCrossLayerEdge, hcap])

/-- A skew cross-edge is on the perimeter precisely when its fixed
remaining coordinate is on a remaining-coordinate facet. -/
theorem perimeter_skewCross_iff {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame)
    {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y - 1 ∈ rowValues a s F (t + 1)) (hypos : 0 < y) :
    PerimeterEdge (skewCrossLayerEdge F hy hy' hypos) ↔
      s - t - y = 0 ∨ s - t - y = a F.remainingCoord := by
  have ht1 : t + 1 ≤ s := (mem_rowValues_iff.mp hy').2.1
  have hys : y ≤ s - t :=
    (le_min_iff.mp (mem_rowValues_iff.mp hy).2.2.2).2
  have hz : s - (t + 1) - (y - 1) = s - t - y := by omega
  constructor
  · rintro ⟨q, hq⟩
    rcases F.eq_coord q with rfl | rfl | rfl
    · simp [skewCrossLayerEdge] at hq
      omega
    · simp [skewCrossLayerEdge] at hq
      omega
    · simp [skewCrossLayerEdge, hz] at hq
      omega
  · intro h
    refine ⟨F.remainingCoord, ?_⟩
    rcases h with hz0 | hzcap
    · exact Or.inl (by simp [skewCrossLayerEdge, hz, hz0])
    · exact Or.inr (by simp [skewCrossLayerEdge, hz, hzcap])

theorem sameEdge_refl {a : Fin 3 → ℕ} {s : ℕ} (e : LayerEdge a s) :
    sameEdge e e := Or.inl ⟨rfl, rfl⟩

theorem sameEdge_symm {a : Fin 3 → ℕ} {s : ℕ} {e f : LayerEdge a s}
    (h : sameEdge e f) : sameEdge f e := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨hl.symm, hr.symm⟩
  · exact Or.inr ⟨hr.symm, hl.symm⟩

theorem sameEdge_trans {a : Fin 3 → ℕ} {s : ℕ} {e f g : LayerEdge a s}
    (hef : sameEdge e f) (hfg : sameEdge f g) : sameEdge e g := by
  rcases hef with ⟨hel, her⟩ | ⟨hel, her⟩ <;>
    rcases hfg with ⟨hfl, hfr⟩ | ⟨hfl, hfr⟩
  · exact Or.inl ⟨hel.trans hfl, her.trans hfr⟩
  · exact Or.inr ⟨hel.trans hfl, her.trans hfr⟩
  · exact Or.inr ⟨hel.trans hfr, her.trans hfl⟩
  · exact Or.inl ⟨hel.trans hfr, her.trans hfl⟩

private theorem straightCross_ne_skew {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y y' : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy1 : y ∈ rowValues a s F (t + 1))
    (hy' : y' ∈ rowValues a s F t)
    (hy1' : y' - 1 ∈ rowValues a s F (t + 1)) (hypos : 0 < y') :
    ¬ sameEdge (straightCrossLayerEdge F hy hy1)
      (skewCrossLayerEdge F hy' hy1' hypos) := by
  intro h
  rcases h with ⟨hll, hrr⟩ | ⟨hlr, hrl⟩
  · have hllc := congrFun hll F.horizontalCoord
    have hrrc := congrFun hrr F.horizontalCoord
    simp [straightCrossLayerEdge, skewCrossLayerEdge] at hllc hrrc
    omega
  · have hlrc := congrFun hlr F.horizontalCoord
    have hrlc := congrFun hrl F.horizontalCoord
    simp [straightCrossLayerEdge, skewCrossLayerEdge] at hlrc hrlc
    omega

private theorem straightCross_same_y {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y y' : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy1 : y ∈ rowValues a s F (t + 1))
    (hy' : y' ∈ rowValues a s F t)
    (hy1' : y' ∈ rowValues a s F (t + 1))
    (h : sameEdge (straightCrossLayerEdge F hy hy1)
      (straightCrossLayerEdge F hy' hy1')) : y = y' := by
  rcases h with ⟨hll, _⟩ | ⟨hlr, _⟩
  · simpa [straightCrossLayerEdge] using congrFun hll F.horizontalCoord
  · simpa [straightCrossLayerEdge] using congrFun hlr F.horizontalCoord

private theorem skewCross_same_y {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y y' : ℕ}
    (hy : y ∈ rowValues a s F t)
    (hy1 : y - 1 ∈ rowValues a s F (t + 1)) (hypos : 0 < y)
    (hy' : y' ∈ rowValues a s F t)
    (hy1' : y' - 1 ∈ rowValues a s F (t + 1)) (hypos' : 0 < y')
    (h : sameEdge (skewCrossLayerEdge F hy hy1 hypos)
      (skewCrossLayerEdge F hy' hy1' hypos')) : y = y' := by
  rcases h with ⟨hll, _⟩ | ⟨hlr, hrl⟩
  · simpa [skewCrossLayerEdge] using congrFun hll F.horizontalCoord
  · have h0 := congrFun hlr F.horizontalCoord
    have h1 := congrFun hrl F.horizontalCoord
    simp [skewCrossLayerEdge] at h0 h1
    omega

/-- Perimeter membership depends only on the underlying undirected edge. -/
theorem perimeterEdge_congr {a : Fin 3 → ℕ} {s : ℕ}
    {e f : LayerEdge a s} (hef : sameEdge e f) :
    PerimeterEdge e ↔ PerimeterEdge f := by
  rcases hef with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩ <;>
      simpa [hl, hr] using hq
  · constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩ <;>
      simpa [hl, hr, and_comm] using hq

/-- Literal cross-edges between rows `t` and `t+1`, in either orientation
from (1.11), modulo the harmless orientation of `LayerEdge`. -/
def CrossEdgeAt (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ)
    (e : LayerEdge a s) : Prop :=
  (∃ y : ℕ, ∃ hy : y ∈ rowValues a s F t,
      ∃ hy' : y ∈ rowValues a s F (t + 1),
      sameEdge e (straightCrossLayerEdge F hy hy')) ∨
    (∃ y : ℕ, ∃ hy : y ∈ rowValues a s F t,
      ∃ hy' : y - 1 ∈ rowValues a s F (t + 1), ∃ hypos : 0 < y,
      sameEdge e (skewCrossLayerEdge F hy hy' hypos))

/-- The two extreme cross-edges: common left/common right endpoints in the
straight case, or shifted left/shifted right endpoints in the skew case. -/
def ExtremeCrossEdgeAt (a : Fin 3 → ℕ) (s : ℕ) (F : RowFrame) (t : ℕ)
    (e : LayerEdge a s) : Prop :=
  (∃ y : ℕ, ∃ hy : y ∈ rowValues a s F t,
      ∃ hy' : y ∈ rowValues a s F (t + 1),
      sameEdge e (straightCrossLayerEdge F hy hy') ∧
        ((y = rowLower a s F t ∧ y = rowLower a s F (t + 1)) ∨
          (y = rowUpper a s F t ∧ y = rowUpper a s F (t + 1)))) ∨
    (∃ y : ℕ, ∃ hy : y ∈ rowValues a s F t,
      ∃ hy' : y - 1 ∈ rowValues a s F (t + 1), ∃ hypos : 0 < y,
      sameEdge e (skewCrossLayerEdge F hy hy' hypos) ∧
        ((y = rowLower a s F t ∧ y - 1 = rowLower a s F (t + 1)) ∨
          (y = rowUpper a s F t ∧ y - 1 = rowUpper a s F (t + 1))))

private theorem straight_extreme_iff {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y ∈ rowValues a s F (t + 1)) :
    ((y = rowLower a s F t ∧ y = rowLower a s F (t + 1)) ∨
        (y = rowUpper a s F t ∧ y = rowUpper a s F (t + 1))) ↔
      y = 0 ∨ y = a F.horizontalCoord := by
  have h0 := mem_rowValues_iff.mp hy
  have h1 := mem_rowValues_iff.mp hy'
  simp only [InRowInterval, rowLower, rowUpper, le_min_iff] at h0 h1
  simp only [rowLower, rowUpper, min_def]
  split_ifs <;> omega

private theorem skew_extreme_iff {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t y : ℕ} (hy : y ∈ rowValues a s F t)
    (hy' : y - 1 ∈ rowValues a s F (t + 1)) (hypos : 0 < y) :
    ((y = rowLower a s F t ∧ y - 1 = rowLower a s F (t + 1)) ∨
        (y = rowUpper a s F t ∧ y - 1 = rowUpper a s F (t + 1))) ↔
      s - t - y = 0 ∨ s - t - y = a F.remainingCoord := by
  have h0 := mem_rowValues_iff.mp hy
  have h1 := mem_rowValues_iff.mp hy'
  simp only [InRowInterval, rowLower, rowUpper, le_min_iff] at h0 h1
  simp only [rowLower, rowUpper, min_def]
  split_ifs <;> omega

/-- Section 1.2's perimeter characterization: among cross-edges at a gap,
the perimeter edges are exactly the two extreme cross-edges. -/
theorem crossEdge_perimeter_iff_extreme {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} {e : LayerEdge a s}
    (he : CrossEdgeAt a s F t e) :
    PerimeterEdge e ↔ ExtremeCrossEdgeAt a s F t e := by
  rcases he with hstraight | hskew
  · rcases hstraight with ⟨y, hy, hy', heq⟩
    have hper := perimeterEdge_congr heq
    rw [hper, perimeter_straightCross_iff F hy hy',
      ← straight_extreme_iff F hy hy']
    constructor
    · intro h
      exact Or.inl ⟨y, hy, hy', heq, h⟩
    · rintro (⟨y', hy0, hy1, heq', h⟩ |
        ⟨y', hy0, hy1, hypos, heq', h⟩)
      · have hs : sameEdge (straightCrossLayerEdge F hy hy')
            (straightCrossLayerEdge F hy0 hy1) := by
          exact sameEdge_trans (sameEdge_symm heq) heq'
        have hyy := straightCross_same_y F hy hy' hy0 hy1 hs
        subst y'
        exact h
      · have hs : sameEdge (straightCrossLayerEdge F hy hy')
            (skewCrossLayerEdge F hy0 hy1 hypos) := by
          exact sameEdge_trans (sameEdge_symm heq) heq'
        exact (straightCross_ne_skew F hy hy' hy0 hy1 hypos hs).elim
  · rcases hskew with ⟨y, hy, hy', hypos, heq⟩
    have hper := perimeterEdge_congr heq
    rw [hper, perimeter_skewCross_iff F hy hy' hypos,
      ← skew_extreme_iff F hy hy' hypos]
    constructor
    · intro h
      exact Or.inr ⟨y, hy, hy', hypos, heq, h⟩
    · rintro (⟨y', hy0, hy1, heq', h⟩ |
        ⟨y', hy0, hy1, hypos', heq', h⟩)
      · have hs : sameEdge (skewCrossLayerEdge F hy hy' hypos)
            (straightCrossLayerEdge F hy0 hy1) := by
          exact sameEdge_trans (sameEdge_symm heq) heq'
        exact (straightCross_ne_skew F hy0 hy1 hy hy' hypos
          (sameEdge_symm hs)).elim
      · have hs : sameEdge (skewCrossLayerEdge F hy hy' hypos)
            (skewCrossLayerEdge F hy0 hy1 hypos') := by
          exact sameEdge_trans (sameEdge_symm heq) heq'
        have hyy := skewCross_same_y F hy hy' hypos hy0 hy1 hypos' hs
        subst y'
        exact h

#print axioms rowPoint_rowCoord
#print axioms rowPoint_horizontalCoord
#print axioms rowPoint_remainingCoord
#print axioms RowFrame.eq_coord
#print axioms rowPoint_eq_iff
#print axioms rowPoint_injective
#print axioms sum_rowPoint
#print axioms rowPoint_coordinates
#print axioms mem_rowValues_iff
#print axioms rowPoint_inLayer_iff
#print axioms mem_rowVertices_iff
#print axioms rowValues_nodup
#print axioms rowVertices_nodup
#print axioms nonemptyRow_iff
#print axioms nonempty_rows_consecutive
#print axioms rowLower_succ
#print axioms rowUpper_succ
#print axioms horizontal_directedUnitTransfer
#print axioms straightCross_directedUnitTransfer
#print axioms skewCross_directedUnitTransfer
#print axioms horizontalLayerEdge
#print axioms straightCrossLayerEdge
#print axioms skewCrossLayerEdge
#print axioms perimeter_straightCross_iff
#print axioms perimeter_skewCross_iff
#print axioms perimeterEdge_congr
#print axioms sameEdge_refl
#print axioms sameEdge_symm
#print axioms sameEdge_trans
#print axioms CrossEdgeAt
#print axioms ExtremeCrossEdgeAt
#print axioms crossEdge_perimeter_iff_extreme

end Brualdi.RealizationGraph.CycleTheorem
