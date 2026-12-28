/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.T2Full

/-!
# Triple cycle tower

This module composes the T1 continuation with T2.  Two canonical perimeter
edges at the first nonempty row gap supply the elementary fact needed to
choose an outgoing port different from the incoming port at every rank.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

def leftBoundaryEdge {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) (t : ℕ)
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1)) :
    LayerEdge a s where
  left := rowPoint F t (rowLower a s F t) (s - t - rowLower a s F t)
  right := rowPoint F (t + 1) (rowLower a s F (t + 1))
    (s - (t + 1) - rowLower a s F (t + 1))
  left_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp (rowLower_mem F ht))
  right_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp (rowLower_mem F ht1))
  adjacent := leftExtreme_adj F ht ht1

def rightBoundaryEdge {a : Fin 3 → ℕ} {s : ℕ} (F : RowFrame) (t : ℕ)
    (ht : NonemptyRow a s F t) (ht1 : NonemptyRow a s F (t + 1)) :
    LayerEdge a s where
  left := rowPoint F t (rowUpper a s F t) (s - t - rowUpper a s F t)
  right := rowPoint F (t + 1) (rowUpper a s F (t + 1))
    (s - (t + 1) - rowUpper a s F (t + 1))
  left_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp (rowUpper_mem F ht))
  right_mem := mem_layerVertices_iff.mpr <|
    (rowPoint_inLayer_iff F).mpr (mem_rowValues_iff.mp (rowUpper_mem F ht1))
  adjacent := rightExtreme_adj F ht ht1

theorem rowFirst_lt_rowLast {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) (F : RowFrame) :
    rowFirst a s F < rowLast a s F := by
  have hcap : capacity a = a F.rowCoord + a F.horizontalCoord +
      a F.remainingCoord := by
    calc
      capacity a = ∑ i, a i := rfl
      _ = ∑ i, rowPoint F (a F.rowCoord) (a F.horizontalCoord)
          (a F.remainingCoord) i := by rw [rowPoint_coordinates F a]
      _ = a F.rowCoord + a F.horizontalCoord + a F.remainingCoord :=
        sum_rowPoint F _ _ _
  simp only [rowFirst, rowLast]
  rw [hcap] at hsc
  have hrow := ha F.rowCoord
  have hhor := ha F.horizontalCoord
  have hrem := ha F.remainingCoord
  rw [min_def]
  split <;> omega

theorem leftBoundaryEdge_perimeter {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    PerimeterEdge (leftBoundaryEdge F t ht ht1) := by
  rcases rowLower_succ a s F t with heq | heq
  · have hz : rowLower a s F t = 0 := by
      have ht1s := ht1.2.1
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le ht1s
      rw [hq] at heq ⊢
      simp only [rowLower] at heq ⊢
      omega
    refine ⟨F.horizontalCoord, Or.inl ?_⟩
    simp [leftBoundaryEdge, hz, heq]
  · have hcap : s - t - rowLower a s F t = a F.remainingCoord := by
      simp only [rowLower] at heq ⊢
      omega
    have hcap1 : s - (t + 1) - rowLower a s F (t + 1) =
        a F.remainingCoord := by
      simp only [rowLower]
      omega
    refine ⟨F.remainingCoord, Or.inr ?_⟩
    simp [leftBoundaryEdge, hcap, hcap1]

theorem rightBoundaryEdge_perimeter {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    PerimeterEdge (rightBoundaryEdge F t ht ht1) := by
  rcases rowUpper_succ a s F t with heq | heq
  · by_cases hz : rowUpper a s F t = 0
    · refine ⟨F.horizontalCoord, Or.inl ?_⟩
      simp [rightBoundaryEdge, hz, heq]
    · have hcap : rowUpper a s F t = a F.horizontalCoord := by
        have ht1s := ht1.2.1
        simp only [rowUpper] at heq ⊢
        omega
      refine ⟨F.horizontalCoord, Or.inr ?_⟩
      simp [rightBoundaryEdge, hcap, heq]
  · have hz : s - t - rowUpper a s F t = 0 := by
      have hts := ht.2.1
      simp only [rowUpper] at heq ⊢
      omega
    have hz1 : s - (t + 1) - rowUpper a s F (t + 1) = 0 := by
      have ht1s := ht1.2.1
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le ht1s
      rw [hq] at heq ⊢
      simp only [rowUpper] at heq ⊢
      omega
    refine ⟨F.remainingCoord, Or.inl ?_⟩
    simp [rightBoundaryEdge, hz, hz1]

theorem boundaryEdges_distinct {a : Fin 3 → ℕ} {s : ℕ}
    (F : RowFrame) {t : ℕ} (hhor : 0 < a F.horizontalCoord)
    (hrem : 0 < a F.remainingCoord) (ht : NonemptyRow a s F t)
    (ht1 : NonemptyRow a s F (t + 1)) :
    ¬sameEdge (leftBoundaryEdge F t ht ht1)
      (rightBoundaryEdge F t ht ht1) := by
  intro h
  have hlen := adjacent_rows_total_length F hhor hrem ht ht1
  rcases h with h | h
  · have h0 := congrFun h.1 F.horizontalCoord
    have h1 := congrFun h.2 F.horizontalCoord
    simp only [leftBoundaryEdge, rightBoundaryEdge,
      rowPoint_horizontalCoord] at h0 h1
    rw [rowVertices_length F ht, rowVertices_length F ht1] at hlen
    omega
  · have hrow := congrFun h.1 F.rowCoord
    simp [leftBoundaryEdge, rightBoundaryEdge] at hrow

theorem two_distinct_perimeter_edges {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) :
    ∃ e f : LayerEdge a s, PerimeterEdge e ∧ PerimeterEdge f ∧
      ¬sameEdge e f := by
  let F := standardRowFrame0
  let t := rowFirst a s F
  have hlt := rowFirst_lt_rowLast ha hs hsc F
  have ht : NonemptyRow a s F t :=
    (nonemptyRow_iff F).mpr ⟨le_rfl, hlt.le⟩
  have ht1 : NonemptyRow a s F (t + 1) :=
    (nonemptyRow_iff F).mpr ⟨by omega, by omega⟩
  exact ⟨leftBoundaryEdge F t ht ht1, rightBoundaryEdge F t ht ht1,
    leftBoundaryEdge_perimeter F ht ht1, rightBoundaryEdge_perimeter F ht ht1,
    boundaryEdges_distinct F (ha F.horizontalCoord)
      (ha F.remainingCoord) ht ht1⟩

theorem alternate_perimeter_edge {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) (e : LayerEdge a s) :
    ∃ f : LayerEdge a s, PerimeterEdge f ∧ ¬sameEdge e f := by
  obtain ⟨u, v, hu, hv, huv⟩ := two_distinct_perimeter_edges ha hs hsc
  by_cases heu : sameEdge e u
  · refine ⟨v, hv, ?_⟩
    intro hev
    exact huv (sameEdge_trans (sameEdge_symm heu) hev)
  · exact ⟨u, hu, heu⟩

/-- The two perimeter ports selected at one proper rank. -/
structure RankPorts (a : Fin 3 → ℕ) (s : ℕ) where
  lower : LayerEdge a s
  upper : LayerEdge a s
  lower_perimeter : PerimeterEdge lower
  upper_perimeter : PerimeterEdge upper
  distinct : ¬sameEdge lower upper

theorem rankPorts_nonempty {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) :
    Nonempty (RankPorts a s) := by
  obtain ⟨e, f, he, hf, hef⟩ := two_distinct_perimeter_edges ha hs hsc
  exact ⟨⟨e, f, he, hf, hef⟩⟩

/-- Successor choices retain the compatibility certificate used to create
the new lower port. -/
def CompatibleSuccessor {a : Fin 3 → ℕ} {s : ℕ} (p : RankPorts a s) :=
  {q : RankPorts a (s + 1) // EdgeCompatible p.upper q.lower}

theorem compatibleSuccessor_nonempty {a : Fin 3 → ℕ}
    (ha : ∀ i, 0 < a i) {s : ℕ} (hs : 0 < s)
    (hnext : s + 1 < capacity a) (p : RankPorts a s) :
    Nonempty (CompatibleSuccessor p) := by
  have hbound : s ≤ capacity a - 2 := by omega
  obtain ⟨lower, hlower, hcompat⟩ :=
    perimeterEdge_continuation ha hbound p.upper p.upper_perimeter
  obtain ⟨upper, hupper, hne⟩ :=
    alternate_perimeter_edge ha (by omega) hnext lower
  exact ⟨⟨⟨lower, upper, hlower, hupper, hne⟩, hcompat⟩⟩

noncomputable def nextRankPorts {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hnext : s + 1 < capacity a)
    (p : RankPorts a s) : RankPorts a (s + 1) :=
  (Classical.choice (compatibleSuccessor_nonempty ha hs hnext p)).val

theorem nextRankPorts_compatible {a : Fin 3 → ℕ}
    (ha : ∀ i, 0 < a i) {s : ℕ} (hs : 0 < s)
    (hnext : s + 1 < capacity a) (p : RankPorts a s) :
    EdgeCompatible p.upper (nextRankPorts ha hs hnext p).lower :=
  (Classical.choice (compatibleSuccessor_nonempty ha hs hnext p)).property

/-- Recursive perimeter-port thread from rank one through the top proper
rank. -/
noncomputable def rankPorts {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i) :
    ∀ (s : ℕ), 0 < s → s < capacity a → RankPorts a s
  | 0, hs, _ => (Nat.lt_asymm hs hs).elim
  | 1, hs, hsc => Classical.choice (rankPorts_nonempty ha hs hsc)
  | Nat.succ (Nat.succ s), _, hsc =>
      nextRankPorts ha (by omega) hsc
        (rankPorts ha (Nat.succ s) (by omega) (by omega))

theorem rankPorts_compatible {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    (s : ProperRank a) (hnext : s.1 + 1 < capacity a) :
    EdgeCompatible (rankPorts ha s.1 s.2.1 s.2.2).upper
      (rankPorts ha (s.1 + 1) (Nat.zero_lt_succ s.1) hnext).lower := by
  rcases s with ⟨_ | s, hs, hsc⟩
  · omega
  · simpa [rankPorts] using
      nextRankPorts_compatible ha (s := Nat.succ s) (by omega) hnext
        (rankPorts ha (Nat.succ s) (by omega) hsc)

/-- Rank-one arithmetic in three coordinates: every layer vertex covers the
zero vector. -/
theorem lessDot_zero_of_sum_one (x : Fin 3 → ℕ) (hx : ∑ i, x i = 1) :
    LessDot (fun _ => 0) x := by
  rw [Fin.sum_univ_three] at hx
  by_cases h0 : x 0 = 1
  · refine ⟨0, by simpa using h0, ?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp
      omega
    · simp
      omega
  · by_cases h1 : x 1 = 1
    · refine ⟨1, by simpa using h1, ?_⟩
      intro j hj
      fin_cases j
      · simp
        omega
      · exact (hj rfl).elim
      · simp
        omega
    · refine ⟨2, by simp; omega, ?_⟩
      intro j hj
      fin_cases j
      · simp
        omega
      · simp
        omega
      · exact (hj rfl).elim

theorem rankOneEdge_covers_zero {a : Fin 3 → ℕ} (e : LayerEdge a 1) :
    BothCoverZero e := by
  have hl := (mem_layerVertices_iff.mp e.left_mem).2
  have hr := (mem_layerVertices_iff.mp e.right_mem).2
  exact ⟨lessDot_zero_of_sum_one e.left hl,
    lessDot_zero_of_sum_one e.right hr⟩

/-- Corank-one arithmetic in three coordinates: every layer vertex is
covered by the capacity vector. -/
theorem lessDot_capacity_of_sum_pred {a x : Fin 3 → ℕ}
    (ha : ∀ i, 0 < a i) (hxle : ∀ i, x i ≤ a i)
    (hxsum : ∑ i, x i = capacity a - 1) : LessDot x a := by
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hx0 := hxle 0
  have hx1 := hxle 1
  have hx2 := hxle 2
  have hsum : x 0 + x 1 + x 2 + 1 = a 0 + a 1 + a 2 := by
    simp only [capacity, Fin.sum_univ_three] at hxsum
    omega
  by_cases h0 : x 0 = a 0
  · by_cases h1 : x 1 = a 1
    · refine ⟨2, by omega, ?_⟩
      intro j hj
      fin_cases j
      · simpa using h0.symm
      · simpa using h1.symm
      · exact (hj rfl).elim
    · refine ⟨1, by omega, ?_⟩
      intro j hj
      fin_cases j
      · simpa using h0.symm
      · exact (hj rfl).elim
      · simp
        omega
  · refine ⟨0, by omega, ?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp
      omega
    · simp
      omega

theorem topEdge_covered_by_capacity {a : Fin 3 → ℕ}
    (ha : ∀ i, 0 < a i) (e : LayerEdge a (capacity a - 1)) :
    BothCoveredByCapacity e := by
  have hl := mem_layerVertices_iff.mp e.left_mem
  have hr := mem_layerVertices_iff.mp e.right_mem
  exact ⟨lessDot_capacity_of_sum_pred ha hl.1 hl.2,
    lessDot_capacity_of_sum_pred ha hr.1 hr.2⟩

/-- A selected T2 cycle through a fixed pair of rank ports. -/
def RankCycleData {a : Fin 3 → ℕ} {s : ℕ} (p : RankPorts a s) :=
  {cyc : List (Fin 3 → ℕ) //
    IsHamiltonCycle (Gamma a s) cyc ∧ EdgeOnCycle p.lower cyc ∧
      EdgeOnCycle p.upper cyc}

theorem rankCycleData_nonempty {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) (p : RankPorts a s) :
    Nonempty (RankCycleData p) := by
  obtain ⟨cyc, hcyc, hlower, hupper⟩ :=
    t2Statement a ha s hs hsc p.lower p.upper p.lower_perimeter
      p.upper_perimeter p.distinct
  exact ⟨⟨cyc, hcyc, hlower, hupper⟩⟩

noncomputable def rankCycle {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) (p : RankPorts a s) :
    List (Fin 3 → ℕ) :=
  (Classical.choice (rankCycleData_nonempty ha hs hsc p)).val

theorem rankCycle_spec {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    {s : ℕ} (hs : 0 < s) (hsc : s < capacity a) (p : RankPorts a s) :
    IsHamiltonCycle (Gamma a s) (rankCycle ha hs hsc p) ∧
      EdgeOnCycle p.lower (rankCycle ha hs hsc p) ∧
      EdgeOnCycle p.upper (rankCycle ha hs hsc p) :=
  (Classical.choice (rankCycleData_nonempty ha hs hsc p)).property

/-- **TRIPLE TOWER.**  The recursive T1 port thread and T2-selected cycles,
with the two rank-one endpoint calculations, form a cycle tower for every
positive three-coordinate capacity vector. -/
theorem tripleTower : TripleTowerStatement := by
  intro a ha
  have hC : 1 < capacity a := by
    rw [capacity, Fin.sum_univ_three]
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    omega
  let ports : (s : ProperRank a) → RankPorts a s.1 :=
    fun s => rankPorts ha s.1 s.2.1 s.2.2
  let cycles : (s : ProperRank a) → List (Fin 3 → ℕ) :=
    fun s => rankCycle ha s.2.1 s.2.2 (ports s)
  refine ⟨{
    positive := ha
    capacity_nontrivial := hC
    cycle := cycles
    cycle_hamilton := ?_
    lowerPort := fun s => (ports s).lower
    upperPort := fun s => (ports s).upper
    lower_on_cycle := ?_
    upper_on_cycle := ?_
    ports_distinct := ?_
    compatible := ?_
    bottom_singleton := ?_
    top_singleton := ?_ }⟩
  · intro s
    exact (rankCycle_spec ha s.2.1 s.2.2 (ports s)).1
  · intro s
    exact (rankCycle_spec ha s.2.1 s.2.2 (ports s)).2.1
  · intro s
    exact (rankCycle_spec ha s.2.1 s.2.2 (ports s)).2.2
  · intro s
    exact (ports s).distinct
  · intro s hs
    exact rankPorts_compatible ha s hs
  · exact rankOneEdge_covers_zero _
  · exact topEdge_covered_by_capacity ha _

#print axioms rowFirst_lt_rowLast
#print axioms leftBoundaryEdge_perimeter
#print axioms rightBoundaryEdge_perimeter
#print axioms boundaryEdges_distinct
#print axioms two_distinct_perimeter_edges
#print axioms alternate_perimeter_edge
#print axioms rankPorts_compatible
#print axioms rankOneEdge_covers_zero
#print axioms topEdge_covered_by_capacity
#print axioms rankCycle_spec
#print axioms tripleTower

end Brualdi.RealizationGraph.CycleTheorem
