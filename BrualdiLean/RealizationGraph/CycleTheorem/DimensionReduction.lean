/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.CycleTheorem.FirstLift
import BrualdiLean.RealizationGraph.CycleTheorem.TripleTower

/-! # Iteration and deletion of zero coordinates: Theorem 1.1 from the cycle tower

(Theorem 4.4 of the cycle-theorem draft these modules were written against.) -/

set_option autoImplicit false
set_option linter.style.nativeDecide false

open scoped BigOperators

namespace Brualdi.RealizationGraph.CycleTheorem

/-- Both steps of the induction are the same lift.

The base case starts from the bare three-coordinate tower and the inductive step from
the buffered tower already built; `bufferedLift` takes a plain `CycleTower` either way,
so the two branches differ only in where their tower comes from. -/
theorem positive_bufferedTower (n : ℕ) (c : Fin (4 + n) → ℕ)
    (hc : ∀ i, 0 < c i) : Nonempty (BufferedCycleTower c 2) := by
  induction n with
  | zero =>
      let a : Fin 3 → ℕ := Fin.init c
      have ha : ∀ i, 0 < a i := fun i => hc i.castSucc
      let tw := Classical.choice (tripleTower a ha)
      have hA : 0 < c (Fin.last 3) := hc (Fin.last 3)
      have hlift := bufferedLift 3 a (c (Fin.last 3)) hA tw
      have hcapEq : appendCapacity a (c (Fin.last 3)) = c := by
        simpa [a, appendCapacity] using Fin.snoc_init_self c
      rw [hcapEq] at hlift
      exact hlift
  | succ n ih =>
      let a : Fin (4 + n) → ℕ := Fin.init c
      have ha : ∀ i, 0 < a i := fun i => hc i.castSucc
      let bt := Classical.choice (ih a ha)
      have hA : 0 < c (Fin.last (4 + n)) := hc (Fin.last (4 + n))
      have hlift :=
        bufferedLift (4 + n) a (c (Fin.last (4 + n))) hA bt.toCycleTower
      have hcapEq : appendCapacity a (c (Fin.last (4 + n))) = c := by
        simpa [a, appendCapacity] using Fin.snoc_init_self c
      rw [hcapEq] at hlift
      exact hlift

theorem positive_hasHamiltonCycle {d : ℕ} (hd : 3 ≤ d)
    (c : Fin d → ℕ) (hc : ∀ i, 0 < c i) {r : ℕ}
    (hr0 : 0 < r) (hrC : r < capacity c) : HasHamiltonCycle c r := by
  by_cases hd3 : d = 3
  · subst d
    let tw := Classical.choice (tripleTower c hc)
    exact ⟨tw.cycle ⟨r, hr0, hrC⟩, tw.cycle_hamilton ⟨r, hr0, hrC⟩⟩
  · have hd4 : 4 ≤ d := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd4
    let bt := Classical.choice (positive_bufferedTower n c hc)
    exact ⟨bt.cycle ⟨r, hr0, hrC⟩, bt.cycle_hamilton ⟨r, hr0, hrC⟩⟩

noncomputable def reducedCapacity {d : ℕ} (c : Fin d → ℕ) :
    Fin (effectiveDimension c) → ℕ := fun j =>
  c ((positiveCoordinates c).equivFin.symm j).1

noncomputable def restrictPositive {d : ℕ} (c : Fin d → ℕ) (x : Fin d → ℕ) :
    Fin (effectiveDimension c) → ℕ := fun j =>
  x ((positiveCoordinates c).equivFin.symm j).1

noncomputable def extendPositive {d : ℕ} (c : Fin d → ℕ)
    (y : Fin (effectiveDimension c) → ℕ) : Fin d → ℕ := fun i =>
  if hi : i ∈ positiveCoordinates c then
    y ((positiveCoordinates c).equivFin ⟨i, hi⟩)
  else 0

theorem reducedCapacity_positive {d : ℕ} (c : Fin d → ℕ) :
    ∀ j, 0 < reducedCapacity c j := by
  intro j
  have hj := ((positiveCoordinates c).equivFin.symm j).2
  exact (Finset.mem_filter.mp hj).2

theorem capacity_reducedCapacity {d : ℕ} (c : Fin d → ℕ) :
    capacity (reducedCapacity c) = capacity c := by
  classical
  let S := positiveCoordinates c
  rw [capacity, capacity]
  calc
    (∑ j : Fin S.card, c (S.equivFin.symm j).1) =
        ∑ i : S, c i.1 := by
      exact Equiv.sum_comp S.equivFin.symm (fun i : S => c i.1)
    _ = ∑ i ∈ S, c i := by
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach S (fun i => c i)
    _ = ∑ i, c i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      have hnpos : ¬ 0 < c i := by
        intro hpos
        exact hi (by simpa [S, positiveCoordinates] using hpos)
      exact Nat.eq_zero_of_not_pos hnpos

theorem sum_restrictPositive {d : ℕ} (c : Fin d → ℕ)
    (x : Fin d → ℕ)
    (hx0 : ∀ i, i ∉ positiveCoordinates c → x i = 0) :
    (∑ j, restrictPositive c x j) = ∑ i, x i := by
  classical
  let S := positiveCoordinates c
  calc
    (∑ j : Fin S.card, x (S.equivFin.symm j).1) =
        ∑ i : S, x i.1 := by
      exact Equiv.sum_comp S.equivFin.symm (fun i : S => x i.1)
    _ = ∑ i ∈ S, x i := by
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach S (fun i => x i)
    _ = ∑ i, x i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      exact hx0 i hi

@[simp]
theorem restrictPositive_extendPositive {d : ℕ} (c : Fin d → ℕ)
    (y : Fin (effectiveDimension c) → ℕ) :
    restrictPositive c (extendPositive c y) = y := by
  funext j
  simp [restrictPositive, extendPositive]

theorem extendPositive_restrictPositive {d : ℕ} {c : Fin d → ℕ}
    {r : ℕ} (x : Fin d → ℕ) (hx : x ∈ layerVertices c r) :
    extendPositive c (restrictPositive c x) = x := by
  have hbound := (mem_layerVertices_iff.mp hx).1
  funext i
  by_cases hi : i ∈ positiveCoordinates c
  · simp [extendPositive, restrictPositive, hi]
  · have hci : c i = 0 := by
      have hnpos : ¬ 0 < c i := by
        simpa [positiveCoordinates] using hi
      exact Nat.eq_zero_of_not_pos hnpos
    have hxi : x i = 0 := Nat.eq_zero_of_le_zero (hci ▸ hbound i)
    simp [extendPositive, hi, hxi]

theorem restrictPositive_mem {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {x : Fin d → ℕ} (hx : x ∈ layerVertices c r) :
    restrictPositive c x ∈ layerVertices (reducedCapacity c) r := by
  have hxl := mem_layerVertices_iff.mp hx
  apply mem_layerVertices_iff.mpr
  constructor
  · intro j
    exact hxl.1 ((positiveCoordinates c).equivFin.symm j).1
  · rw [sum_restrictPositive]
    · exact hxl.2
    · intro i hi
      have hci : c i = 0 := by
        have hnpos : ¬ 0 < c i := by
          simpa [positiveCoordinates] using hi
        exact Nat.eq_zero_of_not_pos hnpos
      exact Nat.eq_zero_of_le_zero (hci ▸ hxl.1 i)

theorem extendPositive_mem {d : ℕ} {c : Fin d → ℕ} {r : ℕ}
    {y : Fin (effectiveDimension c) → ℕ}
    (hy : y ∈ layerVertices (reducedCapacity c) r) :
    extendPositive c y ∈ layerVertices c r := by
  have hyl := mem_layerVertices_iff.mp hy
  apply mem_layerVertices_iff.mpr
  constructor
  · intro i
    by_cases hi : i ∈ positiveCoordinates c
    · have hb := hyl.1 ((positiveCoordinates c).equivFin ⟨i, hi⟩)
      simpa [reducedCapacity, extendPositive, hi] using hb
    · simp [extendPositive, hi]
  · have hzero : ∀ i, i ∉ positiveCoordinates c →
        extendPositive c y i = 0 := by
      intro i hi
      simp [extendPositive, hi]
    have hsum := sum_restrictPositive c (extendPositive c y) hzero
    rw [restrictPositive_extendPositive] at hsum
    exact hsum.symm.trans hyl.2

theorem extendPositive_injective {d : ℕ} (c : Fin d → ℕ) :
    Function.Injective (extendPositive c) := by
  intro x y hxy
  have := congrArg (restrictPositive c) hxy
  simpa using this

theorem directedUnitTransfer_extendPositive {d : ℕ} {c : Fin d → ℕ}
    {x y : Fin (effectiveDimension c) → ℕ}
    (h : DirectedUnitTransfer x y) :
    DirectedUnitTransfer (extendPositive c x) (extendPositive c y) := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := h
  let ii : Fin d := ((positiveCoordinates c).equivFin.symm i).1
  let jj : Fin d := ((positiveCoordinates c).equivFin.symm j).1
  have hii : ii ∈ positiveCoordinates c :=
    ((positiveCoordinates c).equivFin.symm i).2
  have hjj : jj ∈ positiveCoordinates c :=
    ((positiveCoordinates c).equivFin.symm j).2
  have hiidx : (positiveCoordinates c).equivFin ⟨ii, hii⟩ = i := by
    exact (positiveCoordinates c).equivFin.apply_symm_apply i
  have hjidx : (positiveCoordinates c).equivFin ⟨jj, hjj⟩ = j := by
    exact (positiveCoordinates c).equivFin.apply_symm_apply j
  have hne : ii ≠ jj := by
    intro heq
    apply hij
    exact (positiveCoordinates c).equivFin.symm.injective (Subtype.ext heq)
  refine ⟨ii, jj, hne, ?_, ?_, ?_⟩
  · simpa [extendPositive, hii, hiidx] using hi
  · simpa [extendPositive, hjj, hjidx] using hj
  · intro k hki hkj
    by_cases hk : k ∈ positiveCoordinates c
    · let q := (positiveCoordinates c).equivFin ⟨k, hk⟩
      have hqi : q ≠ i := by
        intro heq
        apply hki
        have := congrArg Subtype.val
          ((positiveCoordinates c).equivFin.injective
            (heq.trans hiidx.symm))
        exact this
      have hqj : q ≠ j := by
        intro heq
        apply hkj
        have := congrArg Subtype.val
          ((positiveCoordinates c).equivFin.injective
            (heq.trans hjidx.symm))
        exact this
      simpa [extendPositive, hk, q] using hrest q hqi hqj
    · simp [extendPositive, hk]

theorem lift_reduced_hamiltonCycle {d : ℕ} (c : Fin d → ℕ) (r : ℕ)
    {cyc : List (Fin (effectiveDimension c) → ℕ)}
    (hcyc : IsHamiltonCycle (Gamma (reducedCapacity c) r) cyc) :
    IsHamiltonCycle (Gamma c r) (cyc.map (extendPositive c)) := by
  refine ⟨hcyc.1.map (extendPositive_injective c), ?_, ?_, ?_⟩
  · simpa using hcyc.2.1
  · intro x
    constructor
    · rw [List.mem_map]
      rintro ⟨y, hy, rfl⟩
      exact extendPositive_mem ((hcyc.2.2.1 y).mp hy)
    · intro hx
      let y := restrictPositive c x
      have hyMem : y ∈ (Gamma (reducedCapacity c) r).vertices :=
        restrictPositive_mem hx
      have hyCyc : y ∈ cyc := (hcyc.2.2.1 y).mpr hyMem
      rw [List.mem_map]
      exact ⟨y, hyCyc, extendPositive_restrictPositive x hx⟩
  · intro p hp
    rw [cyclePairs_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact directedUnitTransfer_extendPositive (hcyc.2.2.2 q hq)

/-- **Iteration and deletion of zero coordinates** (the cycle-tower supplement). -/
theorem dimensionReduction : DimensionReductionStatement := by
  intro _ d c r hpop
  have hcap := capacity_reducedCapacity c
  obtain ⟨cyc, hcyc⟩ := positive_hasHamiltonCycle hpop.1
    (reducedCapacity c) (reducedCapacity_positive c) hpop.2.1
    (by simpa [hcap] using hpop.2.2)
  exact ⟨cyc.map (extendPositive c), lift_reduced_hamiltonCycle c r hcyc⟩

/-- The final theorem is a one-line application of `dimensionReduction`. -/
theorem finalCycleTheorem : FinalCycleTheoremStatement :=
  dimensionReduction tripleTower

#print axioms dimensionReduction
#print axioms finalCycleTheorem

end Brualdi.RealizationGraph.CycleTheorem
