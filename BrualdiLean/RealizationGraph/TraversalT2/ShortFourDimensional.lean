/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.Boundary
import BrualdiLean.RealizationGraph.TraversalT2.ShortNormalized
import BrualdiLean.RealizationGraph.TraversalT2.ShortSymmetry
import Mathlib.Tactic

set_option autoImplicit false

/-!
# A short induction for four bins (the paper's Section 4)

This file states the inputs of the proof of Theorem 1.2 in Section 4 of the paper and proves
its capacity-one case.

An earlier proof (`fourDimensionalBoundaryInduction` with `FourDimensionalBoundaryAvoidanceStatement`,
which `theorem_1_2_all_dimensions` still follows) cuts along any coordinate that separates the
terminals. When the cut coordinate has capacity one, both halves have three bins, and that case
needs the three-bin characterization and three `native_decide` certificates.

The short route avoids that case.
* Cut along a separating coordinate of capacity at least two whenever one exists. Then at most
  one half has three bins, and that half needs only `ThreeBinTwoEndsStatement`: every vertex
  starts Hamilton paths to two different ends, by Lemma 3.1 (as in the proof of Lemma 4.2).
* If every separating coordinate has capacity one, the terminals differ by one unit moved between
  two unit coordinates, or the layer is the octahedron. That case is
  `FourDimensionalUnitDifferenceStatement`, proved below as `fourDimensionalUnitDifference`
  (Lemma 4.3 with four bins).

The three `def`s below are statements and assert nothing by themselves. `ShortAssembly.lean`
proves `ShortFourDimensionalAssemblyStatement`, and `ShortCycleBridge.lean` combines the pieces
into `corollary_1_3_short`, which uses no certificate.
-/

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- Case 3 of the short induction.  In a positive proper four-dimensional
layer, two distinct vertices that differ only on coordinates of capacity one
are the ends of a Hamilton path. -/
def FourDimensionalUnitDifferenceStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : Vertex,
      ∀ right : Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 4 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        (∀ k : Nat, k < layer.dimension →
          layer.coordinate left k ≠ layer.coordinate right k →
          layer.capacity k = 1) →
        layer.HasSpanningPath left right

/-- The only three-bin input of the short induction: in a positive proper
three-dimensional layer every vertex is the first vertex of Hamilton paths
with two different last vertices.  This is Knuth's remark for three columns
(TAOCP 4A, answer 7.2.1.3-63), and it follows from a Hamilton cycle by deleting
either cycle edge at the vertex. -/
def ThreeBinTwoEndsStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ start : Vertex,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      layer.IsVertex start →
      ∃ first : Vertex, ∃ second : Vertex,
        first ≠ second ∧ first ≠ start ∧ second ≠ start ∧
        layer.HasSpanningPath start first ∧
        layer.HasSpanningPath start second

/-- The short assembly: the two inputs above give four-dimensional
Hamilton-connectedness, with no planar characterization and no
boundary-avoidance certificate. -/
def ShortFourDimensionalAssemblyStatement : Prop :=
  ThreeBinTwoEndsStatement →
  FourDimensionalUnitDifferenceStatement →
  FourDimensionalFEASStatement

/-- The capacity-one terminal case, proved by the four-row construction. -/
theorem fourDimensionalUnitDifference : FourDimensionalUnitDifferenceStatement := by
  intro layer left right hpositive _hproper hdim hleft hright hne hunit
  obtain ⟨⟨i, hi⟩, hig⟩ := short_exists_greater layer left right hleft hright hne
  obtain ⟨⟨j, hj⟩, hjg⟩ := short_exists_greater layer right left hright hleft hne.symm
  simp only [Fin.val_mk] at hig hjg
  have hci : layer.capacity i = 1 := hunit i hi (by omega)
  have hcj : layer.capacity j = 1 := hunit j hj (by omega)
  have hli := layer.coordinate_le_capacity_of_isVertex left ⟨i, hi⟩ hleft
  have hri := layer.coordinate_le_capacity_of_isVertex right ⟨i, hi⟩ hright
  have hlj := layer.coordinate_le_capacity_of_isVertex left ⟨j, hj⟩ hleft
  have hrj := layer.coordinate_le_capacity_of_isVertex right ⟨j, hj⟩ hright
  simp only [Fin.val_mk] at hig hjg hli hri hlj hrj
  have hli1 : layer.coordinate left i = 1 := by omega
  have hri0 : layer.coordinate right i = 0 := by omega
  have hlj0 : layer.coordinate left j = 0 := by omega
  have hrj1 : layer.coordinate right j = 1 := by omega
  let fi : Fin 4 := ⟨i, by omega⟩
  let fj : Fin 4 := ⟨j, by omega⟩
  have hij : fi ≠ fj := by
    intro he
    have : i = j := congrArg Fin.val he
    subst j
    omega
  obtain ⟨e, he0, he1⟩ := short_permutation_first_two fi fj hij
  let a := layer.capacity (e 2)
  let b := layer.capacity (e 3)
  have ha : 0 < a := hpositive ⟨(e 2).val, by rw [hdim]; exact (e 2).isLt⟩
  have hb : 0 < b := hpositive ⟨(e 3).val, by rw [hdim]; exact (e 3).isLt⟩
  have hc : ∀ k : Fin 4, (shortLayer a b layer.rank).capacity k = layer.capacity (e k) := by
    intro k
    fin_cases k
    · simpa [shortLayer, capacity, he0, fi] using hci.symm
    · simpa [shortLayer, capacity, he1, fj] using hcj.symm
    · rfl
    · rfl
  let iso := shortPermutationIso e layer (shortLayer a b layer.rank) hdim rfl hc rfl
  let y := layer.coordinate left (e 2)
  let z := layer.coordinate left (e 3)
  let p := layer.coordinate right (e 2)
  let q := layer.coordinate right (e 3)
  have hlmap : shortPermuteWord e left = [1, 0, y, z] := by
    simp only [shortPermuteWord, List.ofFn_succ, List.ofFn_zero]
    change [layer.coordinate left (e 0), layer.coordinate left (e 1), y, z] = _
    simpa [he0, he1, fi, fj, hli1, hlj0]
  have hrmap : shortPermuteWord e right = [0, 1, p, q] := by
    simp only [shortPermuteWord, List.ofFn_succ, List.ofFn_zero]
    change [layer.coordinate right (e 0), layer.coordinate right (e 1), p, q] = _
    simpa [he0, he1, fi, fj, hri0, hrj1]
  have hv : (shortLayer a b layer.rank).IsVertex [1, 0, y, z] := by
    simpa only [iso, shortPermutationIso, hlmap] using iso.map_vertex left hleft
  have hw : (shortLayer a b layer.rank).IsVertex [0, 1, p, q] := by
    simpa only [iso, shortPermutationIso, hrmap] using iso.map_vertex right hright
  have hp := short_normalized_unit_difference a b layer.rank y z p q ha hb hv hw
    (fun h => hunit (e 2) (by rw [hdim]; exact (e 2).isLt) h)
    (fun h => hunit (e 3) (by rw [hdim]; exact (e 3).isLt) h)
  have hp' : (shortLayer a b layer.rank).HasSpanningPath (iso.map left) (iso.map right) := by
    simpa only [iso, shortPermutationIso, hlmap, hrmap] using hp
  have result := iso.symm.hasSpanningPath _ _ hp'
  simpa only [LayerGraphIso.symm, iso.left_inv left hleft, iso.left_inv right hright] using result

/-- A concrete instance satisfies every hypothesis of the unit-difference statement. -/
theorem fourDimensionalUnitDifference_inhabited :
    ∃ (layer : BoundedCompositionLayer) (left right : Vertex),
      layer.PositiveCapacities ∧ layer.ProperRank ∧ layer.dimension = 4 ∧
      layer.IsVertex left ∧ layer.IsVertex right ∧ left ≠ right ∧
      (∀ k : Nat, k < layer.dimension →
        layer.coordinate left k ≠ layer.coordinate right k → layer.capacity k = 1) := by
  refine ⟨⟨[1, 1, 2, 2], 3⟩, [1, 0, 1, 1], [0, 1, 1, 1], ?_,
    by unfold ProperRank; decide, rfl, by unfold IsVertex; decide,
    by unfold IsVertex; decide, by decide, ?_⟩
  · intro k
    fin_cases k <;> decide
  · intro k hk hne
    change k < 4 at hk
    interval_cases k <;> simp [coordinate, capacity] at *

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
