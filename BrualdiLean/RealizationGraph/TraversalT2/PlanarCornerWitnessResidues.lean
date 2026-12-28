/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarChart
import Mathlib.Tactic

/-! # Traversal T2: finite E22 and E211 witness residues

These are the finite `SmallFactorStar` checks left after the parametric
PlanarChart arithmetic has put the proper-side witness pairs in normal form.
Every check goes through the decidable `smallFactorStarB` reflection.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The complete eight-case E22 upper-side residue from equations (2.7) and
(3.3)--(3.4). -/
theorem e22_upper_smallFactorStar_residue
    (b z : Nat) (hbLower : 1 ≤ b) (hbUpper : b ≤ 4)
    (hzLower : b - 2 ≤ z) (hzUpper : z ≤ min 2 b) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, 2, b], rank := 1 + z }
    let lambda := 2 + z - b
    let interface : Vertex :=
      if 0 < lambda then [0, lambda - 1, 2 + z - lambda]
      else [0, 0, 1 + z]
    ¬ upper.SmallFactorStar interface [1, 0, z] := by
  rw [← smallFactorStarB_eq_false_iff]
  have hzTwo : z ≤ 2 := le_trans hzUpper (min_le_left 2 b)
  interval_cases b <;> interval_cases z <;> decide

/-- The genuine four-pair mixed E211 finite residue from equation (3.8). -/
theorem e211_lh_upper_smallFactorStar_residue
    (b₁ b₂ : Nat)
    (hpair : (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 4 ∧ b₂ = 4) ∨
      (b₁ = 4 ∧ b₂ = 5) ∨ (b₁ = 5 ∧ b₂ = 4)) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, b₁, b₂], rank := b₂ }
    let kappa := b₂ + 1 - b₁
    let interface : Vertex :=
      if b₁ = 2 then [0, b₁, kappa - 1]
      else [0, b₁ - 1, kappa]
    ¬ upper.SmallFactorStar interface [1, 0, b₂ - 1] := by
  rcases hpair with h | h | h | h <;> rcases h with ⟨rfl, rfl⟩
  all_goals rw [← smallFactorStarB_eq_false_iff]
  all_goals decide

/-- The `(b₁,b₂)=(1,1)` surviving E211-LL upper pair. -/
theorem e211_ll_upper_smallFactorStar_11 :
    ¬ BoundedCompositionLayer.SmallFactorStar
      ({ capacities := [1, 1, 1], rank := 1 } : BoundedCompositionLayer)
      [0, 0, 1] [1, 0, 0] := by
  rw [← smallFactorStarB_eq_false_iff]
  decide

/-- The `(b₁,b₂)=(1,2)` surviving E211-LL upper pair. -/
theorem e211_ll_upper_smallFactorStar_12 :
    ¬ BoundedCompositionLayer.SmallFactorStar
      ({ capacities := [1, 1, 2], rank := 1 } : BoundedCompositionLayer)
      [0, 0, 1] [1, 0, 0] := by
  rw [← smallFactorStarB_eq_false_iff]
  decide

/-- The `(b₁,b₂)=(2,1)` surviving E211-LL upper pair. -/
theorem e211_ll_upper_smallFactorStar_21 :
    ¬ BoundedCompositionLayer.SmallFactorStar
      ({ capacities := [1, 2, 1], rank := 1 } : BoundedCompositionLayer)
      [0, 1, 0] [1, 0, 0] := by
  rw [← smallFactorStarB_eq_false_iff]
  decide

/-- The missing E211-LL `(2,2)` case is the rank-two `triangle_6` record. -/
theorem e211_triangle_rank_two_smallFactorStar :
    BoundedCompositionLayer.SmallFactorStar
      ({ capacities := [2, 2, 2], rank := 2 } : BoundedCompositionLayer)
      [0, 1, 1] [2, 0, 0] := by
  rw [← smallFactorStarB_eq_true_iff]
  decide

/-- The double-upper E211 `(2,2)` case is the complementary rank-four
`triangle_6` record. -/
theorem e211_triangle_rank_four_smallFactorStar :
    BoundedCompositionLayer.SmallFactorStar
      ({ capacities := [2, 2, 2], rank := 4 } : BoundedCompositionLayer)
      [0, 2, 2] [2, 1, 1] := by
  rw [← smallFactorStarB_eq_true_iff]
  decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
