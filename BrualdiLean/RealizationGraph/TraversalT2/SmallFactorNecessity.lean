/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorCertificates

/-! # Traversal T2: necessity of the eighteen small-factor obstructions -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- The shear information needed by a literal orientation. -/
def LiteralShearSupport (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (literal : BadStarLiteralRow) : Prop :=
  match literal.orientation with
  | .original => HasPositionShear layer view .stable
  | .reversed => HasPositionShear layer view .descending
  | .palindromic =>
      HasPositionShear layer view .stable ∨
        HasPositionShear layer view .descending

/-- Every row in the frozen literal table determines the shear asserted by
its orientation. -/
theorem literalShearSupport_of_mem
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (hprofile : layer.rowProfile view = literal.profile) :
    LiteralShearSupport layer view literal := by
  simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil, or_false] at hliteral
  rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals dsimp [LiteralShearSupport] at hprofile ⊢
  all_goals first
    | exact layer.hasPositionShear_of_profile_three_equal view 3 (by norm_num) hprofile
    | refine layer.hasPositionShear_stable_of_profile_drop view _ hprofile ?_
      intro offset hindex
      norm_num at hindex
      have hoffset : offset < 4 := by omega
      interval_cases offset <;> norm_num at hindex <;> norm_num
    | refine layer.hasPositionShear_descending_of_profile_rise view _ hprofile ?_
      intro offset hindex
      norm_num at hindex
      have hoffset : offset < 4 := by omega
      interval_cases offset <;> norm_num at hindex <;> norm_num

private theorem eq_false_of_not_eq_true (value : Bool)
    (hvalue : (!value) = true) : value = false := by
  cases value <;> simp_all

private theorem false_of_concrete_spanning_order
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (literal : BadStarLiteralRow) (shear : PositionShear)
    (left right : BoundedCompositionLayer.Vertex)
    (expectedLeft expectedRight : RowPosition)
    (order : List BoundedCompositionLayer.Vertex)
    (hdimension : layer.dimension = 3)
    (hprofile : layer.rowProfile view = literal.profile)
    (hshear : HasPositionShear layer view shear)
    (hleft : layer.rowPosition view left = expectedLeft)
    (hright : layer.rowPosition view right = expectedRight)
    (hchecked : hasPositionSpanningPathB literal.profile shear
      expectedLeft expectedRight = false)
    (horder : layer.SpanningPathOrder left right order) : False := by
  have hpositionOrder :
      PositionSpanningPathOrder literal.profile shear expectedLeft expectedRight
        (order.map (layer.rowPosition view)) := by
    simpa only [hprofile, hleft, hright] using
      positionSpanningPathOrder_map layer view shear left right order
        hdimension hshear horder
  have hfound := hasPositionSpanningPathB_eq_true_of_order
    literal.profile shear expectedLeft expectedRight
    (order.map (layer.rowPosition view)) (profileVertices_nodup literal.profile)
    hpositionOrder
  rw [hchecked] at hfound
  contradiction

/-- Necessity of every small-factor row in the frozen eighteen-row table. -/
theorem smallFactorNecessity : SmallFactorNecessityStatement := by
  intro layer left right _hpositive _hproper hdimension _hne hsmall hpath
  obtain ⟨order, horder⟩ := hpath
  rcases hsmall with ⟨_, _, _, _, _, view, _, literal, hliteral,
    hprofile, hpositions⟩
  have hshearSupport := literalShearSupport_of_mem
    layer view literal hliteral hprofile
  have hchecked := badStarLiteralObstructedB_eq_true_of_mem literal hliteral
  cases horientation : literal.orientation with
  | original =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      simp only [badStarLiteralObstructedB, horientation, Bool.and_eq_true] at hchecked
      rcases hpositions with hpositions | hpositions
      · exact false_of_concrete_spanning_order layer view literal .stable
          left right literal.first literal.second order hdimension hprofile hshearSupport
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.1) horder
      · exact false_of_concrete_spanning_order layer view literal .stable
          left right literal.second literal.first order hdimension hprofile hshearSupport
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.2) horder
  | reversed =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      simp only [badStarLiteralObstructedB, horientation, Bool.and_eq_true] at hchecked
      rcases hpositions with hpositions | hpositions
      · exact false_of_concrete_spanning_order layer view literal .descending
          left right literal.first literal.second order hdimension hprofile hshearSupport
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.1) horder
      · exact false_of_concrete_spanning_order layer view literal .descending
          left right literal.second literal.first order hdimension hprofile hshearSupport
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.2) horder
  | palindromic =>
      simp only [LiteralShearSupport, horientation] at hshearSupport
      simp only [badStarLiteralObstructedB, horientation, Bool.and_eq_true] at hchecked
      rcases hshearSupport with hshear | hshear <;>
        rcases hpositions with hpositions | hpositions
      · exact false_of_concrete_spanning_order layer view literal .stable
          left right literal.first literal.second order hdimension hprofile hshear
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.1.1.1) horder
      · exact false_of_concrete_spanning_order layer view literal .stable
          left right literal.second literal.first order hdimension hprofile hshear
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.1.1.2) horder
      · exact false_of_concrete_spanning_order layer view literal .descending
          left right literal.first literal.second order hdimension hprofile hshear
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.1.2) horder
      · exact false_of_concrete_spanning_order layer view literal .descending
          left right literal.second literal.first order hdimension hprofile hshear
          hpositions.1 hpositions.2
          (eq_false_of_not_eq_true _ hchecked.2) horder

end BrualdiInterchange.TraversalT2
