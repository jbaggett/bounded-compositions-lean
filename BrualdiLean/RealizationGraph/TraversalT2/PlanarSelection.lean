/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinSelection

/-! # Traversal T2: conditional planar selection

This module glues the completed corner and wide branches.  The residual thin
branch is an explicit hypothesis and is consumed, not proved here.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The remaining S4+ obligation, stated on the exact complement of the
shared proper-wide boundary. -/
def PlanarThinSelectionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left right : Vertex,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      layer.IsVertex left →
      layer.IsVertex right →
      left ≠ right →
      ¬ layer.BadStar left right →
      layer.ThinSelectionCase left right →
      layer.SelectedCutWitness left right

/-- The fully proved thin-selection plumbing, conditional only on the exact
all-order proper-rail selector isolated in `PlanarThinSelection`. -/
theorem selection_thin_of_thinProperRailSelection
    (hrail : ThinProperRailSelectionStatement) :
    PlanarThinSelectionStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
    hthin
  exact thinSelectedCutWitness_of_thinProperRailSelection hrail layer left right
    hpositive hproper hdimension hleft hright hne hbad hthin

/-- Master planar selection, conditional only on the explicit residual
`selection_thin` hypothesis. -/
theorem planarSelection_of_thinSelection
    (selection_thin : PlanarThinSelectionStatement) :
    PlanarSelectionStatement := by
  classical
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
  by_cases hboth : layer.HasBothProperCut
  · by_cases hwide : layer.WideSelectionCase left right
    · exact selection_wide layer left right hpositive hproper hdimension
        hleft hright hne hbad hwide
    · exact selection_thin layer left right hpositive hproper hdimension
        hleft hright hne hbad ⟨hboth, hwide⟩
  · exact selection_corner layer left right hpositive hproper hdimension
      hleft hright hne hbad hboth

/-- The master selector with its residual hypothesis stated at the exact
proper-rail boundary rather than at the full thin-selection conclusion. -/
theorem planarSelection_of_thinProperRailSelection
    (hrail : ThinProperRailSelectionStatement) :
    PlanarSelectionStatement :=
  planarSelection_of_thinSelection
    (selection_thin_of_thinProperRailSelection hrail)

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
