/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.CorridorNecessity
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorNecessity

/-! # Traversal T2: complete BadStar obstruction necessity -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- The corridor and eighteen small-factor certificates together prove the
complete frozen BadStar obstruction direction. -/
theorem badStarNecessity : BadStarNecessityStatement := by
  intro layer left right hpositive hproper hdimension hne hbad
  rcases hbad with hcorridor | hsmall
  · exact corridorNecessity layer left right hpositive hproper hdimension hne hcorridor
  · exact smallFactorNecessity layer left right hpositive hproper hdimension hne hsmall

end BrualdiInterchange.TraversalT2
