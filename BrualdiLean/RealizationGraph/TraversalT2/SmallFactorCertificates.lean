/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.SmallFactorSearch

/-! # Traversal T2: finite certificates for the eighteen literal rows -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- Boolean form of the finite obstruction asserted by a literal row.  The
palindromic parallelogram is checked in both possible normalized shears. -/
def badStarLiteralObstructedB (literal : BadStarLiteralRow) : Bool :=
  match literal.orientation with
  | .original =>
      !hasPositionSpanningPathB literal.profile .stable
          literal.first literal.second &&
        !hasPositionSpanningPathB literal.profile .stable
          literal.second literal.first
  | .reversed =>
      !hasPositionSpanningPathB literal.profile .descending
          literal.first literal.second &&
        !hasPositionSpanningPathB literal.profile .descending
          literal.second literal.first
  | .palindromic =>
      !hasPositionSpanningPathB literal.profile .stable
          literal.first literal.second &&
        !hasPositionSpanningPathB literal.profile .stable
          literal.second literal.first &&
        !hasPositionSpanningPathB literal.profile .descending
          literal.first literal.second &&
        !hasPositionSpanningPathB literal.profile .descending
          literal.second literal.first

/-- Kernel-checked finite certificate for every row of the frozen table. -/
theorem badStarLiteralObstructedB_eq_true_of_mem
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows) :
    badStarLiteralObstructedB literal = true := by
  have hall : badStarLiteralRows.all badStarLiteralObstructedB = true := by
    decide
  exact List.all_eq_true.mp hall literal hliteral

end BrualdiInterchange.TraversalT2
