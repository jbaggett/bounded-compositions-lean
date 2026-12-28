-- Axiom gate for the paper-numbered results of Paper-compositions.
-- THIRTEEN declarations: in PaperNumbering.lean, Theorems 1.1 to 1.5 (two declarations for
-- Theorem 1.2), Lemma 3.2 and Corollary 3.3; in ShortSectionSeven.lean, theorem_1_2_and_1_3,
-- Corollaries 7.1, 7.2 and 7.7 and Theorem 7.3.
-- The gate: every declaration carries exactly the three foundational axioms
-- (propext, Classical.choice, Quot.sound).
-- No `open`; fully qualified names. Run from the repository root:
--   lake env lean compute/gate_paper_numbering.lean
-- Strip the file:line:col prefix before comparing: sed -E 's/^[^ ]*\.lean:[0-9]+:[0-9]+: //'
import BrualdiLean.RealizationGraph.TraversalT2.PaperNumbering
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_1
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_2
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_2_hamiltonConnected
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_3
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_4
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_5
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.lemma_3_2
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.corollary_3_3
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_1_2_and_1_3
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.corollary_7_1
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.corollary_7_2
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.theorem_7_3
#print axioms BrualdiInterchange.TraversalT2.BoundedCompositionLayer.corollary_7_7
