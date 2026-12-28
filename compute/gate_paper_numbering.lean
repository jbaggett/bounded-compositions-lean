-- Pinned axiom generator for the paper-numbered results of Paper-compositions, 2026-12-27 (b).
-- THIRTEEN declarations: the six main theorems, Lemma 3.2 and Corollary 3.3 of PaperNumbering.lean,
-- and the five Section 7 results of ShortSectionSeven.lean (Draft v6, after the short three-bin
-- proof replaced Sections 3 and 6).
-- The gate: every declaration carries exactly the three foundational axioms
-- (propext, Classical.choice, Quot.sound).
-- Replaces the generator of 2026-12-27 (the first), whose theorem_1_3 carried the certificate of
-- Lemma 6.7.
-- No `open`; fully qualified names. Run from lean/:
--   lake env lean ../results/2026-12-27b_compositions_paper_numbering_axiom_generator.lean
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
