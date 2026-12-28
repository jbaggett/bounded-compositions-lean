# Hamilton paths with prescribed ends and Hamilton cycles in bounded-composition graphs: Lean 4 formalization

This repository accompanies the paper of the same title by Jeffrey Baggett. It contains the Lean 4
formalization of the paper's results, the axiom checks, and a note with a second, explicit proof of
Theorem 1.1.

**Status: private working copy for Draft v6 of the paper (2026-12-27).** It is not yet tied to a
posted version. When the paper is posted, this repository will be tagged and its address given in
the paper.

The graph `Γ(a, s)` has as vertices the ways of placing `s` balls in `d` bins of capacities
`a_1, ..., a_d`. Two placements are adjacent when they differ by moving one ball from one bin to
another.

## Where the results are

The numbered results are stated in the paper's words in
`BrualdiLean/RealizationGraph/TraversalT2/PaperNumbering.lean` (Sections 1, 3 and 4) and
`ShortSectionSeven.lean` (Section 7), in the namespace
`BrualdiInterchange.TraversalT2.BoundedCompositionLayer`.

| in the paper | in Lean |
|---|---|
| Theorem 1.1 (Hamilton cycles; the conjecture of Ruskey and Savage) | `theorem_1_1` |
| Theorem 1.2 (paths of every length, four or more bins) | `theorem_1_2`, `theorem_1_2_hamiltonConnected` |
| Theorem 1.3 (Hamilton paths with prescribed ends, three bins) | `theorem_1_3` |
| Theorem 1.4 (cycles of every length through every vertex) | `theorem_1_4` |
| Theorem 1.5 (no gaps in path lengths) | `theorem_1_5` |
| Lemma 3.2, Corollary 3.3 | `lemma_3_2`, `corollary_3_3` |
| Corollaries 7.1, 7.2, 7.7, Theorem 7.3 | `corollary_7_1`, `corollary_7_2`, `corollary_7_7`, `theorem_7_3` |
| Corollary 7.11 | `edge_cycles` |
| Lemmas 6.1 and 6.2 as printed | `SectionSix.lemma_6_1`, `SectionSix.lemma_6_2_lower`, `SectionSix.lemma_6_2_upper` (`ShortSectionSix.lean`) |
| Definition 2.5 agrees with the formal definition of exceptional pairs | `SectionSix.exceptional_agreement`, `SectionSix.blocked_agreement` |
| Theorem 1.1 by the explicit construction of `docs/SUPPLEMENT_CYCLE_TOWER.md` | `Brualdi.RealizationGraph.CycleTheorem.finalCycleTheorem`, `theorem_1_1_tower` |

**`FORMAL_VERIFICATION.md` says how each formal statement and proof relates to the printed one,
and lists every difference we know of.** Corollaries 6.6, 7.5 and 7.6, Proposition 7.12, and the
parts of Corollary 7.4 that concern 3-connectedness and the minimum degree are not formalized.

## What is assumed

Every result above uses only Lean's three foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry`, no cited axiom, and no `native_decide`. The recorded traces are in
`results/`.

The repository also contains modules of earlier formal proofs of some results, kept for comparison
(for example `PeelRoute/`). Five of them use `native_decide` (18 uses in all). No result in the table
above depends on them.

## Checking it

```bash
lake exe cache get        # fetch Mathlib's compiled files; lake build does not do this
ulimit -v 67108864        # 64 GiB of address space; see below
LEAN_NUM_THREADS=6 lake build
for g in paper_numbering section6 tower; do
  lake env lean compute/gate_$g.lean | sed -E 's/^[^ ]*\.lean:[0-9]+:[0-9]+: //' > /tmp/axioms_$g.txt
  cmp /tmp/axioms_$g.txt results/axioms_$g.txt && echo "$g: identical"
done
```

The build must end with exit code 0, and each of the three comparisons must print `identical`. A
build from clean took about 40 minutes on a 48-core machine, with one process reaching 19 GB.
`ulimit -v` limits address space, not memory. If a build stops with "failed to create thread" or
"out of memory", raise that limit; do not lower the number of threads.

## Contents

* `BrualdiLean/`: the Lean development (142 modules), built against Mathlib v4.31.0.
* `compute/gate_*.lean`, `results/axioms_*.txt`: the three axiom checks and their recorded output.
* `FORMAL_VERIFICATION.md`: printed and formal statements, side by side.
* `docs/SUPPLEMENT_CYCLE_TOWER.md` (and `.pdf`): a second proof of Theorem 1.1 by an explicit
  construction, not needed for the paper.
* `AI_USAGE.md`: the AI models used, and when.

To be added before posting: the programs of the paper's Section 8.

## License

Apache License 2.0; see `LICENSE`.
