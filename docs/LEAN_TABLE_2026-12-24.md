> **About this copy.** This is a verbatim copy of a document of the research repository (not public),
> dated 2026-12-24, which compares printed proofs with the Lean step by step. It is cited from
> `FORMAL_VERIFICATION.md`, Part 4. Theorem B is the paper's Theorem 1.2 (Section 4) and Theorem C its
> Theorem 1.5 (Section 7.3); their Lean is `BrualdiLean/Panconnected/` in this repository. Theorem T
> (contingency tables) belongs to another paper, and its Lean (`ContingencyCycles/`) is not included
> here. Paths such as `lean/...`, `tables/...` and `panconnected/...` are relative to the research
> repository, and the gate script it names is not part of this repository; this repository's own
> checks are described in `README.md`.

# Theorems T, B and C: the printed proofs and the Lean, statement by statement

* **Theorem T** (`tables/PROOF.md`): cycles of every length through every contingency table. Lean: `lean/BrualdiLean/ContingencyCycles/`.
* **Theorem B** (`panconnected/PROOF.md`): paths of every length in bounded-composition graphs with four or more bins. Lean: `lean/BrualdiLean/Panconnected/`.
* **Theorem C** (`panconnected/THREE_BINS.md`): three bins, every length between the shortest and the longest path. Lean: the same folder, files `Lattice`, `ShortCut`, `Shorten`, `ThreeBins`, `Cycles`. Added 2026-12-25.

Gate for all: `bash lean/scripts/gate_tables_and_paths.sh` (build, oleans on disk, no `sorry`, `axiom` or `native_decide` in these two folders, trace of 14 declarations
equal to `lean/scripts/expected_axioms_tables_and_paths.txt`). PASS on 2026-12-25. Jeff's preference (2026-12-22): print and Lean should follow the same
argument, and differences are stated here.

## What the Lean assumes

* **Theorems B and C: nothing** beyond Lean's three foundations. BC Lemma 3.1 (three bins) is proved in the library.
* **Theorem T: no cited axiom, 11 `native_decide` certificates, all inherited** from CT 1.1 (Hamilton-connectedness of contingency tables):
  `boundary_eight_small_rank_classification`, `boundary_finite_decision`, `boundary_small_active_partner_bound`, `directBoundedClippedSource_geometry_checked`,
  `directBoundedSourceCapacity_checked`, `directBoundedSourceClassification_checked`, `directBoundedSourceInterfaceWords_checked`,
  `directNoCompleteExtremeTwoRejections_checked`, `directSmallFactorDisplacement_checked`, `directZeroZeroLengthThreeWord_checked`, `valueFiveConcreteOutcome_checked`.
  A twelfth, `smallGraphsSweep_checked`, came from BC 1.4 for three bins until 2026-12-25. The two-row case now uses `vertexPancyclic_of_pathLengths`, which needs none.

## Theorem T

| Printed | Lean | Same argument? |
|---|---|---|
| Statement | `theorem_T` in `Main.lean`; `HasCycleThrough`, `LineWithTwo` in `Defs.lean` | the same; hypotheses are positive margins, equal totals, at least two rows and columns, $(m-1)(n-1)\ge2$, not all margins one |
| Corollary | `corollary_pancyclic`, `corollary_vertexPancyclic_iff` | yes |
| Two rows, BC 1.4 | `longCycles_of_two_rows` | yes; BC 1.4 itself is proved by the Corollary of `THREE_BINS.md`, not as in BC |
| (1), neighbors of a table of $H^-$ | `exists_upper_neighbor`, `exists_two_upper_neighbors` | yes |
| Lemma 1, $H^-$ has a Hamilton path | `cellPath` in `Lower.lean` | yes: rows peeled one value at a time, CT 3.1 for $m\ge4$, CT 3.6 for $3\times3$ |
| Lemma 1, twins | `adjacent_of_twins` | yes |
| Lemma 1, the cycle | `exists_cycle_of_window` in `Surgery.lean`; `hasCycleThrough_of_big_cell` | yes |
| Lemma 2 | `hasCycleThrough_of_unit_cell`; `exists_cycle_insert_pair`, `exists_cycle_of_blocks` | yes |
| Triangles | `hasCycleThrough_three_iff` | yes |
| Case (a), the class with seven tables | `longCycles_seven` | the Lean checks all 9 orders of the margins with explicit cycles, by kernel evaluation. The print uses symmetry and one cycle for each length |
| Cases (b), (c) | `longCyclesThroughAll` | yes |

## Theorem B

| Printed | Lean | Same argument? |
|---|---|---|
| Statement | `pathLengths_iff` in `Theorem.lean`; `transferDistance`, `HasPathOfLength` | the Lean states an equivalence: a path of length $k$ exists exactly when $\delta(u,v)\le k\le\lvert V\rvert-1$. The print says it in the sentence after the theorem |
| BC Lemma 3.1 | `threeBinCycles`, from `hasHamiltonCycle_of_dimension_three` | cited in print, proved in the library |
| Remark on degrees | `exists_two_moves` in `Graph.lean` | the Lean proves only "at least two", which is all the proof uses |
| Remark on distances | `delta_add_two_le` in `Cut.lean`, with `geodesic` | yes |
| Complement, exchange of $u$ and $v$ | `Transport.lean`; `step_bin` in `Main.lean` | yes |
| The two halves | `lowCap`, `highCap`, `order_eq` | bins of capacity zero stay in place in the Lean, and `bins` counts the others. So nothing is deleted |
| (a) | `adj_mv_mv`, `eq_mv_of_adj` | yes |
| (b) | `Bad`, `Bad.unique` | yes |
| (c), $p=0$ | `CycleFrom.exists_walk` | yes |
| (c), $p\ge1$ | inside `cut_step` | yes |
| Case 1, all lengths | `cut_step` | yes, with the same two ranges |
| Case 2, the order $z_1,\dots,z_h$ | `strip`, `path_strip`; `path_square` in `Paths.lean` | yes |
| Case 2, two separating bins | `path_unit_two`, `path_two_strips` | yes. The Lean needs only $\lvert V\rvert\le\lvert G_0\rvert+\lvert G_1\rvert$ (`order_strips`) |
| Case 2, the octahedron | `path_unit_four` | yes, the same four paths |
| Induction | `pan_of_three` | yes, on the total capacity |
| BC Theorem 1.2 as a corollary | `hamiltonConnected_of_pathLengths` | yes |

## Theorem C

| Printed | Lean | Same argument? |
|---|---|---|
| Statement | `three_bins`; `few_bins` for at most three bins of positive capacity | yes |
| No gaps, for any number of bins | `pathLengths_interval` in `ThreeBins.lean` | the only hypothesis is that a path of length $n$ exists: any capacities, any sum, $u=v$ allowed. That long paths exist is `pathLengths_iff` (Theorem B). Fewer than three bins are filled up with bins of capacity zero. The print calls that case a path or a point |
| $\delta$ is the distance | `transferDistance_le` in `ThreeBins.lean`: no path is shorter | used without proof in print |
| The lattice, convexity | `dx`, `dy`, `ray` in `Lattice.lean`; `box_convex`, `step_of_adj`, `adj_of_step` in `ThreeBins.lean` | yes, in the coordinates $(x_1,x_2)$ |
| (i) | not needed | the Lean asks that the part of $P$ between the ends has at least two edges |
| (ii) | `form`, `le_hexDist` in `Shorten.lean` | yes |
| Short-cut, bump | `ShortCut` in `ShortCut.lean`; a bump is `b = a + r + 1` | yes |
| Lemma 1 | `exists_shortCut`, `shortCut_of_turns` | yes, for paths without a $120^\circ$ turn |
| The disc $D(R)$ | `Fills`, `exists_fills`; `region` in `Lattice.lean` | the Lean does not use plane topology. A region is a function from the triangles to $\mathbb Z/2$ whose boundary is the polygon, given by counting crossings |
| "Hence $D(pz)\subseteq D$" | `IsPolygon.mono` | the print takes it from the plane. In the Lean: the part of $D(pz)$ outside $D$ has its boundary on the polygon of $D$, so its boundary is empty or that whole polygon, so the part is empty |
| (\*) | `descend`, with `shortCut_of_ray` | yes |
| Lemma 2 | `bump_or_smaller`, `exists_bump` | yes. The fewest triangles are counted among those with a corner on $P$ |
| A $120^\circ$ turn | inside `shorten` | yes |
| Proof of Theorem C | `linked_of_bump`, `shorten`, `all_lengths` | yes |
| Corollary | `edge_cycles`; `vertexPancyclic_of_pathLengths` for BC 1.4 | yes |
| The largest length | not in the Lean | |

**A check of the formal statement.** For $\Gamma((1,1,1,1),1)$, $\Gamma((1,1,1,1),2)$, $\Gamma((1,1,1,1),3)$ and $\Gamma((1,1,1,2),2)$ a brute-force search inside Lean finds exactly the lengths that
`pathLengths_iff` lists. For three bins with capacities $(1,1,2)$ and sum 2 it does not, so the hypothesis of four bins is needed.
