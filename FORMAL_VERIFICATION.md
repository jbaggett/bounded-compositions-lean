# Formal verification and computations

*Companion to* "Hamilton paths with prescribed ends and Hamilton cycles in bounded-composition
graphs" *(Jeffrey S. Baggett). Section, lemma, table and equation numbers refer to the first arXiv version of
the paper (2026-12-31), in which Sections 3 and 6 carry the short proof of Theorem 1.3 and no proof
uses a computation. Many Lean declaration names are older than this numbering; the end of Part 2
lists which declaration proves which numbered result.*

## Part 1. What the printed proofs require

Every numbered result of the paper has a complete printed proof, and no printed proof uses a
computation. Gordon, Orlovich and Werner are credited in Remark 7.13, but no proof uses their
theorem, and Proposition 7.12 lists four paths that can be checked by hand. Section 8 of the paper
describes three computations that check the statements; no proof uses them. Their programs and
outputs are in `compute/section8/` of the companion repository (see the README there).

Until Draft v5 the printed proof of Theorem 1.3 used one computation: a Hamilton path for every
unblocked pair of distinct vertices in 73 graphs with at most 37 vertices (the old Lemma 6.7), and
a 39-page supplement proved the theorem without it by a long case analysis. Draft v6 replaces both
by the short proof of Sections 3 and 6, first written for a related project on contingency tables
(`topics/flipgraphs/contingency_tables/three_bins/THREE_BINS_v2.md` in the research repository,
which is not public). The earlier text is in the history of the research repository (Draft v5 at
commit `a2223aa7`).

Exceptional pairs are defined by coordinates (Definition 2.5): active normalization, then a
permutation of the coordinates and possibly the complement map. Lemmas 2.7 and 2.8 are proved by
hand, and the description by graph isomorphisms is recovered as Corollary 6.5, after Theorem 1.3.
A check in the research repository (`paper/compute/coordinate_exceptional_2026-12-21/`) compares
this definition with the earlier one by isomorphisms on all 188 actively normalized presentations
with at most sixteen vertices, and finds no difference. The first computation of Section 8
(`compute/section8/hamilton_ends.py` in the companion repository) applies Definition 2.5 as printed.

## Part 2. What the formal proofs require

*Formal proofs and certificates.* In Lean 4 a small program, the *kernel*, checks every step of
every proof. A theorem that it accepts has been derived from the rules of Lean's logic and three
standard axioms, `propext`, `Quot.sound` and `Classical.choice`. Our development leaves no proof
unfinished (it contains no `sorry`) and declares no further axiom: it assumes no result of ours
and takes no theorem from the literature. Finite case checks that are too large for the kernel can
be proved with `native_decide`, which compiles the check to machine code, runs it, and accepts the
answer. A statement proved in this way is a certificate, and it adds the Lean compiler to what
must be trusted. The Lean command `#print axioms` lists everything a given theorem depends on
beyond the logic, including every certificate by name, and each claim below can be checked with
it.

*Overview.* Most formal proofs follow the printed ones (Part 4 lists the departures), and every
numbered result that is formalized uses the three axioms only; none relies on a certificate.

- **Section 3.** Lemma 3.2 is `extremeRow_spanningPath`, from `ThreeBins.top` and `ThreeBins.bot`,
  which follow the induction of Lemma 3.2 (its three cases, with the passage to smaller boxes of
  Lemma 3.1). Corollary 3.3 is `threeBin_hamiltonCycle_short`. Both are in
  `TraversalT2/ShortThreeBins.lean`.
- **Theorem 1.3.** `theorem_1_3` comes from `ThreeBins.theorem_1_3`
  (`TableCuts/CompositionsBridge.lean`), which the contingency_tables lane wrote from the same short
  proof. Its sufficiency, `ThreeBins.suff`, follows Section 6: strips (Lemma 2.9, `strip2`), the
  rows on one side (Lemma 6.1, `covL` and `covU`; both in the special cases that the proof uses,
  see Part 4), walks (Lemma 6.2, `lem3`), the ends of a row
  (Lemma 6.3, `ends_a`, `ends_b`, `ends_c`, `ends_row`), two vertices with a common neighbor (Lemma 6.4,
  `corner_long`, `corner_nbrs`), and Section 6.4 (`cap_one`, `w2`, `step_in`, `step_diff`). Its
  necessity is `badStarNecessity`, which follows Section 5.
- **Lemmas 2.9 and 6.1 as printed.** `TraversalT2/ShortSectionSix.lean` states and proves both at
  the printed strength: `SectionSix.lemma_2_9` for any strip in any graph, and
  `SectionSix.lemma_6_1_lower` and `lemma_6_1_upper` for $G_{\le t}$ and $G_{\ge t}$ in an actively
  normalized presentation. The formal proof of Theorem 1.3 does not use them; it keeps the special
  cases named above. (In Draft v6 of December 27, 2026 the strip lemma was Lemma 6.1 and the
  lemma on the rows on one side Lemma 6.2, and the declarations carried those numbers.)
- **Lemma 4.5 as printed.** `TraversalT2/ShortUnitBins.lean` proves it as `ShortUnitBins.lemma_4_5`.
  Inside a strip, the path between two terms two places apart comes from Lemma 2.9 applied to
  consecutive terms of the strip (`strip_path`), as the printed proof says; the rest is
  `Panconnected.step_unit` with its two steps through strips (`path_two_strips`,
  `path_unit_two`), repeated with only the names changed (`two_strips`, `unit_two`). The formal Theorem 1.2 keeps
  `Panconnected.step_unit`, which builds the path inside a strip directly (`path_strip`).
- **Theorems 1.1, 1.2, 1.4 and 1.5.** Theorem 1.1 is Corollary 3.3 with three bins; with more bins
  `theorem_1_1` closes a Hamilton path of Theorem 1.2 along an edge, as Section 4.4 does.
  Theorem 1.2, in its form with every length, and Theorem 1.5 are `pathLengths_iff` and
  `pathLengths_interval`, written by the pancyclicity lane in `Panconnected/` and following
  Sections 4 and 7.3. `theorem_1_4` is proved in `PaperNumbering.lean` as Section 7.3 proves
  Theorem 1.4: it reads the Hamilton cycle of `theorem_1_1` from the prescribed vertex and applies
  `edge_cycles` (Corollary 7.11) to the closing edge.
- **Section 7.** Corollaries 7.1, 7.2 and 7.7 and Theorem 7.3 are restated in
  `TraversalT2/ShortSectionSeven.lean`. Each is an instance of an older declaration that takes
  Theorem 1.3 as a hypothesis (`corollary_2_3_sharp_of`, `corollary_2_4_of`, `corollary_4_4_of`,
  `corollary_4_5_of`), applied to the short proof. Corollary 7.11 is `edge_cycles`.
- **The other numbered results.** Proposition 5.1 is `ThreeBins.corridor_no`
  (`TableCuts/Blocked.lean`), which the formal Theorem 1.3 uses for necessity at corridor pairs.
  Proposition 5.3 is `BoundedCompositionLayer.proposition_4_3` (`TraversalT2/TwoVertexCut.lean`;
  the name keeps an earlier numbering), proved directly from the connectivity of the rows. Lemma 7.9
  is `Lattice.exists_shortCut` (`Panconnected/Shorten.lean`), in contrapositive form and for paths
  that never turn by $120^\circ$ (`Smooth`): such a path that is longer than the distance between
  its ends has a shortcut. Lemmas 2.1 and 2.2 have no separate formal statement; the formal proofs
  prove the neighbors, triangles and facts about rows they need where they use them. Lemma 2.3 is
  not formalized: among the results only Corollary 7.4, which is not formalized either, uses it,
  besides the comparisons with earlier work in Section 1.1 and Remark 7.13. For Lemmas 2.7, 2.8 and
  3.1 see Part 4.

| result | certificates used |
|------------------------------------------------------|------------------------|
| Lemma 3.2 and Corollary 3.3; Theorems 1.1 to 1.5; Propositions 5.1, 5.2 and 5.3; Lemmas 2.9 and 4.5; Lemmas 6.1 to 6.4; Corollaries 7.1, 7.2, 7.7 and 7.11; Theorem 7.3; the agreement of the two definitions of blocked and exceptional pairs | none |
| the list of Part 3 is what Table 1 gives under the permutations of the coordinates and the complement map (no longer needed by any statement above) | the check of the Part 3 list |

Not formalized: Lemma 2.3; Corollary 6.5; Corollary 7.4, of which the passage from (7.2) to its condition (iv)
and the equivalences with (ii) and (iii), which concern 3-connectedness and the minimum degree, are
proved in the text only; Corollaries 7.5 and 7.6 (Corollary 7.6 is Theorem 1.2 read through the
inversion-table bijection, and Corollary 7.5 is Theorems 1.2 and 1.3 read through the
identification of $\Gamma(a;s_1,s_2)$ with a graph that has one more bin; the development contains
neither identification); Proposition 7.12; Remark 7.14.

*Blocked pairs in the formal statements.* The statements of `theorem_1_3` and of the Section 7
results define an exceptional pair by the eighteen entries of Part 3 (`SmallFactorStar`, and
`BadStar` for blocked pairs), where the printed Definition 2.5 uses active normalization,
permutations of the coordinates and the complement map. `SectionSix.exceptional_agreement`
(`ShortSectionSix.lean`) proves that the two agree on every input of Theorem 1.3: a pair is one of
the eighteen entries exactly when its actively normalized form is a pair of Table 1 up to the order
of the coordinates and of the pair (`ThreeBins.Exceptional`, whose table lists each graph of
Table 1 with its complement), which is Definition 2.5 written in coordinates.
`SectionSix.blocked_agreement` proves the same for blocked pairs. Both follow from the two formal
proofs of Theorem 1.3, each of which characterizes the pairs that are not the ends of a Hamilton
path, and both use the three axioms only. So the formal statements hold with the printed
definitions, and the finite comparisons described in Part 3 are no longer needed for them.

*Earlier formal proofs.* The repository keeps earlier formal proofs, on which no numbered result
relies. Theorem 1.3 by the cut-and-peel route of Draft v5 is `PeelRoute.theorem_6_8`, with one
certificate (the check of the old Lemma 6.7); the older declarations `corollary_2_3_sharp`,
`corollary_2_4`, `corollary_4_4`, `corollary_4_5` and `theorem_1_2_short` instantiate their `_of`
versions with it and so carry that certificate. `theorem_1_2_all_dimensions` and
`theorem_1_1_cycle` follow the retired three-bin supplement and use eleven certificates.
`threeBin_hamiltonCycle` is the block-cycle proof of the Lemma 3.1 of Draft v5, with the three
axioms only.

*The note on the cycle tower.* The paper mentions, after the proof of Theorem 1.1, a second proof
by an explicit construction, published only in this repository (`docs/SUPPLEMENT_CYCLE_TOWER.md`). Its
formal proof is `finalCycleTheorem`, on the three axioms only; `theorem_1_1_tower` carries it into
the statement of `theorem_1_1`, with one further hypothesis, that the graph is not a path, which
its proof does not use. The note ends with a table of its printed and formal statements. No
numbered result of the paper relies on it. The kernel checks that `theorem_1_1_tower`, the proof of
Sections 3 and 4 in the same form (`theorem_1_1_short`) and an earlier proof state one proposition
(`CycleTheoremAgreement.lean`).

*Where the printed and formal versions differ.* Part 4 lists every difference we know of between a
printed statement or proof and its formal counterpart.

*Declaration names.* The module `PaperNumbering.lean` states Theorems 1.1 to 1.5, Lemma 3.2 and
Corollary 3.3 in the paper's words and proves each in a few lines from the declarations in the
table below; `ShortSectionSeven.lean` does the same for Corollaries 7.1, 7.2 and 7.7 and Theorem
7.3, and adds `theorem_1_2_and_1_3`, which combines Theorems 1.2 and 1.3. The kernel reports only
the three axioms for these thirteen declarations (Theorem 1.2 has two) (recorded trace: `results/axioms_paper_numbering.txt` in the companion repository; in the
research repository, `results/2026-12-27b_compositions_paper_numbering_axiom_baseline.md`).
`theorem_1_3` is stated as printed: the ends of a Hamilton path exactly when the pair is not
blocked. `theorem_1_5` drops the printed hypothesis that the two ends differ, which the formal
proof does not need.

| paper | statement as printed | proved from |
|------------------------------|----------------------|------------------------------------------|
| Theorem 1.1 | `theorem_1_1` | `threeBin_hamiltonCycle_short` with three bins, `hamiltonConnected_of_pathLengths` with more |
| Theorem 1.2 | `theorem_1_2` | `pathLengths_iff` |
| Theorem 1.2, Hamilton-connectedness | `theorem_1_2_hamiltonConnected` | `hamiltonConnected_of_pathLengths` |
| Theorem 1.3 | `theorem_1_3` | `ThreeBins.theorem_1_3` |
| Theorems 1.2 and 1.3 combined | `theorem_1_2_and_1_3` | `theorem_1_2_short_of` |
| Theorem 1.4 | `theorem_1_4` | `theorem_1_1` and `edge_cycles` |
| Theorem 1.5 | `theorem_1_5` | `pathLengths_interval` |
| Lemma 3.2 | `lemma_3_2` | `extremeRow_spanningPath` |
| Corollary 3.3 | `corollary_3_3` | `threeBin_hamiltonCycle_short` |
| Corollary 7.1 | `corollary_7_1` | `corollary_2_3_sharp_of` |
| Corollary 7.2 | `corollary_7_2` | `corollary_2_4_of` |
| Theorem 7.3 | `theorem_7_3` | `corollary_4_4_of` |
| Corollary 7.7 | `corollary_7_7` | `corollary_4_5_of` |
| Corollary 7.11 | `edge_cycles` | |

Much of the Lean development predates this paper's vocabulary, and it numbers coordinates from
zero.

## Part 3. Exceptional pairs by profile and position

Definition 2.5 describes the exceptional pairs through maps of the coordinates. This part gives
an equivalent description by profile and position, in eighteen entries, which is the form in which the formal
proofs state the definition. The entries are obtained from the nine pairs of Table 1
by permuting the coordinates and applying the complement map (2.3).

An entry consists of a profile and two positions, which are unordered. The *position* of a vertex
$x$ in a view $(i,j,k)$ records its row, counted from $t_0$, and its place in that row, counted
from the first vertex:

$$
 (x_i-t_0,\ x_j-\ell_{x_i}).
 \tag{3.1}
$$

A pair of vertices is an exceptional pair when the two vertices are not adjacent and, in some
view, the profile of the view and the two positions are those of an entry. A mark in the column
headed *c* means that the entries of that line are the images of the entries of the line above
under the complement map. The complement map reverses the profile. Row $f$, counted from zero, is
$R_{t_0+f}$, and the complement map carries the position $(f,g)$ to

$$
 (t_1-t_0-f,\ L_{t_0+f}-1-g).
 \tag{3.2}
$$

Each line of the table uses the views with one profile and lists the pairs of positions that the
exceptional pairs occupy in them. Different views of one pair can give different entries, which is
why $\mathsf{Q}_2$ has four entries for two pairs. The views of $\mathsf{Q}_2$ and
$\mathsf{T}_3^-$ with other profiles are not listed. One view suffices, and the entries of the
other views would also match pairs that are not exceptional.

| entries | graph | *c* | profile | positions |
|------|-----|:-:|----------|--------------------------------|
| 1–3 | $\mathsf{T}_2$ | | $(3,2,1)$ | $\{(0,0),(1,1)\}$, $\{(0,1),(2,0)\}$, $\{(0,2),(1,0)\}$ |
| 4–6 | $\mathsf{T}_2$ | c | $(1,2,3)$ | $\{(0,0),(2,1)\}$, $\{(1,0),(2,2)\}$, $\{(1,1),(2,0)\}$ |
| 7–10 | $\mathsf{Q}_2$ | | $(3,3,3)$ | $\{(0,1),(1,0)\}$, $\{(0,1),(1,2)\}$, $\{(1,0),(2,1)\}$, $\{(1,2),(2,1)\}$ |
| 11 | $\mathsf{T}_3^-$ | | $(4,3,2)$ | $\{(1,0),(1,2)\}$ |
| 12 | $\mathsf{T}_3^-$ | c | $(2,3,4)$ | $\{(1,0),(1,2)\}$ |
| 13–15 | $\mathsf{T}_3$ | | $(4,3,2,1)$ | $\{(0,1),(2,1)\}$, $\{(0,2),(2,0)\}$, $\{(1,0),(1,2)\}$ |
| 16–18 | $\mathsf{T}_3$ | c | $(1,2,3,4)$ | $\{(1,0),(3,2)\}$, $\{(1,1),(3,1)\}$, $\{(2,0),(2,2)\}$ |

The requirement that the two vertices are not adjacent matters. In $\mathsf{Q}_2$ the pair $\{013,121\}$
has positions $\{(0,1),(1,0)\}$ in the view with row coordinate $x_1$ and column coordinate
$x_3$, which is entry 7. In the view with column coordinate $x_2$ the same positions are occupied
by $\{013,103\}$, which is an edge.

That this description agrees with Definition 2.5 is now a formal theorem (`SectionSix.exceptional_agreement`, Part 2). It was first established by a finite check. A view whose profile is that
of an entry has at most ten vertices, and profiles, positions and adjacency do not change under
active normalization, so it suffices to compare the two descriptions on the 64 actively normalized
presentations of order at most ten. A check in the research repository
(`paper/compute/coordinate_exceptional_2026-12-21/`) compares them directly on every proper three-bin presentation with capacities at most seven,
normalized or not, 3,773 in all, and finds no difference. An older check there
(`paper/compute/appendix_a_check_2026-12-20/`) compares the entries on the 64 with the isomorphism form
of Corollary 6.5: the pairs the entries give are exactly the pairs that some graph isomorphism
onto a graph of Table 1 carries to a listed pair.
Without the requirement that the two vertices are not adjacent the two descriptions differ on three
of the 64 presentations, and with the entries of the other views of $\mathsf{Q}_2$ and
$\mathsf{T}_3^-$ added they differ on six.

## Part 4. Printed and formal statements

This part supplements Part 2. The table lists every difference we know of between a printed
statement or proof and its formal counterpart. The proofs of Sections 4 and 7.3 are compared with
the Lean step by step in `topics/flipgraphs/pancyclicity/LEAN_TABLE_2026-12-24.md` of the research
repository (a copy is `docs/LEAN_TABLE_2026-12-24.md` in the companion repository), whose labels
follow that project's own write-up; the differences found there are in the
rows for Theorems 1.2, 1.4 and 1.5. The formal Section 6 was written from
`THREE_BINS_v2.md` (research repository, named above), whose Lemmas 1 to 5 are our
Lemmas 2.9, 3.2, 6.2, 6.3 and 6.4, and whose rule (7) is our Lemma 6.1.

| result | printed | formal |
|---------------|------------------------|----------------------------------------|
| Theorem 1.1 | Corollary 3.3 with three bins, and Theorem 1.2 with more (Section 4.4) | `theorem_1_1` states Theorem 1.1 as printed and follows that route; with more bins it takes as its edge the first edge of a Hamilton path that Theorem 1.2 gives between two vertices, and applies Theorem 1.2 again to the ends of that edge |
| Lemma 3.1 | subgraphs cut out by bounds on the coordinates are proper three-bin graphs after a translation | not stated separately: the formal induction of Lemma 3.2 runs over all sets of vectors with a fixed sum and with each coordinate between two bounds (`ThreeBins.Q`), so no translation is needed |
| Lemma 3.2 | two vertices of one extreme row of any view, in any presentation | `extremeRow_spanningPath`, as printed: it restricts the bounds of the row coordinate to the values attained and applies `ThreeBins.top` or `ThreeBins.bot`, whose induction (`ext_aux`) has the three cases of the printed proof; it inducts on a bound for the sum of the widths of the box, not on the number of vertices |
| Corollary 3.3 | a coordinate of least capacity; an extreme row with two vertices | `threeBin_hamiltonCycle_short`, by the same choice |
| Theorem 1.3 | Section 5 for necessity, Section 6 for sufficiency, in an actively normalized presentation | `ThreeBins.theorem_1_3` restates `ThreeBins.three_bins`, whose sufficiency `ThreeBins.suff` follows Section 6 and is stated for normalized layers, and whose necessity for corridor pairs is `corridor_no`; the bridge (`CompositionsBridge.lean`) carries it to the definitions of this development and takes necessity for exceptional pairs from `badStarNecessity`, which follows Section 5. Blocked pairs as in Part 2 (`SectionSix.blocked_agreement`) |
| Lemmas 2.9 and 6.1 | any strip and any two of its vertices satisfying the index condition; the rows on one side, ending at any vertex $p\ne u$ of $R_t$ | the special cases that the proof of Theorem 1.3 uses: `strip2` asks that one end be an end of the strip, and `cap_one_aux` handles two interior positions by cutting the strip in two; `covL` and `covU` assume every capacity at least two and end at an end of the row ($p$ an end of $R_t$), and `covL'` and `covU'` allow any $p$ but keep the assumption on the capacities. The printed statements are proved separately, as `SectionSix.lemma_2_9`, `lemma_6_1_lower` and `lemma_6_1_upper`; the upper form uses `ThreeBins.bot` where the printed proof uses the complement map |
| Theorems 1.2 and 1.3, combined | two separate theorems | `theorem_1_2_and_1_3` is one statement for every $d\ge3$: `theorem_1_2_short_of` applied to the short proof of Theorem 1.3 |
| Proposition 5.2 | forcing arguments | the kernel evaluates, for each of the eighteen entries of Part 3, a search for a Hamilton path between the two positions on the graph with that profile |
| Lemmas 2.7 and 2.8 | proved by hand from the coordinate Definition 2.5 | the formal development defines exceptional pairs by the eighteen entries of Part 3 and does not state these lemmas in this form |
| Corollary 6.5 | exceptional pairs are the pairs that some graph isomorphism onto a graph of Table 1 carries to a listed pair | not formalized |
| Theorem 1.2 | Section 4: every length from the distance to $n-1$; Lemma 4.1 on degrees and distances; the cut at $c=u_i$ under (4.1); Lemma 4.2, at most one interface vertex crosses only to $v$; Lemmas 4.3 and 4.4; Lemma 4.5 when every separating coordinate has capacity one; one induction on the total capacity for all $d\ge4$; no computation | `theorem_1_2` restates `pathLengths_iff`, an equivalence: a path of length $k$ exists exactly when the distance is at most $k$ and $k\le n-1$. Its proof, `pan_of_three` in `Panconnected/Main.lean`, follows Section 4 step by step. Differences: bins of capacity zero stay in place instead of being deleted; Lemma 4.1(1) is proved as "at least two neighbors", which is all the proof uses; Lemma 4.3 is not stated for an arbitrary vertex $z$: the proof builds at each cut the paths it needs (`CycleFrom.walk` for $c=0$, `cut_step` for $c\ge1$); in Lemma 4.5 (`step_unit`) the path inside a strip is built directly (`path_strip`), not by Lemma 2.9, and `ShortUnitBins.lemma_4_5` proves Lemma 4.5 the printed way; the Hamilton cycle of a three-bin half comes from `hasHamiltonCycle_of_dimension_three`, the block-cycle proof of the Lemma 3.1 of Draft v5, with the three axioms only, not from Corollary 3.3 (`pan_of_three` takes the three-bin cycles as a parameter, so either can be supplied) |
| Corollary 7.1 | a graph with an exceptional pair violates (7.1), by Proposition 5.3 | that step is checked through the profiles of Part 3; it and the identification of corridor pairs with condition (7.1) use the three axioms only |
| Corollary 7.4 | four equivalent conditions | not formalized as one statement: conditions (ii) and (iii) do not occur in the formal development; condition (iv) is the second alternative of the formal Corollary 7.2, but the step that rules out $m=1$ when there are at least four vertices is proved in the text only |
| Corollary 7.7 | a Hamilton cycle through the edge $uv$ | a Hamilton path from $u$ to $v$ on at least three vertices |
| Theorem 1.4 | Section 7.3: from Theorem 1.1 and Corollary 7.11, for any number of bins; Gordon, Orlovich and Werner only in Remark 7.13 | `theorem_1_4` follows the printed proof: it reads the Hamilton cycle of `theorem_1_1` from the prescribed vertex and applies `edge_cycles` (Corollary 7.11) to the closing edge; three axioms only. The pancyclicity lane's `vertexPancyclic_of_pathLengths` proves the same statement from `positive_hasHamiltonCycle`, a corollary of the cycle-tower note; no numbered result uses it |
| Theorem 1.5 | Section 7.3: Lemmas 7.8 to 7.10 with three bins, Theorem 1.2 with more | `theorem_1_5` restates `pathLengths_interval` (`Panconnected/ThreeBins.lean`) and does not need the ends to differ. The region of Lemma 7.10 is not taken from plane topology: it is a function from the lattice triangles to $\mathbb Z/2$ whose boundary is the polygon, defined by counting crossings, and "the region of the new shortcut is contained in $D$" is proved as `IsPolygon.mono`; the fewest triangles are counted among those with a corner on $P$; Lemma 7.8(1) is not needed, because the formal shortcut asks that the part of $P$ it replaces have at least two edges. Three axioms only |
| Corollary 7.11 | any cycle | `edge_cycles`, for a cycle given as a path closed by an edge |
| Proposition 7.12 | longest paths between blocked pairs | not formalized; the four paths of length $n-2$ in its table are checked by `paper/figures/make_fig_path_lengths.py` in the research repository |
| Remark 7.14 | squares of graphs | not formalized |

## Part 5. How this work was carried out

The theorems were found by alternating computation and proof. Each main statement was supplied
with a human-readable proof, or reduced by such a proof to a finite computation, and was also
machine-checked in Lean 4 to the extent described in Part 2. AI-assisted tools (Anthropic Claude;
OpenAI Codex) were used throughout, under the author's direction, for literature search, code,
computation, proof drafting and prose. The exploratory computations are not part of any proof.
