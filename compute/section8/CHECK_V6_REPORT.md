# Paper-compositions · computational check of Sections 3 and 6

**Verdict.** Every tested unblocked pair received a Hamilton path. Every tested blocked pair stopped at the correct corridor or Table 1 identification. No missing case, invalid cut, unavailable neighbor, bad edge, wrong endpoint or coverage failure occurred. The initial text had a misleading row length and some short index ranges need the usual ellipsis convention. This finite check concerns the constructions. It does not independently establish necessity in Section 5.

## Text audit

Line numbers refer to the `PAPER.md` read at the start (SHA-256 `16d5e15cdfb2…`). The manuscript changed during the check. I also checked the revision `be9507aa2ec6…` and give its lines in parentheses. I made no manuscript edits. Examples use view order.

* **1250 (1252), Lemma 6.3.** “$R_1$ has two vertices” is false if read as exactly two. For $a=(2,2,2),s=3$, $u=012,v=120$, $R_1=(102,111,120)$. The construction gives $012,021,111,102,201,210,120$. In fact all 19,278 fixed and 80,754 all-choice visits had **more** than two vertices. If $r_0=r_1$ and $\ell_0>0$, then $L_1=L_0+1\ge3$. Otherwise $L_1=a_j+1\ge3$. The revised line correctly uses “at least two” by (R3).
* **1279 (1281), Lemma 6.4(a).** For $(4,2,2),s=4,t=2$, the middle row is $202,211,220$. The displayed $p_2,p_3,\ldots,p_{L-1}$ must consist of $211$ alone. Taking the explicitly written $p_3$ would use the terminal $220$ prematurely. Writing $p_2,\ldots,p_{L-1}$ avoids the ambiguity. I used inclusive monotone index ranges throughout, including the one-term prefixes and suffixes of line 771 (772).
* **1288, 1299 (1290–92, 1301–03).** The downward runs in 6.4(b) and (c) likewise reduce to $p_3$ for $(2,4,4),s=4,t=1$ and $p_2$ for $(3,2,2),s=3,t=1$. The revision spells out both. At **1229 (1231)** the strip can have $c>d$, e.g. $(3,3,3),s=4$, $013$ to $310$ gives $(c,d)=(7,2)$. Reversing the path for $(d,c)$ and reading the strip backwards as now specified agreed every time.
* **746, 766, 780, 788, 1179, 1328 (747, 767, 781, 789, 1181, 1331).** I read “takes two values” as exhibiting *at least* two, exactly the hypothesis at 738 (739). For example the $R_1$ above gives three column values in the neighbor induction for $201,210$ and in 6.2. In the deletion for $(2,2,2),4$ with $202,220$, the remaining $x_1$ values are $0,1,2$. In the split for $(3,3,3),5$ with $302,320$, both parts have at least three $x_1$ values. In 6.5 for $(2,4,3),4$ with $013,202$, the bracket has $x_2=2,3,4$. No step requires exact cardinality two.

## Scope and counts

Each ordered capacity triple and proper sum counts separately. For normalized inputs the largest entry determines the range. The first two ranges exhaust the unordered pairs. The last uses 40 different uniform pairs per graph, seed 20261227, identical in both passes.

| Maximum | Graphs | Pairs | Corridors | Exceptional | Fixed paths | All-choice path families |
|---|---:|---:|---:|---:|---:|---:|
| 1–8 | 1,010 | 448,209 | 1,347 | 24 | 446,838 | 2,228,874 |
| 9–12 | 3,139 | 7,016,430 | 2,484 | 0 | 7,013,946 | 44,006,166 |
| 13–22 | 34,010 | 1,360,400 | 320 | 0 | 1,360,080 | 10,289,178 |
| Total | 38,159 | 8,825,039 | 4,151 | 24 | 8,820,864 | 56,524,218 |

Each exceptional presentation type contributed six pairs. In the additional **1,665 non-normalized** presentations through six, Lemma 3.2 joined all **19,236** extreme-row pairs (38,472 oriented-view families, 63,624 recursive combinations). Corollary 3.3 closed a cycle on each of the 39,824 graphs, with 1,840,548 families in the second pass, including 12,480 on the non-normalized inputs.

The Python oracle checks every view for two-point internal rows, then normalizes and tries the 12 coordinate symmetries against Table 1. A self-contained C++17 loop in the script builds the paths without search. Vertex ranks stay in the original graph through translations, permutations and complements. Checks use independently enumerated levels and unit transfers. The first pass takes the first admissible view and choice in loop order. The second uses all eligible views, sides, neighbors, overlaps and tied cycle choices. It keeps a fixed view within the induction and tries both column orders when a new row coordinate is chosen.

Each family has a fully checked concrete path. A recursive choice stores both checked subpaths with equal vertex sets and ordered ends. The checker verifies their positions, orientations, disjointness and joins, so any combination is valid. This covered **715,856,273,745** theorem derivations, counting repeated paths. Through eight the checker also expanded and individually verified all 20,495,694 theorem derivations. Above eight it checked the products by their factors.

## Case counts

Counts record executed branches. Cache hits reuse checked results within one graph. The walk totals include 1,590,552 additional eligible views in the second pass where the theorem uses another lemma. Of these, 1,275,160 gave paths and 315,392 gave W1. The 6.1 totals include one extra call per reverse-strip comparison.

| Branch | Fixed | All |
|---|---:|---:|
| 3.1 cuts | 52,589,199 | 414,903,065 |
| 3.2 neighbors, single row / induction | 11,055,855 / 7,824,135 | 105,451,511 / 87,888,287 |
| 3.2 delete / split | 14,924,479 / 12,875,759 | 114,112,117 / 95,259,763 |
| 3.2 complement / cache hit | 10,299,894 / 6,343,952 | 115,923,873 / 110,161,186 |
| 3.3 first / last | 39,367 / 457 | 920,274 / 920,274 |
| 6.1 separated / adjacent at left / right / two terms | 475,849 / 140 / 143 / 0 | 1,997,889 / 297 / 297 / 0 |
| 6.2 lower, induction / row / singleton | 2,000,694 / 38,454 / 1,449 | 11,079,634 / 180,673 / 7,400 |
| 6.2 upper, induction / row / singleton | 2,071,002 / 38,107 / 1,398 | 11,224,327 / 180,653 / 7,330 |
| 6.2 cache hit | 12,625,307 | 91,013,593 |
| 6.3 ordinary walk calls / first-side paths / last-side paths | 7,870,916 / 5,742,532 / 2,128,384 | 36,564,484 / 27,431,921 / 27,436,519 |
| 6.3 failed sides at $p$ only / $q$ only / both | 2,504,150 / 2,503,044 / 387,199 | 10,165,632 / 10,165,076 / 2,065,788 |
| 6.3 change two rows / reverse-strip checks | 311,410 / 146,120 | 1,306,068 / 655,157 |
| 6.3 gap one, internal / extreme success | 118,457 / 19,278 | 315,840 / 80,754 |
| 6.3 W1 / W2 | 17,377 / 2,409 | 355,708 / 9,614 |
| 6.4 corridor / (a) calls / (a) choices | 2,389 / 66,689 / 66,689 | 4,778 / 133,378 / 272,279 |
| 6.4(b) path / $T_3^-$ / $T_3$ | 387 / 6 / 6 | 774 / 12 / 12 |
| 6.4(c) $a_i\ge3$ / equal left bounds / falling left bound | 21,624 / 178 / 31 | 43,248 / 715 / 121 |
| 6.4(c) choices of $q'$ including forced $q_1$ | 21,802 | 86,828 |
| 6.5 $a_j\ge3$ construction / $a_k\ge3$ reductions to it | 17,363 / 257 | 79,138 / 39,572 |
| 6.5 both two, $t=0$ / reductions to it / $Q_2$ | 8 / 3 / 6 | 36 / 12 / 12 |
| 1.3 capacity one, strip / $j$ corridor / $k$ corridor | 18,602 / 892 / 870 | 37,258 / 1,765 / 1,765 |
| 1.3 shared extreme / Case 1 ends / Case 1 walk | 375,921 / 91,310 / 1,941,992 | 751,842 / 182,620 / 6,309,990 |
| 1.3 Case 2 immediate path / W1 / W2 | 6,375,672 / 17,377 / 2,403 | 30,672,430 / 40,316 / 9,590 |
| 1.3 second view, path / $T_2$ | 2,397 / 6 | 9,566 / 24 |

Separate tests covered every eligible pair of indices for strip lengths 2–45 in both orders (14,277 pairs, 28,380 separated, 86 left, 86 right and 2 two-term paths). On the normalized inputs the standalone 6.2 checks covered 8,985,486 qualifying side requests in all views, including 771,882 whole-graph applications of 3.2.

Reproduce with `python3 check_v6_sections_3_6.py --name check_v6_replay` from this directory (Python 3.10, g++ 13, eight workers). The revised run is in `data/check_v6_revised/`. See `counts.json` for all counters by range and standalone test, `instances.txt` for graphs, expected stops and sampled lexicographic ranks, and `notes.txt` for every original line 1250 witness. The initial run is in `data/check_v6_sections_3_6/`.
