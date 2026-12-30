# The computations of Section 8

Section 8 of the paper describes three computations. They check statements of the paper; no proof
uses them. Each program takes its definitions from the printed text and needs only Python 3.10 or
later (`check_v6_sections_3_6.py` also needs `g++` with C++17). Each order of the bins is a separate presentation
unless stated otherwise.

| Section 8 says | program | output | result |
|---|---|---|---|
| "An exhaustive search over all 188 actively normalized three-bin presentations with at most sixteen vertices ... confirms that the pairs with no Hamilton path are exactly the blocked pairs." | `hamilton_ends.py` | `hamilton_ends_output.txt` | 188 presentations; 12,549 unordered pairs; 11,838 are the ends of a Hamilton path, 687 are corridor pairs and 24 exceptional pairs (on 13 presentations); no mismatch |
| "A program that builds the paths of Sections 3 and 6 as the text describes, without any search, joins every pair that is not blocked in all 4,149 actively normalized three-bin presentations with capacities at most twelve ... and stops at a blocked pair exactly when the pair is blocked." | `check_v6_sections_3_6.py` | `CHECK_V6_REPORT.md` | 4,149 presentations (1,010 with largest capacity at most 8, 3,139 with largest capacity 9 to 12), 7,464,639 pairs; every unblocked pair joined, every blocked pair stopped at the right place |
| "An exhaustive computation over the 318 presentations of order at most thirteen with a proper sum and with three bins and capacities at most five, four bins and capacities at most three, or five bins and capacities at most two, counted up to the order of the bins, found every length between the shortest and the longest path at each of their 7,009 pairs of vertices." | `path_lengths.py` | `path_lengths_output.txt` | 318 graphs (231, 67 and 20 with three, four and five bins); 7,009 pairs; no missing length |

## Running them

```bash
python3 hamilton_ends.py --workers 8       # a few seconds
python3 path_lengths.py --workers 8        # under a second
python3 check_v6_sections_3_6.py --limit 12 --workers 8
python3 crosscheck_dfs.py                  # about 40 seconds
```

The first two print one line per graph and a summary ending `RESULT: PASS`. Both use an exhaustive
dynamic program over vertex subsets: for a fixed start vertex, `reach[mask]` is the set of possible
last vertices of paths that visit exactly the vertices in `mask`. This finds every simple path, so
`hamilton_ends.py` decides Hamilton-path existence for every pair and `path_lengths.py` finds every
attainable length. The first program tests blocked pairs by Definitions 2.4 to 2.6 as printed:
corridor pairs by the rows of the three views, exceptional pairs by permutations of the
coordinates and the complement map onto Table 1. `crosscheck_dfs.py` recomputes the length sets of
`path_lengths.py` by a plain depth-first enumeration of all simple paths, on all 318 presentations, and
compares them pair by pair (`crosscheck_dfs_output.txt`: 7,009 pairs, no mismatch).

`check_v6_sections_3_6.py` writes its results under `data/` beside itself; that folder is not in
the repository, so the data folders the report names appear only after a run. Its default range
(`--limit 22`) also samples 40 pairs per graph for capacities from 13 to 22, as described in its
report. The report was written for the draft of December 27, 2026; its lemma numbers are those of
that draft, which differ from the paper's as follows: its Lemma 6.1 (strips) is the paper's Lemma
2.9, and its Lemmas 6.2, 6.3, 6.4 and 6.5 are the paper's Lemmas 6.1, 6.2, 6.3 and 6.4. Its line
numbers refer to that draft's source. The program checks the constructions, not their numbering,
and no construction changed.

## Rerun of December 28, 2026

All three were run on Draft v7. `hamilton_ends.py` and `path_lengths.py` gave the outputs in this
folder. `check_v6_sections_3_6.py --limit 12 --workers 8`, run from a directory without the
manuscript, completed in 42 seconds and reproduced the report's counts for capacities at most
twelve: 1,010 presentations with 448,209 pairs and 446,838 constructed paths, and 3,139
presentations with 7,016,430 pairs and 7,013,946 constructed paths. The 1,371 and 2,484 pairs left
over are exactly the blocked pairs (1,347 + 24 and 2,484 corridor pairs, as in the report).
