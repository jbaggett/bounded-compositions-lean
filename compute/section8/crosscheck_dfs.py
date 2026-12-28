#!/usr/bin/env python3
"""Cross-check of path_lengths.py by brute force.

For every graph of path_lengths.py with at most MAX_N vertices, list every simple path by
depth-first search and compare, for every pair of vertices, the set of lengths found with the set
computed by the subset dynamic program `length_sets` of path_lengths.py. Standard library only.
"""
import sys

from path_lengths import adjacent, graphs, length_sets, vertices

MAX_N = 13  # all graphs of path_lengths.py; about 40 seconds


def dfs_lengths(V):
    n = len(V)
    nbrs = [[q for q in range(n) if q != p and adjacent(V[p], V[q])] for p in range(n)]
    lengths = {}
    for st in range(n):
        found = [0] * n
        stack = [(st, 1 << st, 0)]
        while stack:
            v, mask, k = stack.pop()
            found[v] |= 1 << k
            for w in nbrs[v]:
                if not mask >> w & 1:
                    stack.append((w, mask | 1 << w, k + 1))
        for q in range(st + 1, n):
            lengths[(st, q)] = found[q]
    return lengths


def main():
    ngraphs = npairs = bad = 0
    for g in graphs():
        a, s = g[0], g[1]
        V = vertices(a, s)
        if len(V) > MAX_N:
            continue
        dp, bf = length_sets(V), dfs_lengths(V)
        ngraphs += 1
        npairs += len(dp)
        if dp != bf:
            bad += 1
            print("MISMATCH", a, s)
    print(f"graphs with at most {MAX_N} vertices: {ngraphs}; pairs: {npairs}; mismatches: {bad}")
    print("RESULT:", "PASS" if bad == 0 and ngraphs > 0 else "FAIL")
    return 0 if bad == 0 and ngraphs > 0 else 1


if __name__ == "__main__":
    sys.exit(main())
