#!/usr/bin/env python3
"""Section 8, third computation: on every bounded-composition graph with a proper sum, at most
thirteen vertices, and three bins with capacities at most five, four bins with capacities at most
three, or five bins with capacities at most two, counted up to the order of the bins, every length
between the shortest and the longest path occurs at every pair of vertices (Theorem 1.5).

Definitions are the printed ones: vertices are integer vectors 0 <= x_i <= a_i (a_i >= 1) with sum
s, adjacent when y = x - e_i + e_j; s is proper when 0 < s < A. The length of a path is its number
of edges. For each start vertex, an exhaustive dynamic program over vertex subsets finds every
simple path (reach[mask] = the possible end vertices of paths from the start that visit exactly
`mask`), so for every pair {u, v} it gives the full set of lengths of paths from u to v.

"Counted up to the order of the bins": one capacity vector per multiset, a_1 <= ... <= a_d.
Standard library only. Usage:  python3 path_lengths.py [--workers N]
"""
import argparse
import itertools
import sys
from multiprocessing import Pool

FAMILIES = [(3, 5), (4, 3), (5, 2)]  # (number of bins, largest capacity)
MAX_ORDER = 13


def vertices(a, s):
    return [x for x in itertools.product(*(range(c + 1) for c in a)) if sum(x) == s]


def adjacent(x, y):
    diff = sorted(p - q for p, q in zip(x, y))
    return diff[0] == -1 and diff[-1] == 1 and all(d == 0 for d in diff[1:-1])


def graphs():
    out = []
    for d, cmax in FAMILIES:
        for a in itertools.combinations_with_replacement(range(1, cmax + 1), d):
            A = sum(a)
            for s in range(1, A):
                if len(vertices(a, s)) <= MAX_ORDER:
                    out.append((a, s))
    return out


def length_sets(V):
    """{(p, q): bitmask of the lengths of the paths from V[p] to V[q]} for p < q."""
    n = len(V)
    adj = [0] * n
    for p in range(n):
        for q in range(n):
            if p != q and adjacent(V[p], V[q]):
                adj[p] |= 1 << q
    lengths = {}  # (p, q) with p < q -> bitmask of lengths
    for st in range(n):
        reach = [0] * (1 << n)
        reach[1 << st] = 1 << st
        found = [0] * n
        bit = 1 << st
        for mask in range(1 << n):
            r = reach[mask]
            if not r or not (mask & bit):
                continue
            k = bin(mask).count("1") - 1  # edges of a path visiting `mask`
            rr = r
            while rr:
                low = rr & -rr
                rr ^= low
                found[low.bit_length() - 1] |= 1 << k
            while r:
                low = r & -r
                e = low.bit_length() - 1
                r ^= low
                nxt = adj[e] & ~mask
                while nxt:
                    lv = nxt & -nxt
                    nxt ^= lv
                    reach[mask | lv] |= lv
        for q in range(st + 1, n):
            lengths[(st, q)] = found[q]
    return lengths


def check(g):
    a, s = g
    V = vertices(a, s)
    n = len(V)
    lengths = length_sets(V)
    gaps = []
    for (p, q), m in lengths.items():
        if m == 0:
            gaps.append((V[p], V[q], "no path"))
            continue
        lo = (m & -m).bit_length() - 1
        hi = m.bit_length() - 1
        if m != ((1 << (hi + 1)) - 1) ^ ((1 << lo) - 1):
            gaps.append((V[p], V[q], bin(m)))
    return dict(a=a, s=s, n=n, pairs=len(lengths), gaps=gaps)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    G = graphs()
    with Pool(args.workers) as pool:
        rows = pool.map(check, G, chunksize=1)
    assert len(rows) == len(G), "a worker dropped rows"
    for r in sorted(rows, key=lambda r: (len(r["a"]), r["a"], r["s"])):
        print("d=%d a=%-16s s=%-2d n=%-2d pairs=%-3d %s" % (
            len(r["a"]), r["a"], r["s"], r["n"], r["pairs"],
            "OK" if not r["gaps"] else "GAP %s" % r["gaps"][:3]))
    print()
    for d, cmax in FAMILIES:
        sub = [r for r in rows if len(r["a"]) == d]
        print("d=%d, capacities at most %d: %d graphs, %d pairs" % (
            d, cmax, len(sub), sum(r["pairs"] for r in sub)))
    bad = [r for r in rows if r["gaps"]]
    print("graphs: %d; unordered pairs of distinct vertices: %d" % (
        len(rows), sum(r["pairs"] for r in rows)))
    print("graphs with a missing length: %d" % len(bad))
    print("RESULT: %s" % ("PASS" if not bad else "FAIL"))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
