#!/usr/bin/env python3
"""Section 8, first computation: on every actively normalized three-bin presentation with at most
sixteen vertices, the pairs that are not the ends of a Hamilton path are exactly the blocked pairs.

Everything is taken from the printed definitions, not from the proofs:
  * Gamma(a, s): vertices are integer vectors 0 <= x_i <= a_i with sum s; x ~ y when y = x - e_i + e_j.
  * proper: 0 < s < A, where A = sum(a).
  * actively normalized (Section 2, before Lemma 2.1's subsection): with
    lambda_i = max(0, s - (A - a_i)), the presentation is normalized when min(a_i, s) - lambda_i = a_i
    for every i, that is, a_i <= s and a_i <= A - s.
  * corridor pair (Definition 2.4): for some row coordinate i and some t with t0 < t < t1, the row
    R_t = {x : x_i = t} is exactly {u, v}; t0 and t1 are the least and greatest values of x_i.
  * exceptional pair (Definition 2.5): active normalization, then a permutation of the coordinates
    and possibly the complement map x -> a - x, carries (a, s) onto a presentation of Table 1 and
    the pair onto a listed pair.
  * blocked (Definition 2.6): corridor or exceptional.

Hamilton paths are found by exhaustive dynamic programming over vertex subsets (no heuristics):
reach[mask] is the set of end vertices of paths from a fixed start that visit exactly `mask`.

Each order of the bins is a separate presentation. Standard library only. Usage:
    python3 hamilton_ends.py [--max-order 16] [--workers N]
"""
import argparse
import itertools
import sys
from multiprocessing import Pool

TABLE1 = {  # Table 1: presentation -> listed pairs (digit strings in coordinate order)
    ((2, 2, 2), 2): [("002", "110"), ("020", "101"), ("200", "011")],
    ((2, 2, 4), 4): [("013", "121"), ("103", "211")],
    ((2, 3, 3), 3): [("102", "120")],
    ((3, 3, 3), 3): [("012", "210"), ("021", "201"), ("102", "120")],
}


def vertices(a, s):
    return [x for x in itertools.product(*(range(c + 1) for c in a)) if sum(x) == s]


def adjacent(x, y):
    diff = sorted(p - q for p, q in zip(x, y))
    return diff[0] == -1 and diff[-1] == 1 and all(d == 0 for d in diff[1:-1])


def normalized(a, s):
    A = sum(a)
    return all(c <= s and c <= A - s for c in a)


def corridor_pairs(a, s, V):
    out = set()
    for i in range(3):
        vals = [x[i] for x in V]
        t0, t1 = min(vals), max(vals)
        for t in range(t0 + 1, t1):
            row = [x for x in V if x[i] == t]
            if len(row) == 2:
                out.add(frozenset(row))
    return out


def exceptional_pairs(a, s, V):
    """Definition 2.5, applied literally. (a, s) here is already actively normalized, so active
    normalization is the identity; try the six permutations, with and without the complement."""
    out = set()
    A = sum(a)
    for perm in itertools.permutations(range(3)):
        for comp in (False, True):
            b = tuple(a[p] for p in perm)
            t = A - s if comp else s

            def image(x):
                y = tuple(x[p] for p in perm)
                return tuple(bi - yi for bi, yi in zip(b, y)) if comp else y

            if (b, t) not in TABLE1:
                continue
            listed = {frozenset(tuple(int(c) for c in w) for w in pair) for pair in TABLE1[(b, t)]}
            for u, v in itertools.combinations(V, 2):
                if frozenset((image(u), image(v))) in listed:
                    out.add(frozenset((u, v)))
    return out


def hamilton_end_pairs(V):
    """All unordered pairs {u, v} that are the two ends of a Hamilton path."""
    n = len(V)
    adj = [0] * n
    for p in range(n):
        for q in range(n):
            if p != q and adjacent(V[p], V[q]):
                adj[p] |= 1 << q
    full = (1 << n) - 1
    pairs = set()
    for st in range(n):
        reach = [0] * (1 << n)
        reach[1 << st] = 1 << st
        bit = 1 << st
        for mask in range(1 << n):
            r = reach[mask]
            if not r or not (mask & bit):
                continue
            while r:
                low = r & -r
                e = low.bit_length() - 1
                r ^= low
                nxt = adj[e] & ~mask
                while nxt:
                    lv = nxt & -nxt
                    nxt ^= lv
                    reach[mask | lv] |= lv
        ends = reach[full]
        for q in range(n):
            if q != st and ends >> q & 1:
                pairs.add(frozenset((V[st], V[q])))
    return pairs


def presentations(max_order):
    out = []
    for a in itertools.product(range(1, max_order), repeat=3):
        A = sum(a)
        for s in range(1, A):
            if not normalized(a, s):
                continue
            n = len(vertices(a, s))
            if n <= max_order:
                out.append((a, s))
    return out


def check(pres):
    a, s = pres
    V = vertices(a, s)
    all_pairs = {frozenset(p) for p in itertools.combinations(V, 2)}
    hp = hamilton_end_pairs(V)
    cor = corridor_pairs(a, s, V)
    exc = exceptional_pairs(a, s, V)
    blocked = cor | exc
    ok = (all_pairs - hp) == blocked
    return dict(a=a, s=s, n=len(V), pairs=len(all_pairs), hp=len(hp), corridor=len(cor),
                exceptional=len(exc), both=len(cor & exc), ok=ok)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-order", type=int, default=16)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    P = presentations(args.max_order)
    with Pool(args.workers) as pool:
        rows = pool.map(check, P, chunksize=1)
    assert len(rows) == len(P), "a worker dropped rows"
    bad = [r for r in rows if not r["ok"]]
    for r in sorted(rows, key=lambda r: (r["n"], r["a"], r["s"])):
        print("%-10s s=%-2d n=%-2d pairs=%-4d hamilton=%-4d corridor=%-3d exceptional=%d %s" % (
            r["a"], r["s"], r["n"], r["pairs"], r["hp"], r["corridor"], r["exceptional"],
            "OK" if r["ok"] else "MISMATCH"))
    tot = lambda k: sum(r[k] for r in rows)
    print()
    print("presentations (each order of the bins separately): %d" % len(rows))
    print("unordered pairs: %d; ends of a Hamilton path: %d; corridor: %d; exceptional: %d; both: %d"
          % (tot("pairs"), tot("hp"), tot("corridor"), tot("exceptional"), tot("both")))
    print("presentations with an exceptional pair: %d" % sum(1 for r in rows if r["exceptional"]))
    print("mismatches: %d" % len(bad))
    print("RESULT: %s" % ("PASS" if not bad else "FAIL"))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
