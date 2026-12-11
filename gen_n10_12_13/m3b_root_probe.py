#!/usr/bin/env python3
"""M3b probe: root cells, pools, min_lex-canonical cliques and the pruned search.

Independent Python transcription of the definitions of `N101213Core/Cells.lean`,
`N101213Core/DFSRules.lean` and `N101213Core/RootCover.lean` (unshifted signed coordinates):

* cells, `BoxCompat`, `ValidCell`, `pool`, the V4 maps `rho1`, `rho2`, `rho3`, `poolMap`;
* `MinLex` (full-orbit min_lex test) and `SymPruned` (irreparable symmetry rule);
* the scan of ISA.md Section 6.1 (`Visit`): loop guard, count rule, symmetry rule.

For each size it reports the grid constants, the pool, the number of k-cliques of the
compatibility graph, the number of min_lex-canonical ones (counted by plain enumeration,
without the symmetry rule), and the number of nodes and leaves of the pruned search. It
checks that the leaves of the pruned search are exactly the canonical cliques.

The output is [L-PROBE]: it is not part of any Lean proof. Usage:

    python3 -B -I gen_n10_12_13/m3b_root_probe.py [--out gen_n10_12_13/results/m3b_root_probe.json]
"""
import argparse
import json
import sys

SIZES = [
    # n, U, ny, L
    (12, 2 ** 25, 8, 133020603725856),
    (10, 2 ** 25, 8, 145965703161741),
    (13, 9 * 2 ** 25, 9, 9184044689683951),
]


def gap1(a0, a1, b0, b1):
    return max(0, a0 - b1, b0 - a1)


def reach1(a0, a1, b0, b1):
    return max(a1 - b0, b1 - a0)


def popcount(x):
    return bin(x).count("1")


def setup(U, ny, L):
    assert U % 4 == 0 and (7 * U) % (4 * ny) == 0 and (7 * U) % 8 == 0
    DX, DY, YMAX = U // 4, 7 * U // (4 * ny), 7 * U // 8

    def box(c):
        ix, iy = divmod(c, ny)
        return (ix * DX, (ix + 1) * DX, -YMAX + iy * DY, -YMAX + (iy + 1) * DY)

    def compat(P, Q):
        g = gap1(P[0], P[1], Q[0], Q[1]) ** 2 + gap1(P[2], P[3], Q[2], Q[3]) ** 2
        r = reach1(P[0], P[1], Q[0], Q[1]) ** 2 + reach1(P[2], P[3], Q[2], Q[3]) ** 2
        return g <= U * U and r >= L

    a0, a1 = (0, 0, 0, 0), (U, U, 0, 0)
    pool = [c for c in range(4 * ny) if compat(box(c), a0) and compat(box(c), a1)]
    m = len(pool)
    masks = [
        sum(1 << w for w in range(m) if compat(box(pool[v]), box(pool[w]))) for v in range(m)
    ]
    assert all(not (masks[v] >> v) & 1 for v in range(m))
    assert all(((masks[v] >> w) & 1) == ((masks[w] >> v) & 1) for v in range(m) for w in range(m))

    def rho1(c):
        return ny * (3 - c // ny) + c % ny

    def rho2(c):
        return ny * (c // ny) + (ny - 1 - c % ny)

    def rho3(c):
        return rho1(rho2(c))

    idx = {c: i for i, c in enumerate(pool)}
    maps = [[idx[r(c)] for c in pool] for r in (rho1, rho2, rho3)]
    for g in maps:
        assert sorted(g) == list(range(m))
        assert all(
            ((masks[v] >> w) & 1) == ((masks[g[v]] >> g[w]) & 1) for v in range(m) for w in range(m)
        )
    consts = dict(DX=DX, DY=DY, YMAX=YMAX, diag=DX * DX + DY * DY, diag_lt_L=DX * DX + DY * DY < L)
    return consts, pool, masks, maps


def image(g, M):
    r, v = 0, 0
    while M:
        if M & 1:
            r |= 1 << g[v]
        M >>= 1
        v += 1
    return r


def min_lex(maps, C):
    for g in maps:
        G = image(g, C)
        if G != C:
            d = G ^ C
            if not (d & -d) & C:
                return False
    return True


def sym_pruned(maps, M, v):
    for g in maps:
        G = image(g, M)
        E = (G & ~M) & ((1 << v) - 1)
        if E:
            e = E & -E
            if (M & ~G) & (e - 1) == 0:
                return True
    return False


def run(n, U, ny, L):
    k = n - 2
    consts, pool, masks, maps = setup(U, ny, L)
    m = len(pool)
    st = dict(cliques=0, canonical=0, plain_nodes=0, dfs_nodes=0, dfs_leaves=0,
              dfs_leaves_not_canonical=0, count_rule_skips=0, symmetry_rule_skips=0)
    canonical = set()

    def plain(P, avail, d):
        st["plain_nodes"] += 1
        if d == k:
            st["cliques"] += 1
            if min_lex(maps, P):
                st["canonical"] += 1
                canonical.add(P)
            return
        need, tmp = k - d, avail
        while popcount(tmp) >= need:
            low = tmp & -tmp
            tmp &= ~low
            plain(P | low, tmp & masks[low.bit_length() - 1], d + 1)

    leaves = set()

    def dfs(P, avail, d):
        st["dfs_nodes"] += 1
        if d == k:
            st["dfs_leaves"] += 1
            leaves.add(P)
            if not min_lex(maps, P):
                st["dfs_leaves_not_canonical"] += 1
            return
        need, tmp = k - d, avail
        while popcount(tmp) >= need:
            low = tmp & -tmp
            v = low.bit_length() - 1
            tmp &= ~low
            nxt = tmp & masks[v]
            if popcount(nxt) < need - 1:
                st["count_rule_skips"] += 1
                continue
            if sym_pruned(maps, P | low, v):
                st["symmetry_rule_skips"] += 1
                continue
            dfs(P | low, nxt, d + 1)

    plain(0, (1 << m) - 1, 0)
    dfs(0, (1 << m) - 1, 0)
    assert st["dfs_leaves_not_canonical"] == 0
    assert leaves == canonical, "pruned search leaves differ from the canonical cliques"
    return dict(n=n, k=k, U=U, ny=ny, L=L, **consts, pool_size=m, pool=pool,
                compat_masks=masks, pool_maps=maps, compat_edges=sum(map(popcount, masks)) // 2,
                **st, leaves_equal_canonical=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    sys.setrecursionlimit(10000)
    res = []
    for n, U, ny, L in SIZES:
        r = run(n, U, ny, L)
        res.append(r)
        print(f"n={n} k={r['k']} pool={r['pool_size']} diag<L={r['diag_lt_L']} "
              f"cliques={r['cliques']} canonical={r['canonical']} dfs_nodes={r['dfs_nodes']} "
              f"dfs_leaves={r['dfs_leaves']}", flush=True)
    if args.out:
        with open(args.out, "w") as f:
            json.dump(dict(schema="erdos103_m3b_root_probe_v1", sizes=res), f, indent=1,
                      sort_keys=True)
            f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
