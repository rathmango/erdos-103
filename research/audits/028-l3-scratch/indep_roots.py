# Independent recomputation (auditor) of pools, compat pairs, clique counts, canonical counts,
# and the ISA 6.1 pruned search (count rule + irreparable symmetry rule), from ISA.md Section 2 / 6.1.
import sys, time, json

SIZES = {
    12: dict(U=2**25, ny=8, L=133020603725856, k=10),
    10: dict(U=2**25, ny=8, L=145965703161741, k=8),
    13: dict(U=9 * 2**25, ny=9, L=9184044689683951, k=11),
}

def gap1(a0, a1, b0, b1):
    return max(0, a0 - b1, b0 - a1)

def reach1(a0, a1, b0, b1):
    return max(a1 - b0, b1 - a0)

def compat(P, Q, U, L):
    g = gap1(P[0], P[1], Q[0], Q[1]) ** 2 + gap1(P[2], P[3], Q[2], Q[3]) ** 2
    r = reach1(P[0], P[1], Q[0], Q[1]) ** 2 + reach1(P[2], P[3], Q[2], Q[3]) ** 2
    return g <= U * U and r >= L

def run(n):
    p = SIZES[n]
    U, ny, L, k = p["U"], p["ny"], p["L"], p["k"]
    assert U % 4 == 0 and (7 * U) % (4 * ny) == 0 and (7 * U) % 8 == 0
    DX, DY, YMAX = U // 4, 7 * U // (4 * ny), 7 * U // 8
    assert ny * DY == 2 * YMAX
    out = dict(n=n, DX=DX, DY=DY, YMAX=YMAX, diag=DX * DX + DY * DY, L_minus_diag=L - (DX * DX + DY * DY))
    def box(c):
        ix, iy = divmod(c, ny)
        return (ix * DX, (ix + 1) * DX, -YMAX + iy * DY, -YMAX + (iy + 1) * DY)
    A0 = (0, 0, 0, 0)
    A1 = (U, U, 0, 0)
    valid = [c for c in range(4 * ny) if compat(box(c), A0, U, L) and compat(box(c), A1, U, L)]
    out["pool"] = valid
    out["excluded"] = [c for c in range(4 * ny) if c not in valid]
    m = len(valid)
    pos = {c: i for i, c in enumerate(valid)}
    rho1 = lambda c: ny * (3 - c // ny) + c % ny
    rho2 = lambda c: ny * (c // ny) + (ny - 1 - c % ny)
    rho3 = lambda c: rho1(rho2(c))
    for r in (rho1, rho2, rho3):
        assert all(r(c) in pos for c in valid)
        # preserve compat
        for a in valid:
            for b in valid:
                if a != b:
                    assert compat(box(a), box(b), U, L) == compat(box(r(a)), box(r(b)), U, L)
    cm = [0] * m
    npairs = 0
    for i in range(m):
        for j in range(i + 1, m):
            if compat(box(valid[i]), box(valid[j]), U, L):
                cm[i] |= 1 << j
                cm[j] |= 1 << i
                npairs += 1
    # self-compat check: a cell never compatible with itself
    out["self_compat_any"] = any(compat(box(c), box(c), U, L) for c in valid)
    out["compat_pairs"] = npairs
    g = [[pos[r(valid[i])] for i in range(m)] for r in (rho1, rho2, rho3)]
    def img(mask, gi):
        r = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            mm ^= lsb
            r |= 1 << gi[v]
        return r
    def minlex(mask):
        for gi in g:
            im = img(mask, gi)
            if im != mask:
                d = im ^ mask
                if not (mask & (d & -d)):
                    return False
        return True
    def minlex_cells(mask):
        # independent: sorted cell-id tuples, lexicographic minimum of the orbit
        cells = sorted(valid[v] for v in range(m) if mask >> v & 1)
        t0 = tuple(cells)
        for r in (rho1, rho2, rho3):
            if tuple(sorted(r(c) for c in cells)) < t0:
                return False
        return True
    # plain enumeration of all k-cliques (increasing order), no pruning
    total = 0
    canon = set()
    orb = {1: 0, 2: 0, 4: 0}
    def enum(mask, depth, avail):
        nonlocal total
        if depth == k:
            total += 1
            if minlex(mask):
                canon.add(mask)
                stab = 1 + sum(img(mask, gi) == mask for gi in g)
                orb[4 // stab] += 1
            return
        a = avail
        while a:
            lsb = a & -a
            v = lsb.bit_length() - 1
            a ^= lsb
            enum(mask | lsb, depth + 1, a & cm[v])
    t = time.time()
    enum(0, 0, (1 << m) - 1)
    out["total_cliques"] = total
    out["canonical"] = len(canon)
    out["orbits_N1_N2_N4"] = [orb[1], orb[2], orb[4]]
    out["burnside_ok"] = orb[1] + 2 * orb[2] + 4 * orb[4] == total
    out["orbit_count"] = orb[1] + orb[2] + orb[4]
    out["t_enum"] = round(time.time() - t, 1)
    # ISA 6.1 pruned search, rules 1 and 2, exactly as written
    nodes = 0
    leaves = set()
    def symp(M, v):
        for gi in g:
            Mt = img(M, gi)
            E = (Mt & ~M) & ((1 << v) - 1)
            if E:
                e = (E & -E).bit_length() - 1
                if ((M & ~Mt) & ((1 << e) - 1)) == 0:
                    return True
        return False
    def children(P, d, avail):
        nonlocal nodes
        nodes += 1
        need = k - d
        if need == 0:
            leaves.add(P)
            return
        tmp = avail
        while bin(tmp).count("1") >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & cm[v]
            if bin(nxt).count("1") < need - 1:
                continue
            M = P | lsb
            if symp(M, v):
                continue
            children(M, d + 1, nxt)
    t = time.time()
    children(0, 0, (1 << m) - 1)
    out["pruned_nodes"] = nodes
    out["pruned_leaves"] = len(leaves)
    out["pruned_leaves_eq_canonical"] = leaves == canon
    out["t_pruned"] = round(time.time() - t, 1)
    # cross-check min_lex in cell-id space (sorted tuples) on all canonical and on all leaves
    if n != 13:
        allc = []
        def enum2(mask, depth, avail):
            if depth == k:
                allc.append(mask); return
            a = avail
            while a:
                lsb = a & -a; v = lsb.bit_length() - 1; a ^= lsb
                enum2(mask | lsb, depth + 1, a & cm[v])
        enum2(0, 0, (1 << m) - 1)
        out["minlex_cellspace_agrees_all"] = all(minlex(x) == minlex_cells(x) for x in allc)
    else:
        import random
        random.seed(1)
        sample = random.sample(sorted(canon), 20000)
        out["minlex_cellspace_agrees_sample_canon"] = all(minlex_cells(x) for x in sample)
    return out

if __name__ == "__main__":
    res = {}
    for n in [int(a) for a in sys.argv[1:]] or [12, 10, 13]:
        r = run(n)
        print(json.dumps(r))
        sys.stdout.flush()
