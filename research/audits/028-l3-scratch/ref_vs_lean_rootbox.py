import sys, importlib.util
spec = importlib.util.spec_from_file_location("vec", "gpu_certified/phase1/verify_exact_cert.py")
vec = importlib.util.module_from_spec(spec); spec.loader.exec_module(vec)
P = {12: (2**25, 8, 133020603725856), 10: (2**25, 8, 145965703161741)}
for n, (U, ny, L) in P.items():
    k = n - 2
    hdr = dict(n=n, k_free=k, nx=4, ny=ny, U=U, U2=U*U, L_n=L, root_pre_sweeps=0)
    tot, canon, roots = vec.enumerate_canonical_roots_exact(hdr)
    DX, DY, YMAX = U//4, 7*U//(4*ny), 7*U//8
    # Lean cellBox transcription (xLo, xHi, yLo, yHi)
    cellBox = lambda c: (c//ny*DX, (c//ny+1)*DX, -YMAX + (c%ny)*DY, -YMAX + (c%ny+1)*DY)
    inv = {cellBox(c): c for c in range(4*ny)}
    lists = []
    ok = True
    for flat in roots:
        if flat[:8] != [0, 0, 0, 0, U, U, 0, 0]: ok = False
        C = [inv[tuple(flat[8+4*t: 12+4*t])] for t in range(k)]
        if any(C[i] >= C[i+1] for i in range(k-1)): ok = False
        # Lean rootBox: point t+2 in cellBox(C[t])
        if [x for c in C for x in cellBox(c)] != flat[8:]: ok = False
        lists.append(tuple(C))
    # Lean RootCells min_lex on cell ids (sorted tuples)
    r1 = lambda c: ny*(3-c//ny)+c%ny; r2 = lambda c: ny*(c//ny)+(ny-1-c%ny); r3 = lambda c: r1(r2(c))
    canon_ok = all(all(tuple(sorted(map(r, C))) >= C for r in (r1, r2, r3)) for C in lists)
    print(n, "roots", len(roots), "anchors+order+cellBox match:", ok, "all lists min_lex in cell space:", canon_ok,
          "distinct:", len(set(lists)) == len(lists))
