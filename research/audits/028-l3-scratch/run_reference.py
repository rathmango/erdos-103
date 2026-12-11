import sys, time, importlib.util
spec = importlib.util.spec_from_file_location("vec", "gpu_certified/phase1/verify_exact_cert.py")
vec = importlib.util.module_from_spec(spec); spec.loader.exec_module(vec)
P = {12: (2**25, 8, 133020603725856, 0), 10: (2**25, 8, 145965703161741, 0), 13: (9*2**25, 9, 9184044689683951, 2)}
for n in [int(a) for a in sys.argv[1:]]:
    U, ny, L, ps = P[n]
    hdr = dict(n=n, k_free=n-2, nx=4, ny=ny, U=U, U2=U*U, L_n=L, root_pre_sweeps=ps)
    t = time.time()
    tot, canon, roots = vec.enumerate_canonical_roots_exact(hdr)
    print(n, "total", tot, "canonical", canon, "roots", len(roots), "t", round(time.time()-t, 1))
    # first root box (flat): anchors then cells in increasing pool index
    print("  first root flat:", roots[0][:16], "...")
