"""Replay (reference functions) only the roots that contain "L" leaves; dump the contracted leaf boxes."""
import gzip, json, sys, importlib.util, time
spec = importlib.util.spec_from_file_location('refv', 'gpu_certified/phase1/verify_exact_cert.py')
ref = importlib.util.module_from_spec(spec); spec.loader.exec_module(ref)
cert = ref.strict_json_loads(gzip.open('proofs/n12_exact/n12_certificate.json.gz').read())
hdr = ref.verify_header_and_frames(cert)
t0 = time.time()
tot, canon, roots = ref.enumerate_canonical_roots_exact(hdr)
print('roots', len(roots), 'enum s', round(time.time() - t0, 1))
gt = cert['global_tree']; n = 12; U = hdr['U']; U2 = hdr['U2']; lo = hdr['L_n']
def has_L(nd):
    if type(nd) is int: return False
    if type(nd[0]) is str: return nd[0] == 'L'
    return has_L(nd[3]) or has_L(nd[4])
out = []
for k, nd in gt['nontrivial'].items():
    if not has_L(nd): continue
    stack = [(roots[int(k)], nd)]
    while stack:
        bs, nd = stack.pop()
        pts = ref.propagate_5sweep_flat(bs, n, lo, U2)
        if type(nd) is int: continue
        if type(nd[0]) is str:
            if nd[0] == 'L':
                ref.verify_local_flat(pts, n, hdr['frames'], nd[1], nd[2], U)
                out.append({'root': int(k), 'pts': pts, 'meta': nd[1], 'pi': nd[2]})
            continue
        idx, axis, cut = nd[0], nd[1], nd[2]; off = (idx << 2) + (axis << 1)
        l, r = pts[:], pts[:]; l[off + 1] = cut; r[off] = cut
        stack.append((r, nd[4])); stack.append((l, nd[3]))
print('L leaves', len(out), [(o['root'], o['meta']) for o in out])
json.dump(out, open('l3_scratch/lleaves.json', 'w'))
