import sys, re, json, struct, shutil
sys.path.insert(0, 'gen_n10_12_13')
import emulate as E
from pathlib import Path
OUT = Path('l3_scratch/adv'); B = Path('gen_n10_12_13/build/n13_l3a')
env = E.Env(json.loads((B/'env.json').read_text()))
cores = E.read_cores_bin(B/'cores.bin')
segs = E.read_root_bin(B/'root.bin', 13)
stream = list(segs[0][2])
cases = []   # (file, name, expect_lean, emulator verdict, description)

def lit(ws):
    assert len(ws) <= 48
    v = sum(w << (60*i) for i, w in enumerate(ws))
    return f"(.lit1 (nat_lit {v}))"
def code(ws):
    parts = [lit(ws[i:i+48]) for i in range(0, len(ws), 48)] or ["Code.empty"]
    t = parts[0]
    for p in parts[1:]: t = f"(Code.node2 {t} {p})"
    return t
def core_term(cells, ws): return "⟨[" + ", ".join(f"pl{c}" for c in cells) + "], " + code(ws) + "⟩"
def emu_core(cells, ws):
    q = len(cells)
    if not (1 <= q <= env.k) or list(cells) != sorted(set(cells)) or any(not 0 <= c < env.m for c in cells):
        return "REJECT(cells)"
    key = [x for c in cells for x in env.cells[c]]
    try:
        E.run_chunk(env, key, [], ws, None, None, trace=False, core_q=q)
        return "ACCEPT"
    except E.Reject as ex:
        return "REJECT(" + str(ex)[:60] + ")"
    except Exception as ex:
        return "ERROR(" + type(ex).__name__ + ")"

HDR = """module

public import N13Replay.Pool
public import N101213CoreVM

namespace L3Adv
open N101213VM N101213CoreVM N13Replay
public section
"""
# ---------- core cases ----------
c39, w39 = cores[39]; w39 = list(w39)
core_cases = []
core_cases.append(("ctrl_core39", "control: core 39 re-encoded by the auditor", list(c39), w39, True))
m = list(w39); m[0] ^= (1 << 20)
core_cases.append(("A1_body_bitflip", "core 39, word 0 (NARROW) bit 20 flipped", list(c39), m, False))
m = list(w39); m[13] += (1 << 12)
core_cases.append(("A1b_fterm_weight", "core 39, word 13 (FTERM) weight w+1", list(c39), m, None))
m = list(w39); m[14] -= (1 << 12)*(134217728-1)
core_cases.append(("A1c_fterm_weight_1", "core 39, word 14 (FTERM) weight 2^27 -> 1", list(c39), m, None))
m = list(w39); m[2] += (1 << 17)
core_cases.append(("A1d_narrow_k_plus1", "core 39, word 2 (NARROW) witness k+1", list(c39), m, None))
core_cases.append(("A2_cell_replaced", "core 39, cell 15 -> 16 (still sorted)", [3, 12, 16, 20], w39, None))
core_cases.append(("A3_cells_reordered", "core 39, cells 3, 12 exchanged", [12, 3, 15, 20], w39, False))
EMPTY_03 = 3 + 8*(0 + 2*0 + 32*3)
core_cases.append(("A4a_empty_slot_q2", "core [1], body EMPTY gap i=0 j=3 (slot q+2, outside the core box)", [1], [EMPTY_03], False))
EMPTY_02 = 3 + 8*(0 + 2*0 + 32*2)
core_cases.append(("A4a_ctrl_empty_in_box", "core [1], body EMPTY gap i=0 j=2 (inside the box; must fail: cell 1 is feasible)", [1], [EMPTY_02], False))
FT = lambda i, j, t, w: 4 + 8*((2*(i*13+j)+t) + 512*w)
core_cases.append(("A4b_fterm_slot_q2", "core [1], body FTERM upper i=0 j=3 w=1, FFIN", [1], [FT(0, 3, 1, 1), 5], False))
core_cases.append(("A4c_local_in_body", "core [1], body LOCAL word", [1], [7], False))
core_cases.append(("A4d_cone_in_body", "core [1], body CONE word (fields 0)", [1], [6 + 8*(1 << 3)], False))
core_cases.append(("A4e_delegate_in_body", "core [1], body CTRL/DELEGATE", [1], [2], False))
core_cases.append(("A4f_q_above_k", "12 cells 0..11 (> k = 11) with the body of core 39", list(range(12)), w39, False))
core_cases.append(("A4g_empty_cells", "no cells, body EMPTY gap i=0 j=1", [], [3 + 8*(32*1)], False))
lines = [HDR]
for name, desc, cells, ws, exp in core_cases:
    lines.append(f"/-- {desc} -/")
    lines.append(f"@[expose] public def {name} : Core :=\n  {core_term(cells, ws)}")
    ev = emu_core(cells, ws)
    cases.append(("AdvCore.lean", name, exp, ev, desc))
for name, desc, cells, ws, exp in core_cases:
    lines.append(f"#eval! coreOK env13 {name}")
# bound demonstration: the malicious body with point bound 13 instead of q + 2
lines.append("/-- the A4a body run with point bound n = 13 instead of q + 2 = 3 -/")
lines.append("#eval! vmAccepted (runCoreCode 13 ⟨13, env13.geo.U2, env13.geo.L⟩ (.lit1 (nat_lit %d))\n"
             "  (VM.run (coreState env13 [pl1]) (coreState env13 [pl1]) [] []))" % EMPTY_03)
lines.append("/-- the A4b body run with point bound n = 13 instead of q + 2 = 3 -/")
lines.append("#eval! vmAccepted (runCoreCode 13 ⟨13, env13.geo.U2, env13.geo.L⟩ %s\n"
             "  (VM.run (coreState env13 [pl1]) (coreState env13 [pl1]) [] []))" % code([FT(0, 3, 1, 1), 5]))
for name, desc, cells, ws, exp in core_cases:
    if exp is True:
        lines.append(f"theorem {name}_ok : coreOK env13 {name} = true := by decide +kernel")
    elif exp is False:
        lines.append(f"theorem {name}_rej : coreOK env13 {name} = false := by decide +kernel")
lines.append("end\nend L3Adv\n")
(OUT/'AdvCore.lean').write_text("\n".join(lines))

# ---------- segment cases on s0 ----------
src = Path('N13Replay/S0.lean').read_text()
i = src.index('@[expose] public def s0 : CSeg :=') + len('@[expose] public def s0 : CSeg :=')
j = src.index('public theorem seg0')
s0 = ' '.join(src[i:j].split())
stmt = ' '.join(src[j:src.index(':=', j)].split())
pq = re.search(r'csegOK env13 coreTab (\(nat_lit \d+\)) (\(nat_lit \d+\)) (\(nat_lit \d+\)) (\(nat_lit \d+\)) s0', stmt).groups()
def balanced(s, k):
    d = 0
    for x in range(k, len(s)):
        if s[x] == '(': d += 1
        elif s[x] == ')':
            d -= 1
            if d == 0: return x + 1
items = []; k = 0
while True:
    mc = re.compile(r'\(\.close \(nat_lit \w+\)\)|\(\.leaf ').search(s0, k)
    if not mc: break
    e = balanced(s0, mc.start()); items.append(s0[mc.start():e]); k = e
print("s0 items:", len(items), "closes:", sum(1 for x in items if x.startswith('(.close')))
def nest(xs):
    t = xs[-1]
    for x in reversed(xs[:-1]): t = f"(.node {x} {t})"
    return t
def word(it): return int(re.match(r'\(\.close \(nat_lit (\w+)\)\)', it).group(1), 0)
def setword(it, w): return f"(.close (nat_lit {hex(w)}))"
closes = [x for x, it in enumerate(items) if it.startswith('(.close')]
leaves = [x for x, it in enumerate(items) if it.startswith('(.leaf')]
assert [word(items[x]) for x in closes] == stream[:len(closes)], "close words != stream prefix"
seg_cases = [("ctrl_s0", "control: s0 re-nested by the auditor", list(items), True, None)]
m = list(items); m[closes[0]] = setword(m[closes[0]], word(items[closes[0]]) + 128)
st = list(stream); st[0] += 128
seg_cases.append(("A5_core_id_plus1", "s0 first CORE word: id 0 -> 1", m, False, st))
m = list(items); m[closes[0]] = setword(m[closes[0]], word(items[closes[0]]) + 32)
st = list(stream); st[0] += 32
seg_cases.append(("A6a_t_0_to_1", "s0 first CORE word: t 0 -> 1", m, False, st))
m = list(items); m[closes[0]] = setword(m[closes[0]], word(items[closes[0]]) + 96)
st = list(stream); st[0] += 96
seg_cases.append(("A6b_t_0_to_3", "s0 first CORE word: t 0 -> 3", m, False, st))
m = list(items); m[0], m[1] = m[1], m[0]
st = list(stream); st[0], st[1] = st[1], st[0]
seg_cases.append(("A7a_close_swapped", "s0 items 0 and 1 (both close) exchanged", m, False, st))
fl = leaves[0]
m = list(items); it0 = m.pop(0); m.insert(fl, it0)   # close item 0 moved after the first leaf item
nb = sum(1 for x in closes if x < fl)                 # close words before the first leaf
st = list(stream); w0 = st.pop(0); st.insert(nb - 1, w0)
seg_cases.append(("A7b_close_moved", f"s0 close item 0 moved behind the first leaf item (item {fl})", m, False, st))
l0, l1 = leaves[0], leaves[1]
def leafparts(it):
    mm = re.match(r'\(\.leaf (\(nat_lit \w+\)) (\[.*?\]) (.*)\)$', it)
    return mm.groups()
a = leafparts(items[l0]); b_ = leafparts(items[l1])
m = list(items); m[l0] = f"(.leaf {a[0]} {b_[1]} {b_[2]})"; m[l1] = f"(.leaf {b_[0]} {a[1]} {a[2]})"
seg_cases.append(("A8_leaf_chunks_swapped", f"s0 chunks of leaf items {l0} and {l1} exchanged", m, False, None))
m = list(items); m[l0] = f"(.leaf {a[0]} {a[1]} {b_[2]})"
seg_cases.append(("A8b_leaf_chunk_dup", f"s0 leaf item {l0} carries the chunk of leaf item {l1}", m, False, None))
L = ["""module

public import N13Replay.S0

namespace L3Adv
open N101213VM N101213CoreVM N13Replay
public section
"""]
for name, desc, its, exp, st in seg_cases:
    L.append(f"/-- {desc} -/\n@[expose] public def {name} : CSeg :=\n  {nest(its)}")
for name, desc, its, exp, st in seg_cases:
    rel = "true" if exp else "false"
    L.append(f"theorem {name}_{'ok' if exp else 'rej'} : csegOK env13 coreTab {' '.join(pq)} {name} = {rel} := by\n  decide +kernel")
    cases.append(("AdvSeg.lean", name, exp, "pending" if st else "n/a", desc))
# chain end moved: s0 with its real items but end position of the previous event
L.append("end\nend L3Adv\n")
(OUT/'AdvSeg.lean').write_text("\n".join(L) + "\n")
# emulator copies for stream mutations
for name, desc, its, exp, st in seg_cases:
    if st is None: continue
    d = Path(f'gen_n10_12_13/build/n13_l3{name.split("_")[0].lower()}')
    d.mkdir(exist_ok=True)
    for f in ('env.json', 'cores.bin'): shutil.copyfile(B/f, d/f)
    pre, box, _ = segs[0]
    data = struct.pack('<I', 1) + struct.pack('<I', len(pre)) + struct.pack(f'<{len(pre)}I', *pre) + \
        struct.pack(f'<{4*13}I', *box) + struct.pack('<I', len(st)) + struct.pack(f'<{len(st)}Q', *st)
    (d/'root.bin').write_bytes(data)
    print("emulator copy", d, name)
# sanity: re-serialising the unmodified stream reproduces root.bin
pre, box, _ = segs[0]
data = struct.pack('<I', 1) + struct.pack('<I', len(pre)) + struct.pack(f'<{len(pre)}I', *pre) + \
    struct.pack(f'<{4*13}I', *box) + struct.pack('<I', len(stream)) + struct.pack(f'<{len(stream)}Q', *stream)
print("root.bin re-serialisation identical:", data == (B/'root.bin').read_bytes())
json.dump(cases, open(OUT/'cases.json', 'w'), indent=1)
for c in cases: print(c)
