"""L3 adversarial generator for root-layer segments (auditor-written).

Parses N12Replay/S*.lean (segment terms, positions) and P*.lean (dependency keys), maps every
segment leaf to its root index (segments tile the leaf sequence in order), takes the root boxes
from the emulator's own root list (build/n12_b1000/roots.bin, written by emulate.py), and writes
a Lean file stating, for mutated segments, the verdict the emulator predicts.

Usage: python3 -B -I l3_scratch/tools/adv_seg.py OUT.lean
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "gen_n10_12_13"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import emulate as E  # noqa: E402
import adv  # noqa: E402


def match_paren(s, i, o="(", c=")"):
    assert s[i] == o
    d = 0
    for j in range(i, len(s)):
        if s[j] == o:
            d += 1
        elif s[j] == c:
            d -= 1
            if d == 0:
                return j
    raise ValueError


def leaves(seg_text):
    """List of (start, end, deps_text, code_text) for each `(.leaf DEPS CODE)` in order."""
    out = []
    for m in re.finditer(r"\(\.leaf\s", seg_text):
        st = m.start()
        en = match_paren(seg_text, st)
        inner = seg_text[m.end():en].strip()
        assert inner[0] == "["
        dj = match_paren(inner, 0, "[", "]")
        deps = inner[:dj + 1]
        code = inner[dj + 1:].strip()
        out.append((st, en + 1, deps, code))
    return out


def main():
    out = Path(sys.argv[1])
    env = E.Env(json.loads((ROOT / "gen_n10_12_13/build/n12_b1000/env.json").read_text()))
    k, n = env.k, env.n
    pfiles = sorted((ROOT / "N12Replay").glob("P*.lean"), key=lambda p: int(p.stem[1:]))
    for f in pfiles:
        adv.GLOBAL.update(adv.decls(f))
    sfiles = sorted((ROOT / "N12Replay").glob("S*.lean"), key=lambda p: int(p.stem[1:]))
    segs = {}
    pos = {}
    for f in sfiles:
        text = f.read_text()
        for name, body in adv.decls(f).items():
            if re.fullmatch(r"s\d+", name):
                segs[int(name[1:])] = adv.def_rhs(body)
            m = re.match(r"public theorem seg(\d+) : segOK env12 \(nat_lit (\d+)\) \(nat_lit (\d+)\) s\d+",
                         body)
            if m:
                pos[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    nseg = len(segs)
    assert sorted(segs) == list(range(nseg)) and sorted(pos) == list(range(nseg))
    lv = {i: leaves(segs[i]) for i in range(nseg)}
    cum = [0]
    for i in range(nseg):
        cum.append(cum[-1] + len(lv[i]))
    data = (ROOT / "gen_n10_12_13/build/n12_b1000/roots.bin").read_bytes()
    rec = 5 * 4 * n
    roots = []
    for s in range(0, len(data), rec):
        roots.append([int.from_bytes(data[s + 5 * t:s + 5 * t + 5], "big", signed=True) + env.S
                      for t in range(4 * n)])
    print(f"segments {nseg}, leaves {cum[-1]}, roots.bin {len(roots)}")
    assert cum[-1] == len(roots)
    # chain consistency: p_{i+1} = q_i, p_0 = 0, q_last = 0
    assert pos[0][0] == 0 and pos[nseg - 1][1] == 0
    assert all(pos[i + 1][0] == pos[i][1] for i in range(nseg - 1))

    def emu(deps_text, code_text, box):
        key = box[8:]
        deps = adv.deps_keys(adv.resolve_deps(deps_text), k)
        words = adv.code_words(code_text)
        return adv.emu_verdict(env, key, deps, words)

    cases = []
    log = []
    # pick a segment with at least two leaves with different chunks, one with a nonempty deps
    chosen = None
    for i in range(nseg):
        L = lv[i]
        idx = [j for j, l in enumerate(L) if l[2] != "[]"]
        if idx and len({(l[2], l[3]) for l in L}) >= 2 and len(L) >= 3:
            chosen = i
            break
    i = chosen
    L = lv[i]
    s = segs[i]
    p, q = pos[i]
    log.append(f"segment {i}: p={p} q={q}, {len(L)} leaves, root indices {cum[i]}..{cum[i + 1] - 1}")
    # control
    cases.append(("ctl", p, q, s, True))
    # (a) swap the first leaf with nonempty deps and a leaf with a different chunk
    a = next(j for j, l in enumerate(L) if l[2] != "[]")
    b = next(j for j, l in enumerate(L) if (l[2], l[3]) != (L[a][2], L[a][3]))
    lo, hi = sorted((a, b))
    ev = emu(L[hi][2], L[hi][3], roots[cum[i] + lo]) and emu(L[lo][2], L[lo][3], roots[cum[i] + hi])
    s_sw = (s[:L[lo][0]] + f"(.leaf {L[hi][2]} {L[hi][3]})" + s[L[lo][1]:L[hi][0]]
            + f"(.leaf {L[lo][2]} {L[lo][3]})" + s[L[hi][1]:])
    cases.append(("swap_leaves", p, q, s_sw, ev))
    log.append(f"  swap leaves {lo} and {hi} (root {cum[i] + lo} <-> {cum[i] + hi}): emulator={ev}")
    # (b) end position moved to the next segment's end (skips leaves)
    q2 = pos[i + 1][1]
    cases.append(("q_next_segment", p, q2, s, False))
    log.append(f"  q -> next segment's q {q2}: expected false (last emitted leaf is q)")
    # (c) resume one segment too late: start at q (the leaves of segment i then sit on later boxes)
    exp = (len(lv[i + 1]) == len(L)) and all(emu(L[j][2], L[j][3], roots[cum[i + 1] + j])
                                              for j in range(len(L)))
    cases.append(("p_shifted", q, pos[i + 1][1], s, exp))
    log.append(f"  p -> q (resume late), q -> next q: emulator-predicted={exp}")
    # (d) drop the last leaf: replace the last leaf by nothing is not expressible (Seg has no
    #     empty constructor); instead duplicate the first leaf in place of the last one
    last = len(L) - 1
    s_dup = s[:L[last][0]] + f"(.leaf {L[0][2]} {L[0][3]})" + s[L[last][1]:]
    ev = emu(L[0][2], L[0][3], roots[cum[i] + last])
    cases.append(("last_leaf_replaced_by_first", p, q, s_dup, ev))
    log.append(f"  last leaf's chunk replaced by the first leaf's chunk: emulator={ev}")
    # (e) a leaf's deps emptied (its DELEGATE targets no longer listed)
    s_nd = s[:L[a][0]] + f"(.leaf [] {L[a][3]})" + s[L[a][1]:]
    ev = emu("[]", L[a][3], roots[cum[i] + a])
    cases.append(("leaf_deps_emptied", p, q, s_nd, ev))
    log.append(f"  leaf {a} deps emptied: emulator={ev}")
    Lt = ["import N101213VM", "import N12Replay.P0", "import N12Replay.P1", "import N12Replay.P2",
          "import N12Replay.P3", "import N12Replay.P4", "import N12Replay.P5", "import N12Replay.P6",
          "import N12Replay.P7", "import N12Replay.P8", "import N12Replay.P9", "import N12Replay.P10",
          "import N12Replay.P11", "import N12Replay.P12", "import N12Replay.P13", "import N12Replay.P14",
          "", "open N101213VM N12Replay", "", "namespace L3AdvSeg", ""]
    for (name, pp, qq, ss, ev) in cases:
        Lt.append(f"def s_{name} : Seg :=\n {ss}")
        Lt.append(f"theorem t_{name} : segOK env12 (nat_lit {pp}) (nat_lit {qq}) s_{name} = "
                  f"{'true' if ev else 'false'} := by decide +kernel\n")
    Lt.append("end L3AdvSeg")
    out.write_text("\n".join(Lt) + "\n")
    print("\n".join(log))


if __name__ == "__main__":
    main()
