"""L3 adversarial generator (auditor-written).

Extracts chunks from the packet's N12Replay/P*.lean text, mutates copies, asks the packet's
independent emulator (emulate.run_chunk) for its verdict on each mutated chunk, and writes a
non-module Lean file whose theorems state the *emulator's* verdict
(`verifyChunk env12 k d c = true/false` by `decide +kernel`).  The Lean file elaborates without
error iff the Lean VM agrees with the emulator on every case.

Usage: python3 -B -I l3_scratch/tools/adv.py OUT.lean
"""
import json
import random
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "gen_n10_12_13"))
import emulate as E  # noqa: E402

M60 = (1 << 60) - 1
DECL = re.compile(r"^(?:@\[expose\] public def|public theorem) (\w+)", re.M)
HEX = re.compile(r'hex_pack!\[((?:"[0-9a-fA-F]+",?\s*)+)\]')


def decls(path):
    text = path.read_text()
    ms = list(DECL.finditer(text))
    out = {}
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        body = text[m.start():end]
        out[m.group(1)] = body
    return out


def def_rhs(body):
    # "@[expose] public def k0 : Key :=\n <rhs>"
    return body.split(":=", 1)[1].strip()


def lit_val(s):
    return int("".join(re.findall(r'"([0-9a-fA-F]+)"', s)), 16)


def nat_tokens(rhs):
    """All Nat literal values (hex_pack or nat_lit) in textual order."""
    toks = []
    for m in re.finditer(r'hex_pack!\[((?:"[0-9a-fA-F]+",?\s*)+)\]|nat_lit (\d+)', rhs):
        toks.append(lit_val(m.group(1)) if m.group(1) else int(m.group(2)))
    return toks


def code_words(rhs):
    """Words of a Code literal tree in execution order (lit literals in textual order)."""
    words = []
    for v in nat_tokens(rhs):
        i = 0
        while v:
            words.append(v & M60)
            v >>= 60
            i += 1
        # trailing zero words are NOPs; the VM skips them
    return [w for w in words if w != 0]


def key_coords(rhs, k):
    ks = nat_tokens(rhs)
    assert len(ks) == 4, rhs[:200]
    pts = [ks[0] & ((1 << 128) - 1), ks[0] >> 128]
    for g in range(3):
        for t in range(4):
            pts.append((ks[1 + g] >> (128 * t)) & ((1 << 128) - 1))
    out = []
    for p in pts[:k]:
        out += [p & 0xFFFFFFFF, (p >> 32) & 0xFFFFFFFF, (p >> 64) & 0xFFFFFFFF, p >> 96]
    return out


GLOBAL = {}


def resolve_deps(rhs):
    """Replace key names in a dependency list by their literal key text."""
    names = re.findall(r"\bk\d+\b", rhs)
    out = rhs
    for nm in names:
        out = re.sub(r"\b%s\b" % nm, def_rhs(GLOBAL[nm]).replace("\\", "\\\\"), out, count=1)
    return out


def deps_keys(rhs, k):
    if rhs.strip() == "[]":
        return []
    parts = re.findall(r"⟨[^⟩]*⟩", rhs)
    return [key_coords(p, k) for p in parts]


def mutate_code_text(rhs, word_index, new_word):
    """Replace the word with global (nonzero-word) index `word_index` by `new_word`."""
    seen = 0
    pieces = []
    last = 0
    for m in re.finditer(r'hex_pack!\[((?:"[0-9a-fA-F]+",?\s*)+)\]|nat_lit (\d+)', rhs):
        v = lit_val(m.group(1)) if m.group(1) else int(m.group(2))
        ws = []
        x = v
        while x:
            ws.append(x & M60)
            x >>= 60
        nz = [i for i, w in enumerate(ws) if w != 0]
        if seen <= word_index < seen + len(nz):
            pos = nz[word_index - seen]
            ws[pos] = new_word
            nv = 0
            for i in reversed(range(len(ws))):
                nv = (nv << 60) | ws[i]
            pieces.append(rhs[last:m.start()])
            pieces.append(f"(nat_lit {nv})")
            last = m.end()
            pieces.append(rhs[last:])
            return "".join(pieces)
        seen += len(nz)
    raise ValueError("word index out of range")


def emu_verdict(env, key, deps, words):
    try:
        E.run_chunk(env, key, deps, words, trace=False)
        return True
    except E.Reject:
        return False
    except Exception as ex:  # malformed word decoding etc.: emulator rejects
        return False


def main():
    out = Path(sys.argv[1])
    env = E.Env(json.loads((ROOT / "gen_n10_12_13/build/n12_b1000/env.json").read_text()))
    k = env.k
    rnd = random.Random(20261211)
    cases = []  # (name, ktext, dtext, ctext, expected)
    log = []
    # pick chunks: P0 chunk 0 (no deps) and a chunk with deps from a later P file
    files = sorted((ROOT / "N12Replay").glob("P*.lean"), key=lambda p: int(p.stem[1:]))
    for f in files:
        GLOBAL.update(decls(f))
    chosen = []
    d0 = decls(files[0])
    chosen.append(("P0", 0, d0))
    for f in files[1:]:
        dd = decls(f)
        for name in dd:
            if name.startswith("d") and def_rhs(dd[name]).strip() != "[]":
                j = int(name[1:])
                chosen.append((f.stem, j, dd))
                break
        if len(chosen) >= 3:
            break
    for (fname, j, dd) in chosen:
        kt, dt, ct = (def_rhs(dd[f"k{j}"]), resolve_deps(def_rhs(dd[f"d{j}"])), def_rhs(dd[f"c{j}"]))
        key = key_coords(kt, k)
        deps = deps_keys(dt, k)
        words = code_words(ct)
        base = emu_verdict(env, key, deps, words)
        log.append(f"{fname} chunk {j}: {len(words)} words, {len(deps)} deps, emulator(control)={base}")
        cases.append((f"ctl_{fname}_{j}", kt, dt, ct, base))
        # A1: word mutations -- one witness decrement, one opcode/bit flip, random bit flips
        idx_narrow = [i for i, w in enumerate(words) if w & 7 == 0 and (w >> 17) > 0]
        muts = []
        if idx_narrow:
            i = idx_narrow[len(idx_narrow) // 2]
            muts.append(("narrow_k_minus_1", i, words[i] - (1 << 17)))
            muts.append(("narrow_kind_bit0", i, words[i] ^ (1 << 14)))
            muts.append(("narrow_e_flag", i, words[i] ^ (1 << 4)))
        for t in range(4):
            i = rnd.randrange(len(words))
            b = rnd.randrange(49)
            muts.append((f"rand_flip_w{i}_b{b}", i, words[i] ^ (1 << b)))
        last = len(words) - 1
        muts.append(("last_word_to_nop_payload", last, words[last] | (1 << 59)))
        for (mname, i, nw) in muts:
            w2 = list(words)
            w2[i] = nw
            ev = emu_verdict(env, key, deps, w2)
            ct2 = mutate_code_text(ct, i, nw)
            cases.append((f"{mname}_{fname}_{j}", kt, dt, ct2, ev))
            log.append(f"  {mname}: word {i} {words[i]:#x} -> {nw:#x}: emulator={ev}")
        # A2: dependency mutations
        if deps:
            # one coordinate of the first dependency key + 1 (in the Lean text: add 1 to k0 lowest
            # 32-bit field = x0 of point 2)
            m = re.search(r"⟨\s*\(?(hex_pack!\[(?:\"[0-9a-fA-F]+\",?\s*)+\]|nat_lit \d+)\)?", dt)
            tok = m.group(1)
            v = lit_val(tok) if tok.startswith("hex") else int(tok.split()[1])
            dt2 = dt[:m.start(1)] + f"(nat_lit {v + 1})" + dt[m.end(1):]
            deps2 = [list(deps[0])] + deps[1:]
            deps2[0][0] += 1
            ev = emu_verdict(env, key, deps2, words)
            cases.append((f"dep_key_plus1_{fname}_{j}", kt, dt2, ct, ev))
            log.append(f"  dep key x0(point 2)+1: emulator={ev}")
            ev = emu_verdict(env, key, [], words)
            cases.append((f"deps_dropped_{fname}_{j}", kt, "[]", ct, ev))
            log.append(f"  deps dropped: emulator={ev}")
            ev = emu_verdict(env, key, deps + [deps[0]], words)
            body = dt.strip()
            assert body.endswith("]")
            first = re.findall(r"⟨[^⟩]*⟩", dt)[0]
            dt3 = body[:-1] + ", " + first + "]"
            cases.append((f"deps_extra_{fname}_{j}", kt, dt3, ct, ev))
            log.append(f"  extra dependency appended: emulator={ev}")
        # root key coordinate + 1
        m = re.search(r"⟨\s*\(?(hex_pack!\[(?:\"[0-9a-fA-F]+\",?\s*)+\]|nat_lit \d+)\)?", kt)
        tok = m.group(1)
        v = lit_val(tok) if tok.startswith("hex") else int(tok.split()[1])
        kt2 = kt[:m.start(1)] + f"(nat_lit {v + 1})" + kt[m.end(1):]
        key2 = list(key)
        key2[0] += 1
        ev = emu_verdict(env, key2, deps, words)
        cases.append((f"root_key_plus1_{fname}_{j}", kt2, dt, ct, ev))
        log.append(f"  root key x0(point 2)+1: emulator={ev}")
    L = ["import N101213VM", "", "open N101213VM", "", "namespace L3Adv", ""]
    for (name, kt, dt, ct, ev) in cases:
        L.append(f"def k_{name} : Key :=\n {kt}")
        L.append(f"def d_{name} : List Key :=\n {dt}")
        L.append(f"def c_{name} : Code :=\n {ct}")
        L.append(f"theorem t_{name} : verifyChunk env12 k_{name} d_{name} c_{name} = "
                 f"{'true' if ev else 'false'} := by decide +kernel\n")
    L.append("end L3Adv")
    out.write_text("\n".join(L) + "\n")
    print("\n".join(log))
    print(f"cases: {len(cases)}; expected false: {sum(1 for c in cases if not c[4])}")


if __name__ == "__main__":
    main()
