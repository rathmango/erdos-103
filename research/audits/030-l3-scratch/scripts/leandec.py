# Minimal independent decoder for the emitted Code literals: hex_pack!["..",".."] -> words (60-bit, low first).
import re
HP = re.compile(r'hex_pack!\[((?:\s*"[0-9a-fA-F]+"\s*,?)+)\]')
def lits(text):
    out = []
    for m in HP.finditer(text):
        hx = ''.join(re.findall(r'"([0-9a-fA-F]+)"', m.group(1)))
        out.append(int(hx, 16))
    return out
def words_of_lit(v):
    ws = []
    while v:
        ws.append(v & ((1 << 60) - 1)); v >>= 60
    return ws
def words(text):
    ws = []
    for v in lits(text):
        ws.extend(words_of_lit(v))
    return ws
def lit_of_words(ws):
    v = 0
    for t, w in enumerate(ws): v |= w << (60 * t)
    return v
def hexpack(v, first=80, rest=110):
    h = format(v, 'x')
    parts = [h[:first]] + [h[i:i + rest] for i in range(first, len(h), rest)]
    return 'hex_pack![' + ', '.join(f'"{p}"' for p in parts if p) + ']'
OPS = {0: 'NARROW', 1: 'SPLIT', 2: 'CTRL', 3: 'EMPTY', 4: 'FTERM', 5: 'FFIN', 6: 'CONE', 7: 'LOCAL'}
def fld(w, off, b): return (w >> off) & ((1 << b) - 1)
def show(w):
    op = w & 7
    if op == 0: return f'NARROW s={fld(w,3,1)} e={fld(w,4,1)} r={fld(w,5,1)} i={fld(w,6,4)} j={fld(w,10,4)} kind={fld(w,14,3)} k={w>>17}'
    if op == 1: return f'SPLIT idx={fld(w,3,4)} ax={fld(w,7,1)} cut={fld(w,8,32)}'
    if op == 2: return f'CTRL sub={fld(w,3,2)}'
    if op == 3: return f'EMPTY sub={fld(w,3,1)} i={fld(w,4,4)} j={fld(w,8,4)}'
    if op == 4: return f'FTERM code={fld(w,3,9)} w={fld(w,12,32)}'
    if op == 5: return 'FFIN'
    if op == 6: return f'CONE a={fld(w,3,1)} wi={fld(w,4,4)} wj={fld(w,8,4)} hx={fld(w,12,22)-(1<<21)} hy={fld(w,34,22)-(1<<21)}'
    return f'LOCAL f={fld(w,3,3)} sx={fld(w,6,1)} sy={fld(w,7,1)} pi={[fld(w,8+4*s,4) for s in range(8)]}'
