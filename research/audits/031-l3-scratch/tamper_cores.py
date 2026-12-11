import re
D='scratch/tamper_n13_regen_b1000/'
def parse(f):
    t=open(D+f+'.lean').read(); t=re.sub(r'/-.*?-/','',t,flags=re.S)
    out=[]
    for m in re.finditer(r'\.leaf ⟨\[(.*?)\], \(\.(lit1|lit4) (.*?)\)⟩', ' '.join(t.split())):
        cells=[c.strip() for c in m.group(1).split(',')]
        lits=re.findall(r'hex_pack!\[(.*?)\]|\(nat_lit (\d+)\)', m.group(3))
        words=[]
        for hx, nlit in lits:
            v=int(''.join(re.findall(r'"([0-9a-fA-F]*)"', hx)),16) if hx else int(nlit)
            ws=[]
            while v: ws.append(v % (1<<60)); v >>= 60
            words.append(ws)
        out.append((cells, m.group(2), words))
    thm=' '.join(t[t.index('public theorem t'):].split())
    return out, thm
c, ct = parse('control_core')
print('control:', c[0][0], c[0][1], [len(w) for w in c[0][2]])
for f in ['core_body_word','core_body_dropped_word','core_body_ctrl_word','core_cell_replaced','core_cells_unsorted','core_cell_record_altered']:
    x, xt = parse(f)
    cells_c, k_c, w_c = c[0]; cells_x, k_x, w_x = x[0]
    wc=[w for ws in w_c for w in ws]; wx=[w for ws in w_x for w in ws]
    import difflib
    sm=difflib.SequenceMatcher(a=wc,b=wx,autojunk=False)
    wd=[(op[0],op[1],[hex(w) for w in wc[op[1]:op[2]]],[hex(w) for w in wx[op[3]:op[4]]]) for op in sm.get_opcodes() if op[0]!='equal']
    print(f"{f:26s} cells: {cells_c if cells_c!=cells_x else 'same'} -> {cells_x if cells_c!=cells_x else ''}  words: {wd}  stmt-same={xt==ct}")
t, tt = parse('control_table'); w, wt = parse('table_wrong_size')
print('table: control cores', [(a[0]) for a in t], 'mut cores same:', t==w)
import subprocess
print(subprocess.run(['diff','<(true)'],capture_output=True).returncode)
