import re, sys, glob, os
D = 'scratch/tamper_n13_regen_b1000'
def body(f):
    t = open(f).read()
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    return t
def items(t):
    t2 = t.replace('\n', ' ')
    out = []
    for m in re.finditer(r'\.close \(nat_lit (\w+)\)|\.leaf \(nat_lit (\w+)\) \[(.*?)\] (\((?:\.lit1|\.lit4|\.lit8|\.node2|\.node4|\.empty).*?\]\)+)', t2):
        if m.group(1): out.append(('close', int(m.group(1), 0)))
        else:
            code = re.sub(r'\s|"', '', m.group(4))
            out.append(('leaf', int(m.group(2), 0), m.group(3).strip(), code))
    return out
def thm(t):
    m = re.search(r'theorem t\s*:\s*(.*?):=', t, re.S)
    return ' '.join(m.group(1).split()) if m else None
ctrl = body(f'{D}/control_segment.lean'); ci = items(ctrl)
print("control items:", len(ci), "kinds:", [x[0] for x in ci])
for name in ['core_wrong_mask','core_wrong_id','core_id_out_of_range','core_wrong_gt','core_dropped','core_swapped',
             'core_repeated','tree_word','leaf_peek_wrong','leaf_dropped','segment_wrong_start','segment_wrong_end',
             'segment_wrong_hold_in','segment_wrong_hold_out']:
    t = body(f'{D}/{name}.lean'); it = items(t)
    diffs = []
    import difflib
    sm = difflib.SequenceMatcher(a=[repr(x) for x in ci], b=[repr(x) for x in it], autojunk=False)
    for op in sm.get_opcodes():
        if op[0] != 'equal':
            a = ci[op[1]:op[2]]; b = it[op[3]:op[4]]
            fmt = lambda xs: [(x[0], hex(x[1])) + ((x[3][:0] if x[3]==[y for y in ci if y[0]=='leaf'][0][3] else 'code-changed',) if x[0]=='leaf' else ()) for x in xs]
            diffs.append((op[0], op[1], fmt(a), fmt(b)))
    th = thm(t) != thm(ctrl)
    rest_same = re.sub(r'theorem t.*', '', t, flags=re.S).split('@[expose] public def s')[0] == re.sub(r'theorem t.*','',ctrl,flags=re.S).split('@[expose] public def s')[0]
    print(f"{name:24s} item-diffs={diffs} statement-changed={th} preamble-same={rest_same}")
    if th: print("     ctrl:", thm(ctrl)[-90:]); print("     mut :", thm(t)[-90:])
