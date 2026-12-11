import re, difflib
D = 'scratch/tamper_n13_regen_b1000'
def strip(t): return re.sub(r'/-.*?-/', '', t, flags=re.S)
def segdef(t):
    i = t.index('public def s : CSeg :=') + len('public def s : CSeg :=')
    j = t.index('public theorem t')
    return t[i:j]
def balanced(s, i):
    # s[i] == '(' ; return index after matching ')'
    d = 0
    for k in range(i, len(s)):
        if s[k] == '(': d += 1
        elif s[k] == ')':
            d -= 1
            if d == 0: return k + 1
    raise ValueError
def items(s):
    s = ' '.join(s.split())
    out = []; i = 0
    while True:
        m = re.compile(r'\(\.close \(nat_lit (\w+)\)\)|\(\.leaf \(nat_lit (\w+)\) \[(.*?)\] ').search(s, i)
        if not m: break
        if m.group(1):
            out.append(('close', hex(int(m.group(1), 0)))); i = m.end(); continue
        k = m.end()
        e = balanced(s, k)
        code = re.sub(r'[\s"]', '', s[k:e]).replace(',', '')
        out.append(('leaf', hex(int(m.group(2), 0)), m.group(3), code)); i = e
    return out
def thm(t): return ' '.join(t[t.index('public theorem t'):].split())
ctrl = strip(open(f'{D}/control_segment.lean').read()); ci = items(segdef(ctrl))
print("control:", [(x[0], x[1]) for x in ci])
names = ['core_wrong_mask','core_wrong_id','core_id_out_of_range','core_wrong_gt','core_dropped','core_swapped',
         'core_repeated','tree_word','leaf_peek_wrong','leaf_dropped','segment_wrong_start','segment_wrong_end',
         'segment_wrong_hold_in','segment_wrong_hold_out']
for name in names:
    t = strip(open(f'{D}/{name}.lean').read()); it = items(segdef(t))
    sm = difflib.SequenceMatcher(a=[repr(x) for x in ci], b=[repr(x) for x in it], autojunk=False)
    ds = []
    for op in sm.get_opcodes():
        if op[0] != 'equal':
            short = lambda xs: [(x[0], x[1]) + (('code#%d' % (hash(x[3]) % 1000),) if x[0]=='leaf' else ()) for x in xs]
            ds.append((op[0], 'at', op[1], short(ci[op[1]:op[2]]), '->', short(it[op[3]:op[4]])))
    pre = t[:t.index('public def s')] == ctrl[:ctrl.index('public def s')]
    print(f"{name:24s} pre-same={pre} stmt-same={thm(t)==thm(ctrl)} diffs={ds}")
