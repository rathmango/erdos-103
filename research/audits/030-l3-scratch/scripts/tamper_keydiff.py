# Key/dependency tamper cases: decode hex_pack!/nat_lit literals of k and d, compare with the control copy.
import re, sys
sys.path.insert(0, 'l3_scratch/scripts')
import leandec as D
T = 'scratch/tamper_n10_regen_b1000/'
def defn(t, nm, nxt): return t[t.index(f'public def {nm} :'):t.index(nxt)]
def nums(s):
    out = []
    for m in re.finditer(r'hex_pack!\[((?:\s*"[0-9a-fA-F]+"\s*,?)+)\]|nat_lit (\d+)', s):
        out.append(int(''.join(re.findall(r'"([0-9a-fA-F]+)"', m.group(1))), 16) if m.group(1) else int(m.group(2)))
    return out
ok = True
for name, ci in (('delegate_key_plus1', 44068), ('root_key_plus1', 44068)):
    tx = open(T + name + '.lean').read(); ctl = open(T + f'control_{ci}.lean').read()
    k, kc = nums(defn(tx, 'k', 'public def d')), nums(defn(ctl, 'k', 'public def d'))
    d, dc = nums(defn(tx, 'd', 'public def c')), nums(defn(ctl, 'd', 'public def c'))
    c_same = defn(tx, 'c', 'public theorem') == defn(ctl, 'c', 'public theorem')
    dk = [(i, k[i] - kc[i]) for i in range(len(k)) if k[i] != kc[i]]
    dd = [(i, d[i] - dc[i]) for i in range(len(d)) if d[i] != dc[i]]
    if name == 'delegate_key_plus1':
        good = c_same and not dk and dd == [(0, 1)] and len(d) == len(dc)
    else:
        good = c_same and not dd and dk == [(0, 1 << 32)] and len(k) == len(kc)
    ok &= good
    print(f'{name:22s} code equal to control: {c_same}; key literal diffs {dk}; dep literal diffs {dd}; as stated: {good}')
print('KEY_CASES_OK', ok)
