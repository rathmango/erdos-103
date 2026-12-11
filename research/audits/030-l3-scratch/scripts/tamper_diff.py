# Check that each authors' tamper copy differs from the shipped chunk in exactly the stated entry.
import json, re, sys
sys.path.insert(0, 'l3_scratch/scripts')
import leandec as D
rep = json.load(open('l3_scratch/my_results/n10_regen_b1000_tamper_rerun.json'))
man = json.load(open('N10Replay/shards.json'))
NPE = 376
texts = {}
def modtext(mod):
    f = 'N10Replay/' + mod.split('.')[-1] + '.lean'
    if f not in texts: texts[f] = open(f).read()
    return texts[f]
def block(text, start, end_pat):
    a = text.index(start); b = text.index(end_pat, a); return text[a:b]
def peeled_words(j):
    th = next(t for t in man['theorems'] if t['name'] == f'N10Replay.ok{j}')
    tx = modtext(th['module'])
    return D.words(block(tx, f'public def c{j} : Code :=', f'public def d{j} : List Key'))
def peeled_deps(j):
    th = next(t for t in man['theorems'] if t['name'] == f'N10Replay.ok{j}')
    tx = modtext(th['module'])
    return block(tx, f'public def d{j} : List Key :=', f'public theorem ok{j}').split(':=', 1)[1].strip()
segs = [t for t in man['theorems'] if t['kind'] == 'segment']
def root_words(r):
    acc = 0
    for i, t in enumerate(segs):
        if r < acc + t['leaves']:
            tx = modtext(t['module'])
            blk = block(tx, f'public def s{i} : Seg :=', f'public theorem seg{i} ')
            parts = re.split(r'\(\.leaf\b', blk)[1:]
            assert len(parts) == t['leaves'], (i, len(parts), t['leaves'])
            return D.words(parts[r - acc]), i, r - acc
        acc += t['leaves']
def tamper_words(name):
    tx = open(f'scratch/tamper_n10_regen_b1000/{name}.lean').read()
    if 'public def c : Code :=' in tx:
        return D.words(tx[tx.index('public def c : Code :='):tx.index('public theorem t')]), tx
    return None, tx
ok_all = True
for c in rep['cases']:
    name = c['name']
    ws, tx = tamper_words(name)
    if name.startswith('control_') and ws is not None:
        ci = int(name.split('_')[1])
        orig = peeled_words(ci) if ci < NPE else root_words(ci - NPE)[0]
        same = ws == orig
        ok_all &= same
        print(f'{name:24s} control equals shipped chunk {ci}: {same} ({len(ws)} words)')
        continue
    if 'chunk' in c and 'word_index' in c and ws is not None:
        ci, t = c['chunk'], c['word_index']
        orig = peeled_words(ci) if ci < NPE else root_words(ci - NPE)[0]
        diff = [i for i in range(max(len(ws), len(orig))) if i >= len(ws) or i >= len(orig) or ws[i] != orig[i]]
        if name == 'swap_adjacent_words':
            good = diff == [t, t + 1] and ws[t] == orig[t + 1] and ws[t + 1] == orig[t]
        else:
            good = diff == [t] and hex(orig[t]) == c['old'] and hex(ws[t]) == c['new']
        ok_all &= good
        print(f'{name:24s} chunk {ci} differs exactly at {diff} as stated: {good}  {D.show(orig[t])} -> {D.show(ws[t])}')
    elif name == 'drop_last_word':
        ci = c['chunk']; orig = peeled_words(ci) if ci < NPE else root_words(ci - NPE)[0]
        good = ws == orig[:-1]; ok_all &= good
        print(f'{name:24s} chunk {ci} = original minus last word: {good}')
    elif name in ('delegate_key_plus1', 'root_key_plus1'):
        ci = c['chunk']; orig = peeled_words(ci) if ci < NPE else root_words(ci - NPE)[0]
        ctl = open(f'scratch/tamper_n10_regen_b1000/control_{ci}.lean').read()
        def defn(t, nm, nxt): return t[t.index(f'public def {nm} :'):t.index(nxt)]
        kd = defn(tx, 'k', 'public def d'); kc = defn(ctl, 'k', 'public def d')
        dd = defn(tx, 'd', 'public def c'); dc = defn(ctl, 'd', 'public def c')
        nk = [int(x) for x in re.findall(r'nat_lit (\d+)', kd)]; nkc = [int(x) for x in re.findall(r'nat_lit (\d+)', kc)]
        nd = [int(x) for x in re.findall(r'nat_lit (\d+)', dd)]; ndc = [int(x) for x in re.findall(r'nat_lit (\d+)', dc)]
        dk = [i for i in range(len(nk)) if nk[i] != nkc[i]]; ddp = [i for i in range(len(nd)) if nd[i] != ndc[i]]
        # coordinate 0 of point 0 is bit 0 of key word 0; coordinate 1 is bits 32..63 (x1)
        if name == 'delegate_key_plus1':
            good = ws == orig and kd == kc and ddp == [0] and nd[0] - ndc[0] == 1
        else:
            good = ws == orig and dd == dc and dk == [0] and nk[0] - nkc[0] == (1 << 32)
        ok_all &= good
        print(f'{name:24s} words equal original, key/dep diff positions key {dk} dep {ddp}: {good}')
    elif name.startswith('segment') or name == 'control_segment':
        print(f'{name:24s} (segment case; checked separately)')
    else:
        print('UNCHECKED', name)
print('ALL_OK', ok_all)
