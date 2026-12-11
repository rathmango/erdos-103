import re, os, sys
root = sys.argv[1]
seen = {}; stack = [root]
while stack:
    m = stack.pop()
    if m in seen: continue
    path = m.replace('.', '/') + '.lean'
    if not os.path.exists(path):
        seen[m] = None; continue
    seen[m] = path
    src = open(path, encoding='utf-8').read()
    for imp in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', src, re.M):
        stack.append(imp)
proj = sorted(p for p in seen.values() if p)
ext = sorted(m for m,p in seen.items() if p is None)
open(sys.argv[2],'w').write('\n'.join(proj)+'\n')
print(len(proj), "project files;", len(ext), "external roots:", sorted(set(e.split('.')[0] for e in ext)))
