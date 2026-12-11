import re, os, sys
root = sys.argv[1]; start = sys.argv[2]
seen = set(); todo = [start]
while todo:
    m = todo.pop()
    if m in seen: continue
    p = os.path.join(root, m.replace('.', '/') + '.lean')
    if not os.path.exists(p): continue   # Mathlib etc.
    seen.add(m)
    for imp in re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(\S+)', open(p).read(), re.M):
        todo.append(imp)
for m in sorted(seen): print(m)
