import hashlib, sys, os
ok = bad = 0
listed = []
for line in open(sys.argv[1]):
    line=line.rstrip('\n')
    if not line or line.startswith('#'): continue
    h, path = line.split(None, 1)
    listed.append(path)
    try:
        data = open(path,'rb').read()
    except FileNotFoundError:
        print("MISSING", path); bad += 1; continue
    s = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
    if s == h: ok += 1
    else: print("MISMATCH", path, h, s); bad += 1
print("ok", ok, "bad", bad, "listed", len(listed))
open(sys.argv[2],'w').write('\n'.join(listed)+'\n')
