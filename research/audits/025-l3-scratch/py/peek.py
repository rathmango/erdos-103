import gzip, json, sys
c = json.loads(gzip.open(sys.argv[1]).read())
print(list(c.keys()))
core = c["core_algebra"]
for k, v in core.items():
    s = json.dumps(v)
    print(k, len(s), s[:300])
lf = c["local_frames"]
print(len(lf))
for f in lf:
    print({k: (json.dumps(v)[:120]) for k, v in f.items()})
    print(len(f["weights"]), [len(r) for r in f["weights"]][:3])
