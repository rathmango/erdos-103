import gzip, json, sys
for n in (12, 10, 13):
    p = f"proofs/n{n}_exact/n{n}_certificate.json.gz"
    with gzip.open(p, "rt") as f:
        d = json.load(f)
    gt = d["global_tree"]
    print("=== n", n, "n=",d["n"], "k_free=", d.get("k_free"))
    for k, v in gt.items():
        if isinstance(v, (int, float, str, bool)) or v is None:
            print("  ", k, "=", v)
        elif isinstance(v, list):
            print("  ", k, ": list len", len(v), json.dumps(v[:2])[:300])
        else:
            print("  ", k, ": dict len", len(v))
