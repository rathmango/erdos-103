import gzip, json, sys
for n in (12, 10, 13):
    p = f"proofs/n{n}_exact/n{n}_certificate.json.gz"
    with gzip.open(p, "rt") as f:
        d = json.load(f)
    print("=== n", n, "top keys:", list(d.keys())[:40])
    gt = d.get("global_tree")
    if isinstance(gt, dict):
        for k, v in gt.items():
            if isinstance(v, (int, float, str, bool)) or v is None:
                print("  global_tree.", k, "=", v)
            elif isinstance(v, list):
                print("  global_tree.", k, ": list len", len(v), "first:", json.dumps(v[:2])[:300])
            elif isinstance(v, dict):
                print("  global_tree.", k, ": dict keys", list(v.keys())[:30])
                for kk, vv in v.items():
                    if isinstance(vv, (int, float, str, bool)) or vv is None:
                        print("     ", kk, "=", vv)
                    elif isinstance(vv, list):
                        print("     ", kk, ": list len", len(vv), json.dumps(vv[:3])[:200])
