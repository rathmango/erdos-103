"""List N12Replay theorem names in a lean4export ndjson file. Usage: export_names.py FILE"""
import collections
import json
import re
import sys

names = {0: ""}
thms = []
with open(sys.argv[1]) as f:
    for line in f:
        o = json.loads(line)
        if "in" in o and "str" in o and isinstance(o["str"], dict):
            p = names.get(o["str"]["pre"], "?")
            names[o["in"]] = (p + "." if p else "") + o["str"]["str"]
        elif "in" in o and "num" in o:
            p = names.get(o["num"]["pre"], "?")
            names[o["in"]] = (p + "." if p else "") + str(o["num"]["i"])
        elif "thm" in o:
            thms.append(o["thm"]["name"])
rep = sorted(names[i] for i in thms if names.get(i, "").startswith("N12Replay."))
kinds = collections.Counter(re.sub(r"\d+$", "", n.split(".")[-1]) for n in rep)
print("theorems:", len(thms), "N12Replay theorems:", len(rep), dict(kinds))
if len(sys.argv) > 2:
    want = set(open(sys.argv[2]).read().split())
    print("sample names present:", len(want & set(rep)), "of", len(want), "; extra:",
          sorted(set(rep) - want)[:10])
