#!/usr/bin/env python3
"""measure_m4b.py -- kernel measurements of Milestone M4b (Decision 018), n = 10 replay.

Standard library only.  Uses the timing helpers of `measure_m1.py` (export with `leanexport`,
replay in the toolchain's external kernels under `/usr/bin/time -l`, load averages before and
after every timing) on the library `N10Replay`.

    python3 -B -I gen_n10_12_13/measure_m4b.py [--label L] <section> [<section> ...]

Sections:
    top          the whole program (`N10Replay.n10_program_accepted`): export size,
                 leanchecker-paranoid (1 thread), nanoda j4, con-ron j16, con-leche j18
    comparator   `lake comparator --paranoid` (six kernels) on N10Replay/comparator_n10_m4b.json,
                 with one sample per second of every process below it
    walk         root-layer search alone (`N10Replay.Bench.Walk`, `Fp`), three runs
    pertheorem   single-theorem exports (largest chunk, most leaves, ...): time and peak RSS

Results are merged into gen_n10_12_13/results/n10_regen_b1000_m4b_measurements.json; exports go
to scratch/meas/ (git-ignored).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import measure_m1 as M  # noqa: E402

NS = "N10Replay"
ENV = "N101213VM.env10"
OUT = HERE / "results" / "n10_regen_b1000_m4b_measurements.json"
M.NS = NS
M.OUT = OUT
REPO = M.REPO


def sec_top():
    man = json.loads((REPO / NS / "shards.json").read_text())
    res = {"uptime": M.uptime(), "words": man["total_words"], "theorems": len(man["theorems"])}
    path, r = M.export(f"{NS}.Top", [f"{NS}.n10_program_accepted"], "n10_top")
    res["export"] = r
    res["ndjson_mib"] = round(r["ndjson_bytes"] / 1048576, 2)
    res["ndjson_bytes_per_word"] = round(r["ndjson_bytes"] / res["words"], 2)
    res["kernels"] = M.kernels(path, [("leanchecker-paranoid", "lc", 1), ("nanoda j4", "nanoda", 4),
                                      ("con-ron j16", "conron", 16), ("con-leche j18", "conleche", 18)])
    for label, k in res["kernels"].items():
        cpu = k["user_s"] + k["sys_s"]
        k["cpu_s"] = round(cpu, 2)
        k["ms_per_word_wall"] = round(1000 * k["wall_s"] / res["words"], 5)
        k["ms_per_word_cpu"] = round(1000 * cpu / res["words"], 5)
    res["uptime_after"] = M.uptime()
    return res


def sec_comparator():
    cfg = f"{NS}/comparator_n10_m4b.json"
    res = M.sec_comparator(cmd=["lake", "comparator", "--config", cfg, "--paranoid",
                                "--inadvisably-no-sandbox"], logname="comparator_n10_m4b.log")
    man = json.loads((REPO / NS / "shards.json").read_text())
    res["words"] = man["total_words"]
    if res.get("user_s") is not None:
        res["cpu_s"] = round(res["user_s"] + res["sys_s"], 2)
        res["ms_per_word_wall"] = round(1000 * res["wall_s"] / res["words"], 5)
        res["ms_per_word_cpu"] = round(1000 * res["cpu_s"] / res["words"], 5)
    res["peak_rss_gib_largest_process"] = round(res["peak_rss_mib_largest_process"] / 1024, 3)
    return res


def sec_walk():
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    res = {"uptime": M.uptime(), "visits": bench["visits"], "leaves": bench["leaves"],
           "pieces": len(bench["pieces"])}
    n = len(bench["pieces"])
    base, _ = M.export(f"{NS}.Bench.Defs", [f"{NS}.Bench.walkN", f"{NS}.Bench.walkFp", ENV], "n10_walk_base")
    pw, r1 = M.export(f"{NS}.Bench.Walk", [f"{NS}.Bench.walk{i}" for i in range(n)], "n10_walk")
    pf, r2 = M.export(f"{NS}.Bench.Fp", [f"{NS}.Bench.fp{i}" for i in range(n)], "n10_fp")
    res["ndjson_bytes"] = {"walk": r1["ndjson_bytes"], "fp": r2["ndjson_bytes"]}
    one = [("leanchecker-paranoid", "lc", 1)]
    res["runs"] = []
    for rep in range(3):
        res["runs"].append({"base": M.kernels(base, one)["leanchecker-paranoid"],
                            "walk": M.kernels(pw, one)["leanchecker-paranoid"],
                            "fp": M.kernels(pf, one)["leanchecker-paranoid"]})
    res["other_kernels_walk"] = M.kernels(pw, [("con-ron j1", "conron", 1), ("con-leche j1", "conleche", 1),
                                               ("nanoda j1", "nanoda", 1)])
    for key in ("walk", "fp"):
        cpu = min(r[key]["user_s"] + r[key]["sys_s"] for r in res["runs"]) \
            - min(r["base"]["user_s"] + r["base"]["sys_s"] for r in res["runs"])
        wall = min(r[key]["wall_s"] for r in res["runs"]) - min(r["base"]["wall_s"] for r in res["runs"])
        res[f"{key}_cpu_s_net"] = round(cpu, 3)
        res[f"{key}_wall_s_net"] = round(wall, 3)
        res[f"{key}_ms_cpu_per_visit"] = round(1000 * cpu / bench["visits"], 5)
        res[f"{key}_ms_wall_per_visit"] = round(1000 * wall / bench["visits"], 5)
        res[f"{key}_ms_cpu_per_leaf"] = round(1000 * cpu / bench["leaves"], 5)
    return res


def sec_pertheorem():
    man = json.loads((REPO / NS / "shards.json").read_text())
    peeled = [t for t in man["theorems"] if t["kind"] == "peeled"]
    segs = [t for t in man["theorems"] if t["kind"] == "segment"]
    picks = []
    for target in (250, 500, 750, 1000):
        picks.append(min(peeled, key=lambda t: (abs(t["words"] - target), t["name"])))
    picks.append(max(segs, key=lambda t: (t["leaves"], t["words"], t["name"])))     # most leaves, most words
    picks.append(max(segs, key=lambda t: (t["leaves"], -t["words"], t["name"])))    # most leaves, fewest words
    picks.append(min(segs, key=lambda t: (-t["words"], t["leaves"], t["name"])))    # most words, fewest leaves
    picks.append(min(segs, key=lambda t: (abs(t["leaves"] - 125), -t["words"], t["name"])))
    picks = [t for i, t in enumerate(picks) if t["name"] not in {u["name"] for u in picks[:i]}]
    res = {"uptime": M.uptime(), "rows": []}
    base, rb = M.export("N101213VM", ["N101213VM.env10_wfScalars"], "n10_base")
    res["base"] = {"export": rb, "kernels": M.kernels(base, M.ALL4)}
    for t in picks:
        path, r = M.export(t["module"], [t["name"]], "n10_one_" + t["name"].split(".")[-1])
        res["rows"].append({"theorem": t["name"], "kind": t["kind"], "words": t["words"],
                            "leaves": t["leaves"], "ndjson_bytes": r["ndjson_bytes"],
                            "kernels": M.kernels(path, M.ALL4)})
    return res


SECTIONS = {"top": sec_top, "comparator": sec_comparator, "walk": sec_walk, "pertheorem": sec_pertheorem}


def main() -> int:
    M.MEAS.mkdir(parents=True, exist_ok=True)
    args = sys.argv[1:]
    label = ""
    if args and args[0] == "--label":
        label = "_" + args[1]
        args = args[2:]
    for sec in args:
        print(f"== {sec}{label} ({M.uptime()})", flush=True)
        res = SECTIONS[sec]()
        data = json.loads(OUT.read_text()) if OUT.exists() else {
            "schema": "erdos103_n10_12_13_m4b_measurements_v1", "n": 10, "build": "n10_regen_b1000"}
        data[sec + label] = res
        OUT.write_text(json.dumps(data, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
