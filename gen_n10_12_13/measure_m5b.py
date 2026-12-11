#!/usr/bin/env python3
"""measure_m5b.py -- kernel measurements of Milestone M5b: the n = 13 replay with the
core-table root layer (`root_sweep = 2`, ISA 6.5 / 6.6).

Standard library only.  Uses the helpers of measure_m1.py (`/usr/bin/time -l` around every
command, load averages before and after, `leanexport` + the external kernels shipped with the
toolchain).

    python3 -B -I gen_n10_12_13/measure_m5b.py [--label L] <section> [<section> ...]

Sections:
    build        cold `lake build N101213CoreVM N13Replay` (the two libraries' build products
                 are removed first)
    comparator   `lake comparator --paranoid` on `N13Replay/comparator_n13_m5b.json`
    top          the whole program (`N13Replay.n13_program_accepted`): `.ndjson` size,
                 leanchecker-paranoid (1 thread), nanoda (4 threads)
    words        per-word price on tree words alone (peeled chunks of P0 … P3)
    cores        the core table alone (`N13Replay.cores_refuted`)
    walk         the root layer alone (`N13Replay.Bench.Walk*`) and `coreHit` alone (`Hits*`)
    pertheorem   single theorems of different composition: time and peak RSS per kernel
    ratio        three back-to-back rounds of (tree words, root layer, core table, coreHit) on
                 the exports of `words`, `walk`, `cores`: word-equivalents per round
    summary      word-equivalents and the gate table from the stored sections

Results are merged into gen_n10_12_13/results/n13_regen_b1000_m5b_measurements.json; exports
go to scratch/meas/ (git-ignored).  The host is shared: every number is an upper bound for an
idle host.
"""
from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import measure_m1 as M  # noqa: E402

REPO = HERE.parent
NS = "N13Replay"
OUT = HERE / "results" / "n13_regen_b1000_m5b_measurements.json"
LC = [("leanchecker-paranoid", "lc", 1)]


def manifest():
    return json.loads((REPO / NS / "shards.json").read_text())


def program_words(man):
    """Words of the program as the emulator counts them (ISA 8): tree words, `CORE` words, core
    body words and core cell entries."""
    s = man["search"]
    return {"tree": man["total_tree_words"], "core_stream": s["close_events"],
            "core_bodies": s["core_words"], "core_cells": s["core_cells"],
            "total": man["total_tree_words"] + s["close_events"] + s["core_words"] + s["core_cells"]}


def sec_build():
    res = {"uptime": M.uptime(), "removed": []}
    for sub in ("lib/lean", "ir"):
        for name in ("N101213CoreVM", NS):
            for p in sorted((REPO / ".lake" / "build" / sub).glob(name + "*")):
                res["removed"].append(str(p.relative_to(REPO)))
                if p.is_dir():
                    shutil.rmtree(p)
                else:
                    p.unlink()
    res["removed"] = len(res["removed"])
    r = M.timed(["env", "LEAN_NUM_THREADS=6", "lake", "build", "N101213CoreVM", NS])
    res["build"] = r
    res["uptime_after"] = M.uptime()
    print(json.dumps(r, indent=1))
    return res


def sec_comparator():
    return M.sec_comparator(cmd=["lake", "comparator", "--config", f"{NS}/comparator_n13_m5b.json",
                                 "--paranoid", "--inadvisably-no-sandbox"],
                            logname="comparator_n13_m5b.log")


def sec_top():
    man = manifest()
    w = program_words(man)
    res = {"uptime": M.uptime(), "words": w}
    path, r = M.export(f"{NS}.Top", [f"{NS}.n13_program_accepted"], "n13_top")
    res["export"] = r
    res["ndjson_mib"] = round(r["ndjson_bytes"] / 1048576, 2)
    res["kernels"] = M.kernels(path, [("leanchecker-paranoid", "lc", 1), ("nanoda j4", "nanoda", 4)])
    lc = res["kernels"]["leanchecker-paranoid"]
    cpu = lc["user_s"] + lc["sys_s"]
    for key in ("total", "tree"):
        res[f"leanchecker_paranoid_ms_per_{key}_word_cpu"] = round(1000 * cpu / w[key], 5)
        res[f"leanchecker_paranoid_ms_per_{key}_word_wall"] = round(1000 * lc["wall_s"] / w[key], 5)
    res["uptime_after"] = M.uptime()
    return res


def sec_words():
    man = manifest()
    mods = [f"{NS}.P{i}" for i in range(4)]
    ths = [t for t in man["theorems"] if t["kind"] == "peeled" and t["module"] in mods]
    res = {"uptime": M.uptime(), "theorems": len(ths), "words": sum(t["words"] for t in ths)}
    base, _ = M.export("N101213VM", ["N101213VM.env13", "N101213VM.verifyChunk"], "m5b_words_base")
    path, r = M.export(mods, [t["name"] for t in ths], "m5b_words")
    res["ndjson_bytes"] = r["ndjson_bytes"]
    res["runs"] = []
    for _ in range(3):
        res["runs"].append({"base": M.kernels(base, LC)["leanchecker-paranoid"],
                            "words": M.kernels(path, LC)["leanchecker-paranoid"]})
    for key in ("user_s", "wall_s"):
        t = min(r["words"][key] for r in res["runs"]) - min(r["base"][key] for r in res["runs"])
        res[f"ms_per_word_{key[:-2]}"] = round(1000 * t / res["words"], 5)
    cpu = min(r["words"]["user_s"] + r["words"]["sys_s"] for r in res["runs"]) - \
        min(r["base"]["user_s"] + r["base"]["sys_s"] for r in res["runs"])
    res["ms_per_word_cpu"] = round(1000 * cpu / res["words"], 5)
    res["uptime_after"] = M.uptime()
    return res


def sec_cores():
    man = manifest()
    s = man["search"]
    res = {"uptime": M.uptime(), "cores": s["cores"], "core_words": s["core_words"],
           "core_cells": s["core_cells"], "groups": man["core_groups"]}
    base, _ = M.export("N101213CoreVM", ["N101213VM.env13", "N101213CoreVM.treeOK"], "m5b_cores_base")
    path, r = M.export(f"{NS}.Tab", [f"{NS}.cores_refuted"], "m5b_cores")
    res["ndjson_bytes"] = r["ndjson_bytes"]
    res["runs"] = []
    for _ in range(3):
        res["runs"].append({"base": M.kernels(base, LC)["leanchecker-paranoid"],
                            "cores": M.kernels(path, LC)["leanchecker-paranoid"]})
    cpu = min(r["cores"]["user_s"] + r["cores"]["sys_s"] for r in res["runs"]) - \
        min(r["base"]["user_s"] + r["base"]["sys_s"] for r in res["runs"])
    res["cpu_s_net"] = round(cpu, 3)
    res["ms_per_core_word_cpu"] = round(1000 * cpu / s["core_words"], 5)
    res["other_kernels"] = M.kernels(path, [("nanoda j4", "nanoda", 4), ("con-ron j16", "conron", 16)])
    res["uptime_after"] = M.uptime()
    return res


def sec_walk():
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    res = {"uptime": M.uptime(), "visits": bench["visits"], "steps": bench["steps"],
           "closes": bench["closes"], "leaves": bench["leaves"], "segments": bench["segments"],
           "hit_triples": bench["hits"]["triples"]}
    base, _ = M.export([f"{NS}.Bench.Defs", f"{NS}.Tab"],
                       [f"{NS}.coreTab", f"{NS}.Bench.wsegOK", f"{NS}.Bench.hitsOK", "N101213VM.env13"],
                       "m5b_walk_base")
    pw, r1 = M.export([f"{NS}.Bench.{m}" for m in bench["walk_modules"]],
                      [f"{NS}.Bench.w{i}" for i in range(bench["segments"])], "m5b_walk")
    ph, r2 = M.export([f"{NS}.Bench.{m}" for m in bench["hits"]["modules"]],
                      [f"{NS}.Bench.hits{i}" for i in range(bench["hits"]["theorems"])], "m5b_hits")
    res["ndjson_bytes"] = {"walk": r1["ndjson_bytes"], "hits": r2["ndjson_bytes"]}
    res["runs"] = []
    for _ in range(3):
        res["runs"].append({"base": M.kernels(base, LC)["leanchecker-paranoid"],
                            "walk": M.kernels(pw, LC)["leanchecker-paranoid"],
                            "hits": M.kernels(ph, LC)["leanchecker-paranoid"]})

    def net(key, field):
        def val(r):
            return r["user_s"] + r["sys_s"] if field == "cpu" else r["wall_s"]
        return min(val(r[key]) for r in res["runs"]) - min(val(r["base"]) for r in res["runs"])

    for field in ("cpu", "wall"):
        t = net("walk", field)
        res[f"walk_{field}_s_net"] = round(t, 3)
        res[f"walk_ms_per_visit_{field}"] = round(1000 * t / bench["visits"], 5)
        res[f"walk_ms_per_core_word_{field}"] = round(1000 * t / bench["closes"], 5)
        res[f"walk_ms_per_step_{field}"] = round(1000 * t / bench["steps"], 5)
        th = net("hits", field)
        res[f"hits_{field}_s_net"] = round(th, 3)
        res[f"hit_ms_per_core_word_{field}"] = round(1000 * th / bench["hits"]["triples"], 5)
    res["other_kernels_walk"] = M.kernels(pw, [("con-ron j1", "conron", 1), ("nanoda j1", "nanoda", 1),
                                              ("nanoda j4", "nanoda", 4)])
    res["uptime_after"] = M.uptime()
    return res


def sec_pertheorem():
    man = manifest()
    segs = [t for t in man["theorems"] if t["kind"] == "segment"]
    cgs = [t for t in man["theorems"] if t["kind"] == "cores"]
    picks = [max(segs, key=lambda t: (t["closes"], t["name"])),        # CORE-word heavy
             max(segs, key=lambda t: (t["steps"], t["name"])),         # search heavy
             max(segs, key=lambda t: (t["visits"], t["name"])),
             max(segs, key=lambda t: (t["words"], t["name"])),         # tree-word heavy
             max(segs, key=lambda t: (t["leaves"], t["name"])),
             min(segs, key=lambda t: (abs(t["closes"] - 250) + abs(t["words"] - 300), t["name"])),
             segs[-1],                                                  # the exhausting segment
             max(cgs, key=lambda t: (t["words"], t["name"])),
             max(cgs, key=lambda t: (t["cores"], t["name"]))]
    picks = [t for i, t in enumerate(picks) if t["name"] not in {u["name"] for u in picks[:i]}]
    res = {"uptime": M.uptime(), "rows": []}
    which = [("leanchecker-paranoid", "lc", 1), ("con-ron j1", "conron", 1), ("con-leche j1", "conleche", 1),
             ("nanoda j1", "nanoda", 1)]
    base, rb = M.export(f"{NS}.Tab", [f"{NS}.coreTab", "N101213CoreVM.csegOK", "N101213CoreVM.treeOK",
                                      "N101213VM.env13"], "m5b_pt_base")
    res["base"] = {"export": rb, "kernels": M.kernels(base, which)}
    for t in picks:
        path, r = M.export(t["module"], [t["name"]], "m5b_one_" + t["name"].split(".")[-1])
        row = {k: t.get(k) for k in ("name", "kind", "words", "leaves", "closes", "steps", "visits", "cores")}
        row["ndjson_bytes"] = r["ndjson_bytes"]
        row["kernels"] = M.kernels(path, which)
        res["rows"].append(row)
    return res


def sec_ratio():
    """Word-equivalents need a ratio of two timings; on a shared host both must see the same
    load.  Three rounds of (tree words, root layer, core table, coreHit) back to back, each on
    the exports of the sections `words`, `walk`, `cores`; the ratios are taken per round."""
    man = manifest()
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    names = {"words": "m5b_words", "walk": "m5b_walk", "cores": "m5b_cores", "hits": "m5b_hits",
             "words_base": "m5b_words_base", "walk_base": "m5b_walk_base", "cores_base": "m5b_cores_base"}
    for nm in names.values():
        assert (M.MEAS / f"{nm}.ndjson").exists(), f"run the sections words, cores, walk first ({nm})"
    mods = [f"{NS}.P{i}" for i in range(4)]
    nwords = sum(t["words"] for t in man["theorems"] if t["kind"] == "peeled" and t["module"] in mods)
    res = {"uptime": M.uptime(), "words": nwords, "rounds": []}

    def cpu(key):
        r = M.kernels(M.MEAS / f"{names[key]}.ndjson", LC)["leanchecker-paranoid"]
        return r

    for _ in range(3):
        raw = {key: cpu(key) for key in ("words_base", "words", "walk_base", "walk", "hits", "cores_base",
                                         "cores")}
        t = {key: r["user_s"] + r["sys_s"] for key, r in raw.items()}
        mw = 1000 * (t["words"] - t["words_base"]) / nwords
        walk = t["walk"] - t["walk_base"]
        hits = t["hits"] - t["walk_base"]
        cores = t["cores"] - t["cores_base"]
        res["rounds"].append({
            "raw": raw, "ms_per_tree_word_cpu": round(mw, 5),
            "root_layer_cpu_s": round(walk, 2), "core_table_cpu_s": round(cores, 2),
            "root_layer_word_equivalents": round(1000 * walk / mw),
            "per_visited_prefix": round(1000 * walk / bench["visits"] / mw, 3),
            "per_core_word": round(1000 * walk / bench["closes"] / mw, 3),
            "per_search_step": round(1000 * walk / bench["steps"] / mw, 3),
            "core_hit_alone_per_core_word": round(1000 * hits / bench["hits"]["triples"] / mw, 3),
            "core_table_word_equivalents": round(1000 * cores / mw),
            "per_core_body_word": round(1000 * cores / man["search"]["core_words"] / mw, 3)})
    keys = [k for k in res["rounds"][0] if k != "raw"]
    res["median"] = {k: sorted(r[k] for r in res["rounds"])[1] for k in keys}
    res["max"] = {k: max(r[k] for r in res["rounds"]) for k in keys}
    res["uptime_after"] = M.uptime()
    print(json.dumps({k: v for k, v in res.items() if k != "rounds"}, indent=1))
    return res


def sec_summary():
    data = json.loads(OUT.read_text())
    man = manifest()
    w = program_words(man)
    res = {"words": w}

    def pick(name):
        """The section `name`, with any label (the last one stored)."""
        hit = [k for k in data if k == name or k.startswith(name + "_")]
        return data[hit[-1]] if hit else None

    ratio = pick("ratio")
    top = pick("top")
    comp = pick("comparator")
    if ratio:
        for stat in ("median", "max"):
            r = ratio[stat]
            res[stat] = dict(r)
            res[stat]["total_word_equivalents_by_parts"] = (
                w["tree"] + r["root_layer_word_equivalents"] + r["core_table_word_equivalents"])
    if top and ratio:
        lc = top["kernels"]["leanchecker-paranoid"]
        res["whole_export_cpu_s_over_median_ms_per_tree_word"] = round(
            1000 * (lc["user_s"] + lc["sys_s"]) / ratio["median"]["ms_per_tree_word_cpu"])
    gates = {}
    if top:
        gates["leanchecker_paranoid_ms_per_word"] = {
            "limit": 0.62, "standalone_cpu_per_total_word": top["leanchecker_paranoid_ms_per_total_word_cpu"],
            "standalone_wall_per_total_word": top["leanchecker_paranoid_ms_per_total_word_wall"],
            "standalone_cpu_per_tree_word": top["leanchecker_paranoid_ms_per_tree_word_cpu"],
            "standalone_wall_per_tree_word": top["leanchecker_paranoid_ms_per_tree_word_wall"]}
    if comp:
        gates["comparator_wall_min"] = {"limit": 120, "value": comp.get("wall_min"), "okay": comp.get("okay")}
        gates["comparator_peak_rss_gib"] = {
            "limit": 5.5, "largest_process": round(comp["peak_rss_mib_largest_process"] / 1024, 3),
            "sum_of_tree": round(comp["peak_rss_mib_sum_of_tree"] / 1024, 3)}
    if ratio:
        gates["total_word_equivalents"] = {
            "limit": 5000000, "median_round": res["median"]["total_word_equivalents_by_parts"],
            "worst_round": res["max"]["total_word_equivalents_by_parts"]}
    res["gates"] = gates
    print(json.dumps(res, indent=1))
    return res


SECTIONS = {"build": sec_build, "comparator": sec_comparator, "top": sec_top, "words": sec_words,
            "cores": sec_cores, "walk": sec_walk, "pertheorem": sec_pertheorem, "ratio": sec_ratio,
            "summary": sec_summary}


def main() -> int:
    M.MEAS.mkdir(parents=True, exist_ok=True)
    data = json.loads(OUT.read_text()) if OUT.exists() else {
        "schema": "erdos103_n10_12_13_m5b_measurements_v1", "n": 13, "build": "n13_regen_b1000"}
    args = sys.argv[1:]
    label = ""
    if args and args[0] == "--label":
        label = "_" + args[1]
        args = args[2:]
    for sec in args:
        print(f"== {sec}{label} ({M.uptime()})", flush=True)
        res = SECTIONS[sec]()
        data = json.loads(OUT.read_text()) if OUT.exists() else data
        data[sec + label] = res
        OUT.write_text(json.dumps(data, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
