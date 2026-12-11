#!/usr/bin/env python3
"""measure_m1.py -- kernel measurements of Milestone M1 (Decision 018), n = 12 replay pilot.

Standard library only.  Exports declarations with `leanexport` and replays the exports in the
external kernels shipped with the toolchain, each under `/usr/bin/time -l`.

    python3 -B -I gen_n10_12_13/measure_m1.py [--label L] <section> [<section> ...]

`--label L` stores the results under `<section>_L` (e.g. `quiet`, `loaded`), so runs taken
under different host load stay side by side.  Every timing records the load averages
immediately before and after it.

Sections:
    pertheorem   single-theorem exports of increasing size: time and peak RSS per kernel
    big          the 16 largest chunks of the default peeling (one theorem each, ~5,900 words)
    walk         root-layer search alone (`N12Replay.Bench.Walk`, `Fp`)
    pair         size-generic VM vs. size-specialised copy on a word-heavy fragment
    top          the whole program (`N12Replay.n12_program_accepted`): leanchecker-paranoid, nanoda j4
    comparator   `lake comparator --paranoid` (six kernels) with per-process sampling
    slope        peak RSS of the parallel kernels against the total export size

Results are merged into gen_n10_12_13/results/n12_b1000_m1_measurements.json; exports go to
scratch/meas/ (git-ignored).  Timings depend on the host load: `uptime` is recorded per section.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
MEAS = REPO / "scratch" / "meas"
OUT = HERE / "results" / "n12_b1000_m1_measurements.json"
TC = Path(os.environ.get("LEAN_TC", str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin")))
NS = "N12Replay"


def timed(cmd, stdout=None):
    """Runs cmd under /usr/bin/time -l.  Peak RSS is that of the largest process."""
    t0 = time.time()
    load0 = os.getloadavg()
    pr = subprocess.run(["/usr/bin/time", "-l"] + [str(c) for c in cmd], cwd=REPO, text=True,
                        stdout=stdout if stdout is not None else subprocess.PIPE,
                        stderr=subprocess.PIPE)
    load1 = os.getloadavg()
    err = pr.stderr
    mo = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", err)
    rss = re.search(r"(\d+)\s+maximum resident set size", err)
    msg = [s for s in ((pr.stdout or "") + err).split("\n")
           if re.search(r"accept|Checked|error|reject|okay", s, re.I)]
    return {"cmd": " ".join(str(c).replace(str(TC), "$TC").replace(str(REPO) + "/", "") for c in cmd),
            "rc": pr.returncode, "wall_s": float(mo.group(1)) if mo else round(time.time() - t0, 2),
            "user_s": float(mo.group(2)) if mo else None, "sys_s": float(mo.group(3)) if mo else None,
            "peak_rss_mib": round(int(rss.group(1)) / 1048576, 1) if rss else None,
            "load_before": [round(x, 2) for x in load0], "load_after": [round(x, 2) for x in load1],
            "message": msg[0][:160] if msg else ""}


def export(modules, decls, name: str):
    """`leanexport <modules> -- <decls>`: the named declarations and everything they use."""
    if isinstance(modules, str):
        modules = [modules]
    path = MEAS / f"{name}.ndjson"
    with open(path, "w") as f:
        r = timed(["lake", "env", TC / "leanexport"] + list(modules) + ["--"] + list(decls), stdout=f)
    assert r["rc"] == 0, r
    r["ndjson_bytes"] = path.stat().st_size
    return path, r


def kernels(path: Path, which):
    """which: list of (label, kind, jobs)."""
    out = {}
    for label, kind, jobs in which:
        if kind == "lc":
            r = timed([TC / "leanchecker-paranoid", "--from-export", path])
        elif kind == "lcd":
            r = timed([TC / "leanchecker", "--from-export", path])
        elif kind == "conron":
            r = timed([TC / "con-ron", f"--jobs={jobs}", path])
        elif kind == "conleche":
            r = timed([TC / "con-leche", f"--jobs={jobs}", path])
        elif kind == "nanoda":
            cfg = MEAS / f"nanoda_{path.stem}_j{jobs}.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(path), "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": False, "nat_extension": True,
                "string_extension": True, "num_threads": jobs, "print_success_message": True}))
            r = timed([TC / "nanoda_bin", cfg])
        else:
            raise SystemExit(kind)
        out[label] = r
        print(f"  {path.stem:28s} {label:14s} rc={r['rc']} wall={r['wall_s']:8.2f}s user={r['user_s']:8.2f}s "
              f"rss={r['peak_rss_mib']:8.1f} MiB load {r['load_before'][0]:.1f}->{r['load_after'][0]:.1f}  "
              f"{r['message'][:50]}", flush=True)
    return out


def uptime() -> str:
    return subprocess.run(["uptime"], capture_output=True, text=True).stdout.strip()


def fit(xs, ys):
    """Least squares y = a + b x."""
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return my - b * mx, b


ALL4 = [("leanchecker-paranoid", "lc", 1), ("con-ron j1", "conron", 1), ("con-leche j1", "conleche", 1),
        ("nanoda j1", "nanoda", 1)]


def sec_pertheorem():
    man = json.loads((REPO / NS / "shards.json").read_text())
    peeled = [t for t in man["theorems"] if t["kind"] == "peeled"]
    segs = [t for t in man["theorems"] if t["kind"] == "segment"]
    picks = []
    for target in (100, 250, 400, 550, 700, 850, 1000):
        picks.append(min(peeled, key=lambda t: (abs(t["words"] - target), t["name"])))
    for target in (100, 400, 700):
        picks.append(min(segs, key=lambda t: (abs(t["words"] - target), t["name"])))
    picks.append(max(segs, key=lambda t: (t["leaves"], t["name"])))                 # many tiny chunks
    picks.append(min(segs, key=lambda t: (-t["words"], t["leaves"], t["name"])))   # few large chunks
    picks = [t for i, t in enumerate(picks) if t["name"] not in {u["name"] for u in picks[:i]}]
    res = {"uptime": uptime(), "rows": []}
    base, rb = export("N101213VM", ["N101213VM.env12_wfScalars"], "base")
    res["base"] = {"export": rb, "kernels": kernels(base, ALL4)}
    for t in picks:
        path, r = export(t["module"], [t["name"]], "one_" + t["name"].split(".")[-1])
        res["rows"].append({"theorem": t["name"], "kind": t["kind"], "words": t["words"],
                            "leaves": t["leaves"], "ndjson_bytes": r["ndjson_bytes"],
                            "kernels": kernels(path, ALL4)})
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    for t in (0, 12):
        path, r = export(f"{NS}.Bench.Big{t // 4}", [f"{NS}.Bench.big{t}"], f"one_big{t}")
        res["rows"].append({"theorem": f"{NS}.Bench.big{t}", "kind": "default-peeling chunk",
                            "words": bench["big"]["words"][t], "leaves": 0,
                            "ndjson_bytes": r["ndjson_bytes"], "kernels": kernels(path, ALL4)})
    res["fit_rss_mib_vs_words"] = {}
    rows = [r for r in res["rows"] if r["kind"] != "segment"]
    for label, _, _ in ALL4:
        a, b = fit([r["words"] for r in rows], [r["kernels"][label]["peak_rss_mib"] for r in rows])
        ta, tb = fit([r["words"] for r in rows], [r["kernels"][label]["user_s"] for r in rows])
        res["fit_rss_mib_vs_words"][label] = {
            "intercept_mib": round(a, 1), "kib_per_word": round(b * 1024, 1),
            "time_intercept_s": round(ta, 3), "ms_per_word": round(tb * 1000, 4)}
    return res


def sec_big():
    res = {"uptime": uptime()}
    names = [f"{NS}.Bench.big{t}" for t in range(16)]
    path, r = export([f"{NS}.Bench.Big{i}" for i in range(4)], names, "big16")
    res["export"] = r
    res["words"] = sum(json.loads((REPO / NS / "Bench" / "bench.json").read_text())["big"]["words"])
    res["kernels"] = kernels(path, [("leanchecker-paranoid", "lc", 1), ("nanoda j4", "nanoda", 4),
                                    ("con-ron j16", "conron", 16), ("con-leche j18", "conleche", 18),
                                    ("con-ron j1", "conron", 1), ("nanoda j1", "nanoda", 1)])
    return res


def sec_walk():
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    res = {"uptime": uptime(), "visits": bench["visits"], "leaves": bench["leaves"]}
    n = len(bench["pieces"])
    base, _ = export(f"{NS}.Bench.Defs", [f"{NS}.Bench.walkN", f"{NS}.Bench.walkFp", "N101213VM.env12"],
                     "walk_base")
    pw, r1 = export(f"{NS}.Bench.Walk", [f"{NS}.Bench.walk{i}" for i in range(n)], "walk")
    pf, r2 = export(f"{NS}.Bench.Fp", [f"{NS}.Bench.fp{i}" for i in range(n)], "fp")
    res["ndjson_bytes"] = {"walk": r1["ndjson_bytes"], "fp": r2["ndjson_bytes"]}
    one = [("leanchecker-paranoid", "lc", 1)]
    res["runs"] = []
    for rep in range(3):
        res["runs"].append({"base": kernels(base, one)["leanchecker-paranoid"],
                            "walk": kernels(pw, one)["leanchecker-paranoid"],
                            "fp": kernels(pf, one)["leanchecker-paranoid"]})
    res["other_kernels_walk"] = kernels(pw, [("con-ron j1", "conron", 1), ("con-leche j1", "conleche", 1),
                                             ("nanoda j1", "nanoda", 1)])
    for key in ("walk", "fp"):
        t = min(r[key]["user_s"] for r in res["runs"]) - min(r["base"]["user_s"] for r in res["runs"])
        res[f"{key}_user_s_net"] = round(t, 3)
        res[f"{key}_ms_per_visit"] = round(1000 * t / bench["visits"], 5)
        res[f"{key}_ms_per_leaf"] = round(1000 * t / bench["leaves"], 5)
    return res


def sec_pair():
    bench = json.loads((REPO / NS / "Bench" / "bench.json").read_text())
    k = bench["fragment"]["chunks"]
    res = {"uptime": uptime(), "words": bench["fragment"]["words"], "chunks": k}
    pg, r1 = export(f"{NS}.Bench.FragGen", [f"{NS}.Bench.g{i}" for i in range(k)], "frag_gen")
    ps, r2 = export(f"{NS}.Bench.FragSpec", [f"{NS}.Bench.s{i}" for i in range(k)], "frag_spec")
    res["ndjson_bytes"] = {"generic": r1["ndjson_bytes"], "specialised": r2["ndjson_bytes"]}
    one = [("leanchecker-paranoid", "lc", 1)]
    res["runs"] = []
    for rep in range(5):
        res["runs"].append({"generic": kernels(pg, one)["leanchecker-paranoid"],
                            "specialised": kernels(ps, one)["leanchecker-paranoid"]})
    for key in ("generic", "specialised"):
        us = sorted(r[key]["user_s"] for r in res["runs"])
        res[f"{key}_user_s_min"] = us[0]
        res[f"{key}_user_s_median"] = us[len(us) // 2]
        res[f"{key}_ms_per_word_min"] = round(1000 * us[0] / res["words"], 5)
        res[f"{key}_ms_per_word_median"] = round(1000 * us[len(us) // 2] / res["words"], 5)
    res["specialised_over_generic_min"] = round(res["specialised_user_s_min"] / res["generic_user_s_min"], 4)
    res["specialised_over_generic_median"] = round(
        res["specialised_user_s_median"] / res["generic_user_s_median"], 4)
    return res


def sec_top():
    man = json.loads((REPO / NS / "shards.json").read_text())
    res = {"uptime": uptime(), "words": man["total_words"]}
    path, r = export(f"{NS}.Top", [f"{NS}.n12_program_accepted"], "n12_top")
    res["export"] = r
    res["ndjson_mib"] = round(r["ndjson_bytes"] / 1048576, 2)
    res["kernels"] = kernels(path, [("leanchecker-paranoid", "lc", 1), ("nanoda j4", "nanoda", 4)])
    lc = res["kernels"]["leanchecker-paranoid"]
    res["leanchecker_paranoid_ms_per_word_user"] = round(1000 * lc["user_s"] / res["words"], 5)
    res["leanchecker_paranoid_ms_per_word_wall"] = round(1000 * lc["wall_s"] / res["words"], 5)
    res["uptime_after"] = uptime()
    return res


def sec_slope():
    """Peak RSS of the parallel kernels against the total size of the export, at the fixed
    1000-word theorem budget: the first 60 / 240 / 960 segment theorems."""
    man = json.loads((REPO / NS / "shards.json").read_text())
    segs = [t for t in man["theorems"] if t["kind"] == "segment"]
    res = {"uptime": uptime(), "rows": []}
    par = [("nanoda j4", "nanoda", 4), ("con-ron j16", "conron", 16), ("con-leche j18", "conleche", 18)]
    for cnt in (60, 240, 960):
        sub = segs[:cnt]
        mods = sorted({t["module"] for t in sub})
        path, r = export(mods, [t["name"] for t in sub], f"segs{cnt}")
        which = par + ([("leanchecker-paranoid", "lc", 1)] if cnt <= 240 else [])
        res["rows"].append({"theorems": cnt, "words": sum(t["words"] for t in sub),
                            "leaves": sum(t["leaves"] for t in sub),
                            "ndjson_bytes": r["ndjson_bytes"], "kernels": kernels(path, which)})
    res["fit_rss_mib_vs_total_words"] = {}
    for label, _, _ in par:
        a, b = fit([r["words"] for r in res["rows"]], [r["kernels"][label]["peak_rss_mib"] for r in res["rows"]])
        res["fit_rss_mib_vs_total_words"][label] = {"intercept_mib": round(a, 1),
                                                    "kib_per_word": round(b * 1024, 4)}
    a, b = fit([r["words"] for r in res["rows"]], [r["ndjson_bytes"] for r in res["rows"]])
    res["ndjson_bytes_per_word"] = round(b, 2)
    return res


def _cpu_seconds(t: str) -> float:
    """`ps` cpu time `[[D-]H:]M:S.ss` in seconds."""
    days = 0
    if "-" in t:
        d, t = t.split("-")
        days = int(d)
    parts = [float(x) for x in t.split(":")]
    sec = 0.0
    for x in parts:
        sec = sec * 60 + x
    return days * 86400 + sec


def sec_comparator(cmd=None, logname="comparator_run.log"):
    """`lake comparator --paranoid` on the measurement-only challenge, with one sample per second
    of every process below it (peak RSS and CPU time per kernel, peak of the summed RSS)."""
    import threading
    cfg = f"{NS}/comparator_n12_m1.json"
    cmd = ["/usr/bin/time", "-l"] + (cmd or ["lake", "comparator", "--config", cfg, "--paranoid",
                                             "--inadvisably-no-sandbox"])
    res = {"uptime_before": uptime(), "cmd": " ".join(cmd), "load_before": [round(x, 2) for x in os.getloadavg()]}
    log = open(MEAS / logname, "w")
    t0 = time.time()
    pr = subprocess.Popen(cmd, cwd=REPO, stdout=log, stderr=subprocess.PIPE, text=True)
    procs = {}
    peak_sum = [0.0]
    loads = []

    def sample():
        while pr.poll() is None:
            ps = subprocess.run(["ps", "-axo", "pid=,ppid=,rss=,time=,comm="], capture_output=True,
                                text=True).stdout
            rows = {}
            for line in ps.split("\n"):
                f = line.split(None, 4)
                if len(f) == 5:
                    rows[int(f[0])] = (int(f[1]), int(f[2]), f[3], os.path.basename(f[4].strip()))
            tree = {pr.pid}
            grew = True
            while grew:
                grew = False
                for pid, row in rows.items():
                    if row[0] in tree and pid not in tree:
                        tree.add(pid)
                        grew = True
            now = time.time() - t0
            total = 0.0
            for pid in tree:
                if pid not in rows:
                    continue
                _, rss, cpu, name = rows[pid]
                total += rss / 1024.0
                e = procs.setdefault(pid, {"name": name, "first_s": round(now, 1), "peak_rss_mib": 0.0})
                e["peak_rss_mib"] = max(e["peak_rss_mib"], round(rss / 1024.0, 1))
                e["cpu_s"] = round(_cpu_seconds(cpu), 1)
                e["last_s"] = round(now, 1)
            peak_sum[0] = max(peak_sum[0], total)
            loads.append(round(os.getloadavg()[0], 1))
            time.sleep(1.0)

    th = threading.Thread(target=sample, daemon=True)
    th.start()
    err = pr.stderr.read()
    pr.wait()
    th.join(timeout=5)
    log.close()
    mo = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", err)
    rss = re.search(r"(\d+)\s+maximum resident set size", err)
    text = (MEAS / logname).read_text()
    res.update({
        "rc": pr.returncode, "wall_s": float(mo.group(1)) if mo else round(time.time() - t0, 1),
        "wall_min": round(float(mo.group(1)) / 60, 2) if mo else None,
        "user_s": float(mo.group(2)) if mo else None, "sys_s": float(mo.group(3)) if mo else None,
        "peak_rss_mib_largest_process": round(int(rss.group(1)) / 1048576, 1) if rss else None,
        "peak_rss_mib_sum_of_tree": round(peak_sum[0], 1),
        "okay": "Your solution is okay!" in text,
        "kernel_lines": [ln for ln in text.split("\n") if re.search(r"accepts|okay|rror|reject", ln)][:20],
        "load_after": [round(x, 2) for x in os.getloadavg()], "uptime_after": uptime(),
        "load_1min_min_max": [min(loads), max(loads)] if loads else None,
        "processes": [dict(pid=pid, wall_s=round(e["last_s"] - e["first_s"], 1), **e)
                      for pid, e in sorted(procs.items(), key=lambda kv: kv[1]["first_s"])
                      if e["last_s"] - e["first_s"] >= 2.0 or e["peak_rss_mib"] >= 100],
    })
    print(json.dumps({k: v for k, v in res.items() if k != "processes"}, indent=1))
    for e in res["processes"]:
        print(f"  {e['name']:24s} wall={e['wall_s']:8.1f}s cpu={e.get('cpu_s', 0):8.1f}s "
              f"rss={e['peak_rss_mib']:8.1f} MiB", flush=True)
    return res


SECTIONS = {"pertheorem": sec_pertheorem, "big": sec_big, "walk": sec_walk, "pair": sec_pair,
            "top": sec_top, "comparator": sec_comparator, "slope": sec_slope}


def main() -> int:
    MEAS.mkdir(parents=True, exist_ok=True)
    data = json.loads(OUT.read_text()) if OUT.exists() else {
        "schema": "erdos103_n10_12_13_m1_measurements_v1", "n": 12}
    args = sys.argv[1:]
    label = ""
    if args and args[0] == "--label":
        label = "_" + args[1]
        args = args[2:]
    for sec in args:
        print(f"== {sec}{label} ({uptime()})", flush=True)
        res = SECTIONS[sec]()
        data = json.loads(OUT.read_text()) if OUT.exists() else data
        data[sec + label] = res
        OUT.write_text(json.dumps(data, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
