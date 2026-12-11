#!/usr/bin/env python3
"""m0b_summary.py -- collect the M0b gate numbers into one machine-readable file (stdlib only).

    python3 -B -I gen_n10_12_13/m0b_summary.py [--timeout 600]

Reads the result files written by regen.py, emulate.py, regen_check.py, tamper.py, g2.py,
coretable.py and lemma_log.py; writes gen_n10_12_13/results/m0b_summary.json and prints it.
Gate thresholds are the pre-registered ones of Decision 018 (they are not tunable here).
"""
from __future__ import annotations

import argparse
import json
import signal
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
CLASSES = ("narrow", "split", "fterm", "terminal", "delegate")

G1_PASS, G1_STOP = 90_000, 360_000
G2_GO, G2_REUSE = 3_800_000, 6_800_000
N10_TARGET = 4_000_000
G3_GATE = 1_200_000
N13_TOTAL_BUDGET = 5_000_000


def load(name):
    p = RES / name
    return json.loads(p.read_text()) if p.exists() else None


def evidence(n, tag):
    emu = load(f"n{n}{tag}_emulate.json")
    chk = load(f"n{n}{tag}_check.json")
    tam = load(f"n{n}{tag}_tamper.json")
    return {
        "emulator": None if emu is None else {
            "verdict": emu["verdict"], "scope": emu["scope"], "roots_covered": emu["roots_covered"],
            "leaves": emu["leaves"], "splits": emu["splits"],
            "leaves_eq_roots_plus_splits": emu["leaves_eq_roots_plus_splits"],
            "tree_words": emu["tree"].get("words", 0), "root_layer_words": emu["root_layer"]["stats"]["root_words"],
            "max_depth": emu["max_depth"], "field_max_bits": emu["field_max_bits"]},
        "reference_leaf_check": None if chk is None else {
            "verdict": chk["verdict"], "accepted": chk["reference_accepted"],
            "core_farkas_accepted": chk["core_table"].get("ref_ok_F", 0)},
        "tamper": None if tam is None else {"verdict": tam["verdict"], "rejected": tam["rejected"],
                                           "mutations": tam["mutations"],
                                           "not_applicable": tam.get("not_applicable_no_target_in_build", [])},
    }


def arm(n, tag):
    r = load(f"n{n}{tag}_regen.json")
    if r is None:
        return None
    t = r["totals"]
    return {"tag": tag, "arm": r["arm"], "input": r["input"], "roots": r["roots_regenerated"],
            "words": t["words"], **{c: t.get(c, 0) for c in CLASSES},
            "nodes": {k: t.get("nodes_" + k, 0) for k in "SIFCL"},
            "exact_words": r["exact_words_of_regenerated_roots"], "seconds": r["seconds"],
            **evidence(n, tag)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    out = {"schema": "erdos103_m0b_summary_v1"}

    # --- G1 ---
    arms = {a: arm(13, f"_g1_{a}") for a in ("exact", "collapse", "delete", "both")}
    both = arms["both"]["words"] if arms["both"] else None
    lemma = load("n13_lemma_log_root122824.json")
    g2c_regen = load("n13_g2_core_regen.json")
    raw = None
    if g2c_regen:
        raw = next((v["words"] for v in g2c_regen["roots"].values() if v["m0_root"] == 122824), None)
    out["G1"] = {
        "root": 122824, "thresholds": {"pass_at_most": G1_PASS, "stop_at_least": G1_STOP},
        "arms": arms,
        "both_words": both,
        "verdict": None if both is None else ("PASS" if both <= G1_PASS and arms["both"]["emulator"]["verdict"] == "ACCEPT"
                                              else "STOP" if both >= G1_STOP else "BETWEEN"),
        "supplementary_both_from_raw_cell_box": raw,
        "lemma_log": None if lemma is None else {
            "interval_leaves": lemma["tree"]["interval_leaves"],
            "split_nodes_tested": lemma["split_nodes_tested"],
            "entry_bounds": lemma["entry_bounds"], "post_pass_bounds": lemma["post_pass_bounds"],
            "support_points_free_median": lemma["lemmas"]["support_points_free"]["median"],
            "support_points_incl_anchors_median": lemma["lemmas"]["support_points_incl_anchors"]["median"]},
    }

    # --- G2 ---
    g2 = {}
    for name in ("_core", "_m0"):
        d = load(f"n13_g2{name}.json")
        if d is None:
            continue
        g2[name] = {"input": d["input"], "core_tag": d["core_tag"], "tree_words_estimate": d["tree_words_estimate"],
                    "se": d["se"], "ci95": d["ci95"], "classes_estimate": d["classes_estimate"],
                    "strata": {h: {k: v[k] for k in ("N", "n", "closed_by_core_in_sample", "sample_words", "mean",
                                                      "sd", "max", "stratum_total", "stratum_se",
                                                      "exact_words_stratum")} for h, v in d["strata"].items()},
                    "band": "GO" if d["tree_words_estimate"] <= G2_GO else
                            "GO only with core/in-tree reuse" if d["tree_words_estimate"] <= G2_REUSE else "REFRAME",
                    "ci95_upper_within_go": d["ci95"][1] <= G2_GO,
                    **evidence(13, "_g2" + name)}
    full13 = arm(13, "_regen")
    full10 = arm(10, "_regen")
    out["G2"] = {"thresholds": {"go_at_most": G2_GO, "reuse_band_at_most": G2_REUSE, "n10_total_at_most": N10_TARGET},
                 "n13_projection": g2,
                 "n13_full_regeneration_core_design": full13,
                 "n10_full": full10,
                 "n10_verdict": None if full10 is None else
                 ("PASS" if full10["words"] <= N10_TARGET and full10["emulator"]["verdict"] == "ACCEPT"
                  and full10["emulator"]["scope"] == "full" else "FAIL")}

    # --- G3 ---
    ct = load("n13_core_coretable.json")
    emu = load("n13_core_emulate.json")
    if ct is not None:
        data = ct["root_layer_data_words"]
        out["G3"] = {
            "gate_inclusive_word_equivalents": G3_GATE,
            "cores_referenced": ct["cores_referenced"], "cores_built": ct["cores_built"],
            "core_cells_hist": ct["core_cells_hist"], "cores_with_split": ct["cores_with_split"],
            "refutation_body_words_counted_once": ct["core_body_words"],
            "core_cell_entries": ct["core_cell_entries"],
            "core_words_one_per_closed_prefix": ct["closed_prefixes"],
            "closed_prefixes_by_depth": ct["closed_prefixes_by_depth"],
            "prefix_visits": ct["prefix_visits"], "prefix_visits_by_depth": ct["prefix_visits_by_depth"],
            "childless_prefixes_without_word": ct["childless_prefixes_without_word"],
            "surviving_roots": ct["surviving_roots"],
            "data_words_total": data,
            "max_visit_price_for_gate": round((G3_GATE - data) / ct["prefix_visits"], 3),
            "emulator_root_layer": None if emu is None else {
                "verdict": emu["verdict"], "scope": emu["scope"],
                "cores_checked": emu["root_layer"]["stats"].get("cores"),
                "cores_referenced": emu["root_layer"]["stats"].get("cores_referenced"),
                "visits": emu["root_layer"]["nodes_total"], "roots": emu["root_layer"]["roots"]},
            "seconds": ct["seconds"],
        }
        if full13 is not None:
            out["n13_total_core_design"] = {
                "tree_words": full13["words"], "root_layer_data_words": data,
                "data_words_total": full13["words"] + data, "prefix_visits": ct["prefix_visits"],
                "budget": N13_TOTAL_BUDGET,
                "max_visit_price_for_budget": round((N13_TOTAL_BUDGET - full13["words"] - data) / ct["prefix_visits"], 3)}
    out["emulator_regression_on_m0_programs"] = {
        str(n): (lambda a, b: None if a is None or b is None else
                 {"verdict": b["verdict"], "total_words": b["total_words"],
                  "identical_to_m0_result": all(a[k] == b.get(k) for k in a if k != "seconds")})(
            load(f"n{n}_emulate.json"), load(f"n{n}_m0bcheck_emulate.json")) for n in (10, 12, 13)}
    (RES / "m0b_summary.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
