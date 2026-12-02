# Cycle 20 Phase 2B — Independent Empirical Audit of Track 2 (`cycle20-u8-highprec-v2.1`)

- **Targets:**
  - Seal commit `868294c9`: spec v2.1 plus `experiments/audit_c20_u8_highprec.py`.
  - Results commit `5ca39d99`: `cycle20_u8_highprec.json` plus `cycle20_u8_highprec_coords.json.gz`.
- **Role:** independent, read-only verifier. No repository file was modified, and `git status` is clean.
- **My scripts**, in `<local-audit-dir>/c20_phase2b_opus_scripts/`:
  - `exact_gates.py` — pure stdlib: integers, `Fraction`, `Decimal` at 220 digits. It does not import the C20 or C19 scripts.
  - `float_stages.py`, `diag697.py`, `diag697b.py` — float64 checks. These are my own LPs and SVDs, plus calls into the sealed C19 Stage-1 and Stage-2 routines on a graph that I built from the persisted explicit active lists.

## Verdict: **PASS WITH CAVEATS**

**What reproduces exactly**
- Every persisted number that feeds a gate or the classification:
  - all-pairs integer checks at Q = 10⁸⁵;
  - D and c_n;
  - all six qualification gates;
  - the 100-digit self-stresses;
  - the active sets;
  - the H7 gaps.
- Both verdicts follow the ordered §3 rules:
  - **217 → Outcome 3, `true_local_min_first_order_rigid_core [E-hp]`**, with `H7: not_applicable_rattler_artifact`.
  - **697 → Outcome 6, `inconclusive_sub_threshold_or_higher_order [U]`** (Stage-2 solver failure), with **`H7: refuted_genuine_small_core_gap`**.
- The 697 Stage-2 `solver_unknown` is **genuine float64 LP ill-conditioning, not a script bug** (§4).

**Caveats.** C1–C5 are non-blocking implementation or reporting deviations; none changes any decision. C6 is a scope note on how far the H7 refutation reaches.

---

## 1. Seal and provenance hygiene ✅

**Results commit.** `git diff --stat 868294c 5ca39d9` lists exactly two added files: `experiments/results/cycle20_u8_highprec.json` and `…_coords.json.gz`. Nothing else changed.

**Hashes.** Each was recomputed independently and matches `meta` bit for bit. For the spec and script I checked three copies: the working tree, `git show 868294c:`, and `git show 5ca39d9:`.

| Field | Value |
|---|---|
| `spec_sha256` | `81ab0448…e776b8d` |
| `script_sha256` | `0836865f…72522837` |
| `input_c19_coords_gz_sha256` | `35735b16…bd3ac20e9`, the committed C19 archive |
| `input_c16_json_sha256` | `b6596388…705de0cc` |
| `coords_gz_sha256` | `daceac01…cc29b080` |

**Run ordering.**

| Event | Time (+09:00) |
|---|---|
| Script last modified | 14:06:14 |
| Seal commit | 14:06:33 |
| Run start (= output time − `elapsed_sec` 132.3 s) | ≈ 14:06:43 |
| Outputs written | 14:08:55 |
| Results commit | 14:09:55 |

This is consistent with a single run after the seal (see C4).

**N_confirm.**
- The script asserts `n ∉ N_CONFIRM_FORBIDDEN` per candidate. The outputs contain only n = 217 and n = 697, with `n_confirm_touched = false`.
- The C19 archive, which also contains the `part_a_confirm` coordinates, is loaded whole, but only the `part_b_step_b2` keys are accessed (see C5).

**v2.1 pins in the sealed script.** All are implemented faithfully, except one tolerance nuance (C1).

| Pin | What the script does |
|---|---|
| **R1** | Stage 2 runs at `box = 1.0` with `tau_sigma = 1e-8` and decides; box 10 is descriptive only. |
| **R2** | Stage 1, Stage 2, Stage 3 and the Motzkin check use `build_explicit_hp_graph` / explicit `(A_s, A_c)`. `build_active_graph` is called only for the initial `P0` core (§1.2.1) and for the diagnostic `float64_graph_matches_hp`, which is `True` for the selected candidates. |
| **R3** | The decoupled second-order LP is fed `subfw`, `E_plus_deciding` and `B_flex`; `run_f3_second_order_audit` is not called. This path was not exercised in this run. |
| **R4.1** | A Stage-2 failure returns Outcome 6 before Outcomes 2–5 are reached. |
| **R4.2** | The spectral gap of at least 1e6 is enforced before the `nullity == 0` branch. |
| **R4.3** | Gate 1 uses 1e-60. |
| **R4.4** | Primary rule: LP slack > 1e-12; fallback: residual > 1e-60, with lexicographic tie-breaks. |
| **R4.5** | A candidate that reaches the 25-iteration cap is evaluated as-is (697 c1). |
| **R4.6** | The four H7 struts are hard-coded, and per-candidate indicators are recorded. |

## 2. Target 1 — `C15_n217_a2_reul3_1`, selected `c0` ✅

### Exact integer and rational checks (`exact_gates.py`)

**Coordinates and Gate 6**
- `pts_hp_str` agrees exactly with `xs_int_str` / `ys_int_str` at Q = 10⁸⁵.
- **Gate 6:** full all-pairs brute force gives min d² ≥ Q², with (min d² − Q²)/Q² = 2.0e-75 (the 1 + 10⁻⁷⁵ scale-up).

**D and c_n**
- D_abs = D_ratio = 15.0993771608549234085…, matching the JSON `selected_D_exact_hp_str`.
- **c₂₁₇ = 0.369195514510368661390…**, matching the JSON to every printed digit.

**Gates 1–3**
- **Active set.** The independently classified core active set is **456 struts + 22 cables**, identical to the persisted lists.
- **Gate 1.** The maximum active closure error is **1.405e-75**, below 1e-60.
- **Gate 2.**
  - 0 core–core pairs fall in the band (1e-60, 1e-30), and there are 0 violations.
  - The true minimum inactive core gaps are 2.10e-3 (strut (87, 104)) and 3.65e-3 (cable (210, 216)); see C3.
- **Gate 3.** All 9 rattlers {126, 130, 131, 186, 188, 190, 195, 196, 197} have minimum clearance **3.53e-4**, above 1e-45.

**Gate 4 (self-stress)**
- Weights ω ≥ 0 on all 478 edges, with 389 strictly positive. The minimum positive weight is 1.643e-4.
- The cable sum is 1 to within 1.1e-100.
- The **exact rational residual is max|Mω| = 2.361e-77**, below 1e-50. This uses raw difference vectors with the C19 sign convention (−dx on struts, +dx on cables), and matches the JSON's 2.3610e-77.

### float64 stages (my own LPs and SVD, plus sealed C19 routines on my explicit graph)

| Check | Result |
|---|---|
| Gate 5 (my Motzkin LP) | δ = **0.0** (stress LP residual 2.1e-14) |
| Stage 1 (C19 `run_stage1_v4` on my explicit graph) | ok; \|S₁\| = **208** = persisted `s1_verts` |
| Stage 2 (C19 routine, box = 1.0, τ = 1e-8) | **ok, \|E⁺\| = 0**. Instrumented: all six HiGHS variants are optimal, max σ = 4.8e-14 |
| Stage 2 (my independent Gordan dual: maximum-support non-negative stress) | covers all 478 edges (min t = 1), so **E⁺ = ∅** confirmed |
| Stage 3 (my SVD, all 478 edges, 416 columns) | **rank 413** = 2·208 − 3, **nullity 0**, σ_rank = 0.03444 (identical), spectral gap 2.9e13 (JSON: 2.48e13, differing only in the ~1e-15 trivial modes); both ≥ 1e6 |

**Classification.** The candidate qualifies, Stage 2 is ok, |E⁺| = 0, nullity = 0, and the gap is ≥ 1e6, so **Outcome 3 [E-hp]** under the ordered rules ✅.

**Selection.** c0, c1 and c2 all qualify with identical c to 30 digits. c0 is selected by the lowest-index tie-break ✅.
- c2 (from the t = 0.001 start) reaches the same D, but with 460 struts and rattler 130 absorbed into the core.

`H7 = not_applicable_rattler_artifact`, as pre-registered ✅.

## 3. Target 2 — `C16_n697_a2_disk_02`, selected `c2` ✅

### Exact integer and rational checks

**Coordinates and Gate 6**
- The strings and integers are consistent.
- **Gate 6:** min d² ≥ Q², with excess 2.0e-75 (all pairs).

**D and c_n**
- D = 27.4331041319876399955…
- **c₆₉₇ = 0.289674953413919309299…**, matching the JSON `0.289674953413919309298990734371`.

**Gates 1–3**
- **Active set.** **1671 struts + 53 cables**, identical to the persisted lists.
- **Gate 1.** Maximum closure error **1.0000e-75**.
- **Gate 2.** 0 ambiguous pairs and 0 violations.
- **Gate 3.** All 13 rattlers have clearance ≥ **5.009e-6**.

**Gate 4 (self-stress)**
- ω ≥ 0, with 1206 of 1724 edges strictly positive. The minimum positive weight is **2.52e-9**, on strut (395, 432).
- The cable sum is 1 to within 1.3e-101.
- The exact rational residual is **7.286e-85**, matching the JSON.

**Gate 5.** My Motzkin LP gives δ = 2.6e-14 (the script reports 1.1e-13); both are ≤ 1e-10 ✅.

### H7 struts (exact)

All four named struts, (340, 392), (361, 411), (395, 439) and (432, 470), are core–core. Each has an identical exact gap of **4.43804940370649588339e-8**, which lies in (1e-30, 1e-6). They are the smallest inactive core gaps.

The next ones are four struts at 1.589e-7, all involving vertex 436 or nearby vertices: (359, 436), (362, 408), (396, 441), (403, 436).

**`H7 = refuted_genuine_small_core_gap`** ✅

**Per-candidate (from the JSON; only c2 is persisted)**

| Candidate | Status | Gap at the four H7 struts |
|---|---|---|
| c0 (archived C16 start, hp-polished) | **also qualifies** | **4.4380492472e-8** (genuine small gap) |
| c3 | qualifies; same KKT point as c2 (identical D to 40 digits) | 4.4380494037e-8 |
| c1 (tolerance 1e-6, the four struts forced active) | **could not close them**: after 25 iterations ‖F‖∞ = 1.2e-8, gaps 5.6e-9 to 8.3e-9; fails Gates 1, 4 and 5 | — |

This independently supports the conclusion that closing all four struts is geometrically incompatible.

### Selection

The qualifying candidates are c0 (c = 0.289674945997…), c2 and c3 (c = 0.2896749534139193093 for both). The maximum is c2, with c3 tying and c2 winning on index ✅.

c2 improves on c0, the archived configuration closed at hp, by ΔD = 7.4e-9.

### Classification

Stage 2 at box = 1.0 returns `solver_unknown`, so the run correctly falls to **Outcome 6 [U]** ✅. Stage 1 on my explicit graph matches: ok, |S₁| = 684, 13 rattlers, same set as persisted.

## 4. 697 Stage-2 `solver_unknown`: genuine ill-conditioning, not a bug

**Reproduction**
- I rebuilt the σ-capped LP of the C19 routine on my own explicit graph. HiGHS returns *model_status Unknown, primal_status Basic* (scipy status 4) for every variant tried:
  - dual simplex, IPM, no-presolve, `highs` (auto);
  - time limits of 10 s and 120 s;
  - tolerances 1e-9 and 1e-6;
  - Dantzig and steepest-edge pricing;
  - box = 1.0 and box = 10.0.
- It fails in **0.2–0.5 s**, so this is not a timeout.
- My own **Gordan-dual formulation**, the maximum-support stress LP, fails the same way. The matrix has unit-norm rows (‖row‖ = √2) and entries in [0, 1], so this is not a scaling defect.
- Conclusion: the failure is intrinsic to the LP, not a C20 script bug.

**Mechanism**
- The 100-digit stress carries tiny but strictly positive weights on some edges: **2.52e-9** on (395, 432) and **4.79e-9** on (436, 473).
- A strictly-positive-stress LP over all 1724 edges reaches only δ\* ≈ **1.7e-10**, with the simplex solution violating w ≥ δ by about 6e-10. This is below float64 LP tolerances.
- Because of these tiny weights, the first-order slack bounds are amplified by a factor of about 1/ω ~ 10⁸–10⁹.
- Example: with box = 0.1 the σ-LP "opens" strut (436, 473) at σ = 3.6e-7 with primal violation 5.5e-15. Yet the hp stress gives that same edge ω = 4.79e-9 > 0 with residual 7e-85. By Gordan duality, its true first-order slack is ≤ ~1e-75.
- So the apparent release is a float64 artifact, and float64 cannot decide Stage 2 for this core.

**Descriptive context for Cycle 21 (does not alter the sealed Outcome 6)**
- **Rigidity of the full core.** My SVD of the full 1724-edge core rigidity matrix (1368 columns) gives **rank 1365 = 2·684 − 3, so nullity_bilateral = 0**: σ_rank = 3.47e-3, the next singular value 2.6e-15, a spectral gap of **1.35e12**.
- **A critical edge.** Strut (436, 473) is **non-redundant**: removing it gives rank 1364, nullity 1, gap 2.4e7. However, it carries positive hp stress, so it is not in E⁺.
- **What is known about E⁺.** The persisted ω already proves that 1206 of the 1724 edges are not in E⁺. E⁺ is therefore a subset of the 518 zero-ω edges.
- **Implication.** If an exact or hp Stage 2 showed E⁺ = ∅, the 697 c2 core would meet every Outcome-3 condition (first-order-rigid core with a strictly positive stress).
- **Recommendation for Cycle 21:** run an hp or rational Stage 2, e.g. an iterative-refinement or rational simplex LP, or an hp maximum-support stress, on the persisted 697 c2 configuration.
- **On c0.** c0, the archived C16 configuration, is itself a qualifying hp KKT point, but with larger D. This is consistent with Cycle 19 B2.1's second-order descent from it.

## 5. Caveats

All are non-blocking; no verdict changes.

- **C1 — R1 tolerance.**
  - The spec's R1 rationale cites an LP `primal_feasibility_tolerance = 1e-10`.
  - The script calls C19 `run_stage2_raw_and_robust`, which uses HiGHS default tolerances (1e-7). So τ_σ = 1e-8 is not 100 × the tolerance actually in force.
  - No effect here: the 217 σ values are ≤ 4.8e-14, and 697 failed before any σ was read.
- **C2 — Selection precision.**
  - The maximum-c selection compares 30-significant-digit `c_n_exact_hp_str` values, not the 100-digit c_n the spec calls for.
  - c2 and c3 (and 217's c0, c1, c2) tie at 30 digits and are the same KKT points up to about 1e-75 noise, so the index tie-break is the meaningful outcome. No impact.
- **C3 — Reporting artifact.**
  - For 217, the fields `min_core_inactive_strut_gap` and `min_core_inactive_cable_gap` report 14.0994 = D − 1.
  - Cause: the scan screens only pairs near 1 or near D, and it books an active cable's strut gap (or an active strut's cable gap) as "inactive".
  - The true values are 2.10e-3 and 3.65e-3. Gate logic is unaffected.
- **C4 — Run accounting.**
  - `meta` has no `timestamp_utc` and no run counter.
  - The single-post-seal-run claim rests on file times, which fit a start about 9 s after the seal.
  - Pre-seal runs on the targets cannot be ruled out from git. The spec bans them, and the smoke test is restricted to n = 127.
- **C5 — N_confirm hygiene.**
  - The C19 archive, which includes the N_confirm coordinates, is loaded in full by `json.load`, but no N_confirm key is accessed or used.
  - This is benign, but "zero reads" holds at the key level, not the file level.
- **C6 — Scope of the H7 refutation.**
  - The refutation means: at a 100-digit-qualified KKT point (Gates 1–6), the four struts are genuinely open at 4.44e-8, and forcing them closed (c1) fails.
  - It does **not** establish that this point is a local minimum. Stage 2 is undecided, so [U] #8 remains open for 697 even though H7 is refuted.

## 6. Reproduction (read-only)

```
git diff --stat 868294c 5ca39d9 ; shasum -a 256 <spec> <script> <inputs> <coords.gz>
python3 exact_gates.py <repo> exact_gates_out.json        # exact integer/rational gates, c_n, stress, H7 gaps
PYTHONDONTWRITEBYTECODE=1 python3 float_stages.py <repo> float_stages_out.json   # Motzkin, Stage 1/2, SVD, Gordan dual
PYTHONDONTWRITEBYTECODE=1 python3 diag697.py <repo>        # positive-stress LP and sigma-LP variants (descriptive)
PYTHONDONTWRITEBYTECODE=1 python3 diag697b.py <repo>       # sigma edge (436,473) and rank-drop test (descriptive)
```
