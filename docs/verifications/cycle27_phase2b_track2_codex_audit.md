# Erdős #103 · Cycle 27 Track 27-2 Phase 2B Independent Zero-Import Audit (Codex `gpt-6.2-sol xhigh`)

**Verdict:**
- **Numerical Certificates, Input Provenance, Holdout Firewall, & All 3 Decision Gates:** **`PASS [V]`** (100% reproduced zero-import across all 33 coordinate certificates / 25,300,636 point pairs, all 26 exact segment checks, all 120 Arm 27B runs, all 42 Arm 27C slots, and Gates 27A / 27B / 27C at Branches **4 / 1 / 3**).
- **Strict Spec v6 §1.4 Artifact Metadata Schema Conformance:** **`FAIL (metadata-only)`** — the coordinate archive omits the boolean key `raw_grid_unit_sep` from the two Arm 27C baseline entries (`27C_base_step7_217_c0` and `27C_base_step7_506_freshwin`). Both linked summary oracles correctly record `raw_grid_unit_sep: false`, independent recomputation of $s \ge Q^2$ confirms `false` in both cases, and the omission affects neither exact ratio validity nor any gate decision.

**Audit Discipline.** Strictly read-only, **zero-import** standalone verification (never imported `experiments/audit_c27_stiemke_buckling_deconfounded_pockets.py`; ran with `PYTHONDONTWRITEBYTECODE=1` and `-W error` against committed artifact bytes at `d9f3bd5`). Accessed only the two output artifacts and the five canonical pinned input archives; never read or statted the sealed holdout archive.

---

## 1. Provenance, Strict JSON, & Holdout Firewall `[V]`

- **Commit & Script Seal:** Committed bytes at `d9f3bd5d7f60e581186c7f0172e65a2a6ce76d30` touch strictly the two Track 27-2 output files. Both headers record sealed script commit `c8efcb8de0b2474441c6e2f12f501bf8ecbff8f3`, and `git diff c8efcb8 d9f3bd5 -- experiments/audit_c27_stiemke_buckling_deconfounded_pockets.py` is empty.
- **Environment & Warnings:** SciPy `1.18.1`, mpmath `1.3.0`, `unexpected_warnings_count = 0`, `elapsed_total_sec = 1467.416497`.
- **Strict JSON & Holdout Firewall:** Strict UTF-8 RFC 8259 decoding (rejecting duplicate keys and `NaN`/`Infinity`) passed on both artifacts. Both holdout records equal `{"confirm_peeks": 1, "evaluated_confirm_sizes": []}`. A recursive scan across all **365** summary `n` fields, all **33** certificate `n` fields, and size-bearing IDs found **zero** forbidden `N_CONFIRM` sizes (only `217, 506, 697, 1165, 1395, 1483, 1573` appear).
- **Output SHA-256 Digests:**
  - `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json`: `509246d8df5b9b96567f54f456ac777835399a412c7f2f6ab21edd0ea2787598`
  - `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`: `3a7af2c897ef84c89da7527458d9b81dbf16d0ff5f42d0ce422e061ee3fd1504`
- **Pinned Input SHA-256 Verification (`5/5` Exact Match):**

| Input gzip archive | SHA-256 |
| :--- | :--- |
| `cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` |
| `cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` |
| `cycle24_stiemke_buckle_cap_coords.json.gz` | `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37` |
| `cycle25_postgn_chiral_pockets_coords.json.gz` | `e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b` |
| `cycle26_stiemke_connelly_pockets_coords.json.gz` | `53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9` |

- **All `33` Persisted Coordinate Certificates Independently Recomputed (`25,300,636` Point Pairs):** Exact brute-force squared-distance extrema `(min_d2_int, max_d2_int)` and 100-digit directed `mpmath.iv` binary-fraction endpoints `[c_lo_frac_str, c_hi_frac_str]` matched **33/33** (10 GN frames, 12 kick frames, 9 Arm 27B winner records, 2 glide baselines) and matched every linked summary oracle. Original pinned inputs independently reproduced all 10 Arm 27A base oracles and both Arm 27C baseline point sequences.

---

## 2. Gate 27A — Branch 4 (`RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]`) `[V]`

- Integrity passes cleanly (`10/10` unique targets converged under GN; `5/9` candidates reached `ok_below_1e7`: `217_c0`, `506_c22win`, `c25_winner_697`, `1483_uncon_c24win`, `c25_winner_1573`; negative control `697_c22win` and `4` candidates recorded `failed_zero_cables`).
- Independent trigger recomputation identified the same `3` soft-mode buckling targets (`beta* < -1e-7`). All `12` kick frames are present, exact-ratio-valid, norm-matched (`<= 4.5e-16` worst conservative pairwise relative error), and strictly beat BOTH `c_base + 10^{-6}` and `c_rand_best + 10^{-6}` with zero straddles (`P = False`, `K = True` → Branch 4):

| Triggered target | Worst conservative pairwise norm rel-err | Certified lower bound on gain vs base | Certified lower bound on gain vs best random kick |
| :--- | ---: | ---: | ---: |
| `506_c22win` | `1.500e-16` | `+0.0000151043773062` | `+0.0000151043763669` |
| `1483_uncon_c24win` | `4.499e-16` | `+0.000119126788892` | `+0.000119126766953` |
| `c25_winner_1573` | `2.000e-16` | `+0.00139591924791` | `+0.00139516148485` |

- Full-rank `217_c0` (`d_f = 0`) Branch Ib Weyl+Farkas summary records `ok = True`, $\sigma_{\rm low} = 0.03443995310725612458664606$, $R_{\rm hi} = 5.132702056397632703789249 \times 10^{-60}$, and $\delta_{\rm cert} = 2.176534465020790342483830 \times 10^{-5} > 0$.

---

## 3. Gate 27B — Branch 1 (`CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]`) `[V]`

- Integrity passes cleanly: `96` primary `D2` + `24` paired `Gentle` run IDs unique and exact; `120/120` run oracles reproduced from saved exact extrema; `24/24` paired Gentle `init_array_sha256` hashes match primary `k=0` identically; `32/32` primary spectra carry `400` finite nonnegative amplitudes (`k = 1..400`); exact-endpoint ranking reproduces all `4` size winners and all `5` registered `n = 1573` cell winners (`27B_winner_n1573_q40` and `27B_n1573_micro3_h050_pi6_best_q40` are identical and correspond to `27B_D2_n1573_micro3_h050_pi6_k0`).
- All **10/10** exact outward-interval comparisons reproduced identically with zero straddles:
  - `odd_over_ablated`: **`TRUE` at 4/4 sizes** (`697, 1165, 1395, 1573`).
  - `peel_over_s2`: `TRUE` at `697, 1573`; `FALSE` at `1165, 1395` (`2/4`).
  - `phase_adv_1573` ($\phi_3 = \pi/6$ vs $\pi/12$ at `amp = 0.050`): **`TRUE`**.
  - `B_1573_ge_255`: **`TRUE`** with exact directed interval $B_{1573} \in [0.2581271294289461729641298,\; 0.2581271294289461729641299]$.
  - Paired diagnostic `27B_Gentle_n1573_micro3_h050_pi6_k0` reached `0.261247037418311` (outside primary gate aggregates).

### Independently Recomputed Primary `D2` Outward Medians (`K = 3`, Rounded to 9 Decimal Places)

| $n$ | Peel10 + bow | Peel18 ablated | 0.025 $\pi/6$ | 0.050 $\pi/6$ | 0.075 $\pi/6$ | 0.100 $\pi/6$ | 0.025 $\pi/12$ | 0.050 $\pi/12$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 697 | 0.212130777 | 0.234546686 | 0.266859591 | **0.279359374** | 0.236526166 | 0.228460249 | 0.258460145 | 0.234490932 |
| 1165 | 0.259682340 | 0.258276344 | 0.253566310 | **0.262756441** | 0.261507900 | 0.251399761 | 0.256632095 | 0.254712505 |
| 1395 | 0.243873767 | 0.232487587 | **0.236454941** | 0.223328066 | 0.209908990 | 0.223826761 | 0.246247567 | 0.225469581 |
| 1573 | 0.213128445 | 0.247576516 | 0.226127021 | **0.257723850** | 0.229921961 | 0.235055392 | 0.221406120 | 0.205045714 |

---

## 4. Gate 27C — Branch 3 (`STRADDLE_OR_BASELINE_FAIL_27C [U]`) `[V]`

- **Baselines & 42 Glide Slots:** Independent exact hull and Step-7 replay reproduced `217_c0` (`180` strict-interior, `3` mobile: `[126, 131, 130]`) and `506_freshwin` (`445` strict-interior, `11` mobile; top four `[313, 388, 356, 338]`). All `42` chain traces and exact algebraic radical-sign notch selections reproduced (`4` `no_valid_ray_target`, `38` `infeasible_local_glide` with recorded exact post-LP minima `< 0.985^2`, `0` LP failures, `0` qualified).
- **Independent Replay of All 5 Confirmed Pocket & Grain Records & All 26 Exact Segment Fractions:** Reconstructed bounded quantized pocket proposals from persisted $Q = 10^{85}$ GN coordinates and reproduced all candidate counts, pocket indices, all 6 family clauses, hull stabilizer orders, canceled distance-multiset counts, and all **26/26** exact `Fraction` segment minima (`18/26` feasible):

| Confirmed target | Exact $10^{-60}$ triangles | Loose $10^{-5}$ triangles | Edges at $10^{-60}$ | Smallest positive $\lvert d^2/s - 1\rvert$ on $B_{\rm final}$ | Family valid | Feasible segments |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: |
| `217_c0` | 174 | 174 | 456 | `9.99715e-77` | `True` ($k=2, 4/4$) | 2/2 |
| `506_c22win` | 0 | 500 | 1 | `8.53152e-13` | `False` (c4, c6) | 2/6 |
| `c25_winner_697` | 0 | 830 | 0 | `1.49766e-12` | `True` ($k=6, 64/64$) | 5/6 |
| `1483_uncon_c24win` | 0 | 2220 | 1 | `8.04042e-13` | `False` (c4) | 5/6 |
| `c25_winner_1573` | 0 | 2259 | 0 | `1.22930e-13` | `False` (c4) | 4/6 |

- **`217_c0` Relative vs Global Grain Cover (`[E]`):** Removing pockets `{126, 130}` yields 8 rooted grains of sizes `[74, 55, 33, 5, 4, 1, 1, 1]`. Two grains cover `129` triangles and $174 - 129 + 12 = 57 < 74$, confirming `g_cov_rel_approx = 2` (while 1 grain leaves $112 \ge 74$), whereas global coverage is unreachable ($74 + 174 = 248 < 2(217) - 2 = 432 \Rightarrow$ `g_cov_global_approx = None`).
- **Exact Violations Driving Branch 3:** On the three invalid families (`n_mob > 6`), the pre-registered `P_prov`-only proposal heuristic did not test against unselected mobile sites returned to `B_final`:
  - `506_c22win`: moved vertex `335` vs shell vertex `353` ($d^2/s \approx 0.04168 < 1$, plus clause `c6` hull-invariance failure).
  - `1483_uncon_c24win`: moved vertex `1268` vs shell vertex `1328` ($d^2/s \approx 0.02437 < 1$).
  - `c25_winner_1573`: moved vertex `1239` vs shell vertex `1342` ($d^2/s \approx 0.10172 < 1$).
  - All three faithfully produced `pocket_status = "invalid_family"` and routed Gate 27C to Branch 3 (`[U]`).

---

## 5. Evidence Limits & Metadata Action Item

- **Metadata-only schema fix for future cycles:** Baseline coordinate serializer (`experiments/audit_c27_stiemke_buckling_deconfounded_pockets.py`) omitted `raw_grid_unit_sep` on `27C_base_step7_217_c0` and `27C_base_step7_506_freshwin`. Per sealed-run discipline, the committed Cycle 27 artifacts at `d9f3bd5` are preserved unaltered and this schema note is logged transparently here and in `docs/CYCLE27_SUMMARY.md`.
- **Replay scope:** Independent replay covered all persisted geometry, exact extrema, interval defect endpoints, exact algebraic notch selection, bounded quantized pocket proposals, exact 6-clause checks, all 26 exact segment minima, and all 3 gate calculations; unpersisted intermediate optimizer trajectories remain logged telemetry (`[E]`).
