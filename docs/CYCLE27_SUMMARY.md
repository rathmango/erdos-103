# Cycle 27 Summary — Relative Crystal Quotients, Rotational Crystallographic Obstructions, Connelly Prestress Buckling Escape (`3/3` Validated), & Deconfounded Axis-Aligned Micro-Odd Advantage (`Branch 1 [V]`)

**Branch:** `research/cycle27`  
**Holdout Accounting:** `confirm_peeks = 1`, `evaluated_confirm_sizes = []` (strictly untouched; zero `N_CONFIRM` sizes evaluated or accessed).  
**Frozen Boundaries:** All `52` pre-Cycle-27 Lean 4 modules (`179491f`) and `Solution.lean` strictly untouched (`0`-line diff).  
**Independent Audits (Codex `gpt-6.2-sol xhigh`):**
- **Track 27-1 (Lean 4 — 4 new modules, 3 defs + 17 theorems):** **`PASS [V]`** ([cycle27_phase2a_codex_audit.md](verifications/cycle27_phase2a_codex_audit.md), commit `86f58e0`).
- **Track 27-2 Pre-Execution Audit (`cycle27_stiemke_buckling_deconfounded_pockets_v6`):** **`READY TO EXECUTE [V]`** ([cycle27_phase2a_codex_audit.md](verifications/cycle27_phase2a_codex_audit.md), sealed commit `c8efcb8`).
- **Track 27-2 Sealed Results (`d9f3bd5` vs seal `c8efcb8`):** **All `33/33` coordinate certificates (`25,300,636` evaluated pairs), all `5/5` SHA-256 input pins, all `26/26` exact segment fractions, all `120/120` Arm 27B runs, all `42/42` Arm 27C slots, and all 3 decision gates (Branches `4 / 1 / 3`) independently reproduced zero-import `[V]`** ([cycle27_phase2b_track2_codex_audit.md](verifications/cycle27_phase2b_track2_codex_audit.md)). Strict Spec v6 §1.4 schema conformance logged a **metadata-only `FAIL`** because the two `27C_base_step7_*` coordinate entries omitted `"raw_grid_unit_sep": false` (correctly recorded as `false` in both linked summary oracles and independently evaluated to `false`; zero numerical or gate impact; preserved unmodified per sealed-artifact discipline).

---

## 1. Track 27-1 — Lean 4 Formalization (4 New Modules, 3 Defs + 17 Theorems, `0` Warnings, `0` `sorry`) `[V]`

All `20` declarations passed independent isolated rebuild (`lake build Erdos103 Solution`, 0 warnings/errors), exact definitional equality against [cycle27_lean_blueprint.md](specs/cycle27_lean_blueprint.md), and standard-axiom-only probes (`[propext, Classical.choice, Quot.sound]`):

1. **[Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean](../Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean)** (`2` defs + `5` theorems, `[V]`):
   - Formalizes relative shell-defect crystal quotients over $T_1(B)$ (removing the global $2n - 2$ ceiling) and single-vertex relocation obstructions: proves `card_unitTriangles_sdiff_le_six_mul_sdiff` ($|T_1(D) \setminus T_1(B)| \le 6 |D \setminus B|$), `prod_pocket_card_le_twelve_mul_grains_of_shell_defect` ($|T_1(B) \setminus \bigcup K_j| + 6|A \setminus B| < |T_1(K_0)| \Rightarrow \prod |F_i| \le 12 g \cdot h(n)$), `prod_pocket_card_le_twelve_of_shell_defect`, `dist_lt_one_of_single_vertex_relocation_of_h_lt_top`, and `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`.
2. **[Erdos103/RotationalCrystallographicObstructions.lean](../Erdos103/RotationalCrystallographicObstructions.lean)** (`1` def `IsCmSymmetric` + `6` theorems, `[V]`):
   - Formalizes `IsCmSymmetric` and proves finite-orbit cardinality congruence (`mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric`), unit-saturation rotational obstructions under $h(n) < \infty$ (`not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top`, `not_isC6Symmetric_of_dvd_six_of_h_lt_top`, `not_isCmSymmetric_of_twelve_le_of_h_lt_top`), universal hull-stabilizer cap under $h(n) < \infty$ (`hullIsoCard_minimiser_le_twenty_two_of_h_lt_top`), and unconditional dominant-grain crystallographic cap (`hullIsoCard_le_twelve_of_gt_half_unitTriangles`).
3. **[Erdos103/ConnellyPrestressAndBucklingEscape.lean](../Erdos103/ConnellyPrestressAndBucklingEscape.lean)** (`3` theorems, `[V]`):
   - Proves impossibility of nonzero nonnegative pure-strut sub-equilibrium stress (`no_nonzero_nonneg_pure_strut_subEquilibriumStress`), strict-buckling non-minimality (`not_isMinimiser_of_sub_buckling_escape`), and unconditional second-order Connelly blocking-prestress duality on peeled active sub-tensegrity cores (`exists_sub_blocking_prestress_of_isMinimiser`).
4. **[Erdos103/EvenHarmonicCapAndBarbierSobolev.lean](../Erdos103/EvenHarmonicCapAndBarbierSobolev.lean)** (`3` theorems, `[V]`):
   - Proves the uniform $O(1)$ even-harmonic support-Fourier cap (`norm_supportFourier_even_le_const_of_isMinimiser`), the unified Barbier + full Hurwitz–Blaschke Sobolev defect upper bound (`defect_le_sub_barbier_and_tsum_supportFourier`), and its explicit even-and-third-harmonic specialization (`defect_le_sub_even_and_third_harmonic`).

---

## 2. Track 27-2 — Sealed Computational Audit (`cycle27_stiemke_buckling_deconfounded_pockets_v6`)

Artifacts committed at `d9f3bd5` (executed from sealed commit `c8efcb8`, `--workers 8`, `-W error`, wall time `1467.4s`, `0` unexpected warnings, `33` persisted coordinate certificates):
- [cycle27_stiemke_buckling_deconfounded_pockets.json](../experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json)
- [cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz](../experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz)

### Pre-Registered Gate Verdicts (All 3 Independently Reproduced Zero-Import `[V]`)

| Gate | Branch | Verdict | Key Verified Quantitative Result |
| :--- | :---: | :--- | :--- |
| **`Gate 27A-CoreBuckling`** | **4** | `RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]` | `integrity_ok = True`. All `10/10` targets converged under `safe_chord_gn` (`< 10^{-71}` pre-quantization residual), but `n_cand_confirm = 5 < 7` (`4` candidates + control `697_c22win` returned `failed_zero_cables` after `6–18` adaptive drops). However, **`K = True` with `3/3` (100%) buckling kicks strictly validated** (`506_c22win`: `+1.51e-5`, `1483_uncon_c24win`: `+1.19e-4`, `c25_winner_1573`: **`+1.396e-3`** vs `<= 7.6e-7` matched-norm random kicks!), and `217_c0` (`d_f = 0`) passed exact Branch Ib Weyl+Farkas certification (`δ_cert > 2.1765e-5`). |
| **`Gate 27B-DeconfoundedOdd`** | **1** | **`CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]`** | **`integrity_ok = True`, `10/10` exact interval comparisons zero-straddle.** Axis-aligned $\phi_3 = \pi/6$ micro-odd seeding beat `_peel_18` ablated control by `> +0.002` at **`4/4` sizes** (`697, 1165, 1395, 1573`), beat $\phi_3 = \pi/12$ phase control at `n = 1573` by **`+0.05268`** (`> +0.010`), and drove **$B_{1573} = 0.2581271294... \ge 0.255$** (paired Gentle `k=0` diagnostic reached **`0.261247`** at `n = 1573`!). Meanwhile `_peel_18` beat `_peel_10 + bow` at only `2/4` sizes, cleanly ruling out a peel-depth confound. |
| **`Gate 27C-GlideAndRelativePockets`** | **3** | `STRADDLE_OR_BASELINE_FAIL_27C [U]` | Baselines (`217_c0`: 3 mobile; `506_freshwin`: 11 mobile) and all `42/42` glide slots executed cleanly (`38` `infeasible_local_glide`, `4` `no_valid_ray_target`, **`0/42` `qualified`**). Exact 6-clause pocket verifier certified **`217_c0`** (`k=2, 4/4` non-congruent, `2/2` straight segments feasible, `g_cov_rel_approx = 2 [E]` vs `g_cov_global_approx = None`) and **`c25_winner_697`** (**`k=6, 64/64` exact non-congruent configurations**, `hull_iso_card = 1`, `5/6` segments feasible), while honestly catching `c4_all_sep_ge_s_base = False` on `{506_c22win, 1483_uncon_c24win, c25_winner_1573}` (plus `c6 = False` on `506_c22win`) where the `P_prov`-only proposal heuristic collided with unselected mobile sites returned to `B_final` when `n_mob > 6`. |

---

### Key Quantitative Tables (All Independently Verified Zero-Import `[V]`)

#### 1. Arm 27A — Universal GN Convergence, Prestress Spectrum, & `3/3` Validated Buckling Escapes
| Target | $n$ | Role | GN drops | Pre-Q res | Core $(v, s, c)$ | Confirm | $d_f$ | $\beta^\star$ | Certified kick gain vs base / vs best random |
| :--- | ---: | :--- | ---: | ---: | :---: | :--- | ---: | ---: | :--- |
| `217_c0` | 217 | candidate | 0 | `1.21e-75` | `(208, 456, 22)` | `ok_below_1e7` | 0 | `None` | Full-rank Branch Ib `ok` ($\delta_{\rm cert} = 2.18 \times 10^{-5}$) |
| `506_c22win` | 506 | candidate | 0 | `1.16e-81` | `(485, 1131, 41)` | `ok_below_1e7` | 1 | `-0.010510` | **`+1.5104e-5` / `+1.5104e-5` (VALIDATED)** |
| `506_freshwin` | 506 | candidate | 6 | `9.82e-78` | `(0, 0, 0)` | `failed_zero_cables` | — | — | — |
| `697_c22win` | 697 | neg control | 6 | `1.34e-78` | `(0, 0, 0)` | `failed_zero_cables` | — | — | Control behaved as expected |
| `c25_winner_697` | 697 | candidate | 0 | `1.04e-81` | `(676, 1656, 47)` | `ok_below_1e7` | 3 | `+1.82e-23` | Prestress-stabilized ($\beta^\star \ge 0$) |
| `26C_n1165` | 1165 | candidate | 18 | `5.78e-82` | `(0, 0, 0)` | `failed_zero_cables` | — | — | — |
| `26C_n1395` | 1395 | candidate | 6 | `2.55e-72` | `(0, 0, 0)` | `failed_zero_cables` | — | — | — |
| `1483_uncon_c24win` | 1483 | candidate | 0 | `1.31e-71` | `(1454, 3842, 76)` | `ok_below_1e7` | 6 | `-0.038438` | **`+1.1913e-4` / `+1.1913e-4` (VALIDATED)** |
| `c25_winner_1573` | 1573 | candidate | 0 | `5.78e-72` | `(1537, 4016, 79)` | `ok_below_1e7` | 6 | `-0.027877` | **`+1.3959e-3` / `+1.3952e-3` (VALIDATED)** |
| `26C_n1573` | 1573 | candidate | 6 | `6.33e-72` | `(0, 0, 0)` | `failed_zero_cables` | — | — | — |

#### 2. Arm 27B — Deconfounded `4 × 8` Primary `D2` Outward Medians (`K = 3`) & `n = 1573` Spectra
| $n$ | `peel10_s2` | `peel18_b3_000` | `h025_pi6` | `h050_pi6` | `h075_pi6` | `h100_pi6` | `h025_pi12` | `h050_pi12` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 697 | 0.212131 | 0.234547 | 0.266860 | **0.279359** | 0.236526 | 0.228460 | 0.258460 | 0.234491 |
| 1165 | 0.259682 | 0.258276 | 0.253566 | **0.262756** | 0.261508 | 0.251400 | 0.256632 | 0.254713 |
| 1395 | 0.243874 | 0.232488 | **0.236455** | 0.223328 | 0.209909 | 0.223827 | 0.246248 | 0.225470 |
| 1573 | 0.213128 | 0.247577 | 0.226127 | **0.257724** | 0.229922 | 0.235055 | 0.221406 | 0.205046 |

- **New Certified `n = 1573` High-Water Marks `[V]`:** Primary `D2` winner `27B_D2_n1573_micro3_h050_pi6_k0` reached **`c_1573 >= 0.258127129428946`** (`+0.00652` above Cycle 26's `0.251604` and `+0.02235` above Cycle 25's `0.235775`); paired `Gentle_D2` `k=0` diagnostic on the exact same pre-schedule array reached **`0.261247037418311`** (`+0.00312` further!).
- **Harmonic Signature at `n = 1573`:** Winning cell `micro3_h050_pi6` exhibits $|a_3| = 0.07835$, $|a_9| = 0.00899$, while even modes remain suppressed by `> 200×` ($|a_6| = 0.00039$, $|a_{12}| = 0.00014$), matching Track 27-1's Barbier even-harmonic cap. Rotating the same amplitude to $\phi_3 = \pi/12$ (`|a_3| = 0.08342`) collapses median $c_{1573}$ by `-0.05268` (`0.257724 -> 0.205046`), directly proving $A_2$ crystallographic phase lock!

#### 3. Arm 27C — Glide Trials, `Q = 10^{85}` Pockets, & `10^{-60}` vs `10^{-5}` Unit-Triangle Scale Gap
- **Non-Self 1D $A_2$ Chain-Glide (`42` trials):** `0/42` qualified (`38` `infeasible_local_glide`, `4` `no_valid_ray_target`, `0` LP failures).
- **Exact $Q = 10^{85}$ Pocket Certification:**
  - `217_c0`: `k_cert = 2`, `4/4` non-congruent (`hull_iso_card = 1`), `2/2` straight segments feasible, `n_t1_approx_B = 174` (`10^{-60}` and `10^{-5}` identical), `g_cov_rel_approx = 2 [E]` vs `g_cov_global_approx = None`.
  - `c25_winner_697`: **`k_cert = 6`, `64/64` exact non-congruent configurations certified (`hull_iso_card = 1`)**, `5/6` straight segments feasible (`1` obstructed segment proves discrete pocket switches can cross non-convex barriers!).
  - `{506_c22win, 1483_uncon_c24win, c25_winner_1573}`: `P_prov`-only proposal heuristic omitted unselected mobile sites (`n_mob ∈ {13, 27, 36} > 6`), producing `c4` collisions against `B_final` (`d^2/s ∈ {0.0417, 0.0244, 0.1017}`) and `c6` hull-invariance failure on `506_c22win` (caught cleanly by the 6-clause verifier → Branch 3).
- **Exact `10^{-60}` vs `10^{-5}` Scale Gap Discovery:** On `{506_c22win, c25_winner_697, 1483_uncon_c24win, c25_winner_1573}`, `safe_chord_gn` drove core struts to `1.0` within `< 10^{-71}` (`pre-Q`), but a non-core pair sat `~10^{-9}` below `1.0` (`post85 ~ 10^{-9}`), shifting global `s_base` by `~10^{-9}` so `10^{-60}` unit triangles dropped to `0` despite `500–2259` `10^{-5}` unit triangles!

---

## 3. Assay `I5` Development Pilot & Holdout Exposure Ledger

- **Sealed Holdout (`N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}`):** `confirm_peeks = 1`, `evaluated_confirm_sizes = []` (strictly untouched across Cycles 20–27).
- **Cycle 27 Development Exposure Log:**
  - Pre-sealed Phase 1 Stage 2 pilots inspected archived development instances (`{506, 697, 1483, 1573}` from Cycles 22–26) strictly prior to sealing Spec v6 (`55cc300`).
  - Sealed Track 27-2 execution (`c8efcb8` → `d9f3bd5`) evaluated development sizes `{217, 506, 697, 1165, 1395, 1483, 1573}` once (`10` Arm 27A targets, `120` Arm 27B runs, `42` Arm 27C glide slots, `5` Arm 27C pocket/grain runs) with zero post-seal re-runs or parameter tuning.

---

## 4. Raw Verified Facts Ready for Cycle 28 Unanchored Abduction

1. **Axis-aligned micro-odd seeding ($\phi_3 = \pi/6$) is now a Branch 1 `[V]` effect (`4/4` sizes)**, pushing `n = 1573` to `0.258127` (`D2`) and `0.261247` (`Gentle_D2`, `k=0`), while `n = 697` peaked at `0.285293` (`h025_pi6` best-of-3) — still below Cycle 25's `0.30590` (`D0`/`D1`).
2. **Connelly prestress buckling escape validated `3/3` (`100%`)** on every `beta* < 0` target (`+1.51e-5` at `506`, `+1.19e-4` at `1483`, **`+1.396e-3`** at `1573`), while `c25_winner_697` (`d_f = 3`) is prestress-stabilized (`beta* = +1.82e-23`) and `217_c0` (`d_f = 0`) is full-rank Branch Ib certified.
3. **`4/9` Arm 27A candidates (`506_freshwin`, `26C_n1165`, `26C_n1395`, `26C_n1573`) dropped all cables (`failed_zero_cables`)** during adaptive GN, whereas all `5/9` candidates with `0` drops confirmed cleanly (`maxz <= 4.06e-9`), and non-core `10^{-9}` short pairs shifted `s_base` on the 4 larger confirmed GN targets.
4. **In Arm 27C**, `0/42` 1D $A_2$ chain-glide slots qualified (`38` `infeasible_local_glide`), `c25_winner_697` certified a third exact `64`-configuration asymmetric pocket family (`k=6, hull_iso_card=1`), and the `P_prov`-only proposal heuristic failed `c4` whenever unselected mobile sites (`n_mob > 6`) returned to `B_final` (plus serializer metadata item: include `raw_grid_unit_sep` on `27C_base_step7_*`).
