# Cycle 17 — H4a `v3.1` Census Mandatory Caveats, Honest Counts & Contact-Monotonicity Robustness Addendum

*(Authorship note per `assay` `I7.b`: This addendum is Lead-authored to incorporate all 10 mandatory corrections/caveats from Opus's independent Phase 2 Part B audit [`docs/verifications/cycle17_phase2_partB_opus_audit.md`](cycle17_phase2_partB_opus_audit.md) without mutating the sealed output file `experiments/results/cycle17_h4a_jamming_census.json`.)*

---

## 1. Honest Corrected Tier-A Summary Counts (`71` Eligible Runs, `tol = 1e-9`)

| Metric | Raw JSON Field | Honest Audited Value | Audit Note (`Phase 2 Part B`) |
|---|---|---|---|
| Eligible Tier-A runs | `71` | **`71`** (`28` C15 + `43` C16) `[V]` | 4 C16 runs (`kkt=True, sep=False`) excluded & logged; supplemental `C16 902 a2_reul3_09` strictly separate. |
| Stage-1 zero rattlers | `5` *(artifact)* | **`3 / 71`** (`0 / 9` winners) `[V]` | Raw `5` erroneously included 2 Stage-1 `solver_unknown` runs (`C16 1057 a2_disk_00`, `a2_disk_12`; Opus independent check gives `25` and `31` rattlers). The true `3` are `C15 curved_hex_0` at `n ∈ {127, 217, 331}`. |
| Completely unilaterally jammed | `3` | **`3 / 71`** (`0 / 9` winners) `[V]` | Exclusively the 3 inferior `curved_hex_0` basins (`n = 127, 217, 331`). Contrast Tier B (`56` runs, `[E]`): `18 / 56` jammed, `0 / 56` `|E⁺| > 0`, `0 / 56` `nullity > 0`. |
| Stage-2 `\|E⁺\| > 0` (Stage-2 OK) | `41` *(artifact)* | **`39`** (of `63` Stage-2-OK runs; `6 / 9` winners) `[V]` | Raw `41` included 2 Stage-2 `solver_unknown` runs with partial `E⁺` (`C16 697 a2_disk_04` partial 3; `C16 1057 a2_reul3_01` partial 17) whose `n_V_E_plus = 0` was inconsistent. |
| Exact-`Fraction` certified release | `22` | **`22` exact-valid `[V]` (`20` contact-monotone robust, `2` float-gap-dependent at `ε = 10⁻⁸`)** | All `3` certified Tier-A winners (`C15 331 a2_disk_1`, `C16 697 a2_disk_02`, `C16 902 a2_disk_06`) are contact-monotone robust (`[V]`). |
| Strict diameter decrease at cert | `1` | **`0` genuine KKT anomalies** (`1` float-tie artifact) `[V]` | `C16 902 a2_reul3_07` has `Δρ²/ρ² = -1.01 × 10⁻¹⁵` (`min_d2(10⁻³) = 1 + 2.0 × 10⁻¹⁵ ≥ 1`), 6 orders of magnitude below the `10⁻¹⁰` KKT residual — a `strict_decrease_float_tie`, NOT an optimality contradiction. |
| `n_unknown` (`[E]` solver-path-dependent) | `29` | **`11` run-level + `18` Stage-3 direction-level partial** | Run-level (`11`): `2` Stage 1 (`1057 a2_disk_00`, `a2_disk_12`) + `6` Stage 2 + `3` witness LP (`697 disk_00`, `902 reul3_11`, `1057 disk_06`). Direction-level (`18`): `1–118` of `~1002` directions unsolved per run. |
| Stage-3 `eq_infeasible_gt_1e9` | *(unaggregated)* | **`7 / 71`** (`E⁺`-fragility diagnostic) `[V]` | Reflects `τ_σ = 10⁻⁶` sitting only `10×` above HiGHS `10⁻⁷` feasibility tolerance, admitting a tiny-stress edge into `E⁺` (`902 a2_disk_10` is equilibrium-feasible to `2.1 × 10⁻¹³` under Opus's 8-edge `E⁺`). |

---

## 2. Disclosed Spec Deviation & Mandatory Caveats (Opus Phase 2 Part B, Items 1–10)

1. **Stage-1/2 Fallback Deviation (`I4.b` disclosure):** In `audit_c17_multibody_jamming.py`, `solve_lp_fallback` had `allow_status2_fallback=False` for Stages 1 and 2, returning early on HiGHS `status = 2` (infeasible) without trying Step 3 (`presolve=False`). This deviated from `spec §3.2` and caused the 2 Stage-1 `solver_unknown` runs (`C16 1057 a2_disk_00` vertex 630 and `a2_disk_12` vertex 320), both of which Step 3 solves cleanly.
2. **"Uncertified" ≠ "Jammed":** All 3 uncertified `|E⁺| > 0` Tier-A winners (`C15 217 a2_reul3_1`, `C16 506 a2_disk_06`, `C16 1057 a2_disk_04`) were blocked solely by **pinned Stage-1 rattlers** (`92`, `374`, `914`) held fixed during the finite-move test (`[V]`).
3. **Stage-3 Admissible `μ* < 0` Interpretation:** On `C15 217 a2_reul3_1` and `C16 697 a2_disk_02`, Opus independently confirmed a genuine primal second-order descent (`κ ≈ 2.5 × 10⁻³..2.7 × 10⁻³ > 0`) on the tight Stage-3 framework `S_1` (`[V]` model-level), while full-packing second-order sub-optimality remains **`[U]`** because pinned Stage-1 rattlers block exact quadratic arcs.
4. **Solver-Path Dependence (`[E]`):** `n_unknown`, the `(B, τ_σ)` grid at `n = 1057`, and `τ_σ = 10⁻⁷` cells are solver-path-dependent `[E]`; the primary `n = 1057` cell `(10, 10⁻⁶)` reproduces (`|E⁺| = 18, |V(E⁺)| = 25`).
5. **Anchor Tie-Breaking (`Finding 2.2`):** Future specs should define "longest tight cable" in exact `Fraction` `d²` (a 1-ULP float tie flipped the anchor at `C16 902 a2_reul3_07` without affecting `M_canon` or certification).
6. **Pre-Push Sanitization Reminder (`S6.1`):** Before any public push or release, redact operational Dispatch/Terminal IDs, local workspace paths, arXiv endorsement codes, and third-party email addresses from `docs/RESEARCH_PROTOCOL.md`.

---

## 3. Exact-`Fraction` Contact-Monotonicity Robustness Across All 22 `[V]` Certificates

Testing exact `Fraction` `min_{e ∈ E_s} (d²_e(ε_cert) - d²_e(0)) ≥ 0` and `max_{e ∈ E_c} (d²_e(ε_cert) - d²_e(0)) ≤ 0` across all 22 exact-valid Tier-A certificates (Opus independently audited 10 robust + 1 non-robust `506 a2_disk_02` `[V]`; Lead extended the exact-`Fraction` check to all 22):

- **Contact-monotone robust (`20 / 22`):** All 20 certificates with `ε_cert ≥ 1/10⁶` (`min_s_chg = 0`, `max_c_chg = 0`, moving contacts open by `O(ε²)`), including all 3 certified winners (`C15 331 a2_disk_1` `|M|=1`, `C16 697 a2_disk_02` `|M|=2`, `C16 902 a2_disk_06` `|M|=2`) and large coupled clusters up to `|M|=5` (`C16 902 a2_reul3_07`) and `|M|=6` (`C16 1057 a2_reul3_05`).
- **Exact-valid but float-gap-dependent (`2 / 22`, both `ε_cert = 1/10⁸`):**
  - `C16 n = 506 a2_disk_02` (`|M| = 2`, `min_s_chg = -1.476 × 10⁻¹⁵`, `[V]` by Opus);
  - `C16 n = 1057 a2_disk_08` (`|M| = 2`, `min_s_chg = -9.735 × 10⁻¹⁵`, Lead exact check matching Opus's `ε = 10⁻⁸` flag).
