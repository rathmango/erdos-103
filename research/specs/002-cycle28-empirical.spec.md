# Spec 002: Cycle 28 Empirical & Exact `Q = 10^85` Audit (`N_DEV` Only — Zero `N_CONFIRM` Exposure)

- Version: v1 (supersedes: none)
- Date (UTC): 2026-12-06T01:42Z
- Regime: `empirical` (`domains-math.md`, `I4.a`, `I5.c`)
- Question: On `N_DEV` candidates, (A) do passive-rattler re-centering and event-driven homotopy/buckling jamming resolve the Cycle 27 `10^{-9}` shift & `failed_zero_cables` artifacts and drive `n_mob -> 0` on `beta* >= 0` cores (`H1 + P4 + P3b`), (B) do exact circular-arc `pi_0(F_i)` and baseline-consistent `m in {1, 2, 3}` MWIS pocket audits confirm `H2` (`k_disc^(m=1) = 0`) or `H4` (cooperative jammed switches), and (C) does `D_3` vs `D_6` show period-2 Bragg-row commensurability oscillation (`H3`)?
- Hypothesis family: Competing Cycle 28 mechanisms `{H1 + P4 + P3b, H2, H4, H3}` converged in `research/decisions/001-cycle28-direction.md`; prior `N_DEV` trials: `explore_trials = 27`.
- Inputs (sealed in `research/seals/002-cycle28-empirical.seal.json`):
  - `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json`
  - `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`
  - `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`
- Oracle / metric: Exact arbitrary-precision integer-grid certification (`Q = 10^85` for Gates 28A/28B; `Q = 2^40` for Arm 28C optimization scans and `Q = 10^85` for any `n in {61, 91}` record beat) verifying pairwise `min_dist >= 1` (`d2_int >= Q^2` or exact normalized ratio `max_d2 / min_d2`), exact diameter `D`, second-order defect `c_n = sqrt((2 sqrt(3) / pi) n) - D`, Connelly `beta*`, exact circular-arc `pi_0(F_i)`, and `c1–c6` + `|T_1(K_0)|` crystal-quotient criteria. Certified in `C004`–`C006`.
- Splits & Holdout Firewall (`I5.c`):
  - `explore = N_DEV` (all sizes strictly disjoint from `N_CONFIRM`).
  - `confirm = N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (peeks used/budget: `1/1`, **SEALED / FORBIDDEN**; `evaluated_confirm_sizes` MUST equal `[]`; `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be read, opened, or stat'd).

## Arms & Pre-Registered Protocols

### Arm 28A-1 — Chebyshev Max-Clearance Rattler Re-Centering (`H1(a)`)
- **Targets (5 `Q = 10^85` cores from Cycle 27 coords):** `27A_gn85_217_c0` (control), `27A_gn85_506_c22win`, `27A_gn85_c25_winner_697`, `27A_gn85_1483_uncon_c24win`, `27A_gn85_c25_winner_1573`.
- **Procedure:** Freeze `V_core` exact coordinates bit-for-bit (`0` displacement on `V_core`). For `A \ V_core`, solve max-clearance LP/SLP (iterated sequential linear programming with exact step-acceptance check) maximizing `delta = min(min_{u != v} (||x_u - x_v|| - 1), min_{u != v} (D_core - ||x_u - x_v||))` over `x_v` (`v in A \ V_core`), then re-certify the full `n`-point configuration at `Q = 10^85` and count exact unit triangles `|T_1(K_0)|` within `10^{-60}` tolerance.

### Arm 28A-2 — Event-Driven Contact Activation & Iterated Connelly Buckling-GN (`H1(b) + P4 + P3b`)
- **Targets:**
  - Group I (zero-cable recovery — 9 candidates): `27A_gn85_506_freshwin`, `27A_gn85_697_c22win`, `27A_gn85_26C_n1165`, `27A_gn85_26C_n1395`, `27A_gn85_26C_n1573`, plus Cycle 27B micro-odd winners `27B_winner_n697_q40`, `27B_winner_n1165_q40`, `27B_winner_n1395_q40`, `27B_winner_n1573_q40`.
  - Group II (iterated buckling-to-stability — 3 `beta* < 0` saddle cores): `27A_gn85_506_c22win`, `27A_gn85_1483_uncon_c24win`, `27A_gn85_c25_winner_1573`.
- **Procedure:** Replace one-way cable drop with event-driven contact activation (compressing via smooth penalty/L-BFGS + exact collision-pair activation into the active strut/cable set before permitting any negative-multiplier cable deletion), and for Group II run up to `5` outer rounds of `safe_chord_gn (Q = 10^85) -> Connelly beta* < 0 buckling kick -> active-set re-jam` until `beta* >= 0` or cap reached. Record `gn_status`, `n_v_core`, `n_mob = n - n_v_core`, `n_s_core`, `n_c_core`, `d_f`, `beta*`, `|Sym(A)|`, `|T_1(K_0)|`, and certified `D` / `c_n`.

### Arm 28B — Exact Circular-Arc Arrangement `pi_0(F_i)` & Baseline-Consistent `m in {1, 2, 3}` MWIS (`H2` vs `H4`)
- **Targets:** The 5 Arm 28A-1 re-centered `Q = 10^85` cores (`217, 506, 697, 1483, 1573`) PLUS every Arm 28A-2 `beta* >= 0` core with `n_mob > 0`.
- **Procedure:**
  1. **`m = 1` Exact Circular-Arc Arrangement Classifier (`H2`):** For every `p in A \ V_core`, construct the exact 2D boundary graph of `F(A \ {p}) = (cap_{q in B} B_closed(q, D)) \ (cup_{b in B} B^o(b, 1))` from all circle-circle intersection vertices and midpoint-verified feasible arcs, compute exact connected-component count `pi_0(F_i)`, pairwise component separation (`dist < 1` vs `>= 1`), local jamming (`unitDeg + diamDeg >= 3` at isolated vertices/extrema), and classify every separation obstacle (`sqrt(3) < ell < 2` bridge vs hull-corner pinch vs same-component circular arc — explicitly resolving `c25_winner_697`'s `1/6` obstructed chord).
  2. **`m in {1, 2, 3}` Cooperative Switch Search & Baseline-Consistent MWIS (`H4`):** On adjacent mobile clusters of size `m in {1, 2, 3}` in `A \ V_core`, search for distinct locally jammed discrete states (`>= 1` separated, `<= D` diameter, no `(n+1)`-vacancy, barrier-separated against continuous path interpolation), prune EVERY candidate state violating `>= 1` separation or `<= D` diameter against ANY unselected vertex of `A` (eliminating Cycle 27 `P_prov` `c4` collisions), solve exact MWIS on the pairwise conflict graph, and run exact `Q = 10^85` `c1–c6` + `|T_1(K_0)|` crystal-quotient certification.

### Arm 28C — Bragg-Row Commensurability Oscillation Scan & Unsealed `n in {61, 91}` Check (`H3`)
- **Targets (100% disjoint from `N_CONFIRM`):**
  - Primary 11-size Bragg-phase grid spanning two full periods of `phi_B = D / (sqrt(3)/2) mod 2` across `[28.0, 32.0]`: `N_BRAGG = {546, 561, 577, 593, 609, 626, 643, 660, 677, 697, 713}`.
  - Bonus small-$n$ curved-hexagon test: `n in {61, 91}` (`k in {4, 5}`, checking `D(91) < 1 / sin(pi / 30) = 9.5667722335...`).
- **Procedure:** For every `n in N_BRAGG`, run matched-budget multi-start optimization comparing `D_6` (`a_odd = 0`) vs axis-aligned `D_3` (`phi_3 = pi/6`, Wyckoff `1a` vertex-centered and `2b` triangle-centered), certifying every winner at exact `Q = 2^40` and recording `D`, `c_n`, `Delta c_n = c_n(D_3) - c_n(D_6)`, `phi_B = D / (sqrt(3)/2) mod 2`, and unnormalized harmonic amplitudes `|a_3|, |a_6|, |a_9|`. For `n in {61, 91}`, run `D_3` (`phi_3 = pi/6`) + unrestricted multi-start, certifying any record beat at `Q = 10^85`.

## Pre-Registered PASS / KILL Gates

- **Gate 28A-1 (`H1(a)` Rattler Re-Centering):** PASS iff on `4/4` large cores (`506, 697, 1483, 1573`), `min_{p != q} ||p - q|| >= 1 - 10^{-60}` (with `0` change to `V_core`) AND exact `10^{-60}` unit triangles `|T_1(K_0)| >= 500` on `4/4` cores. KILL `H1(a)` otherwise.
- **Gate 28A-2a (`H1(b)` Contact-Activated Jamming):** PASS iff `>= 3/4` of `{26C_n1165, 26C_n1395, 26C_n1573, 27B_winner_n1573_q40}` converge to `> 0` cables, blocking-prestress core with `< 10^{-60}` core residual. KILL `H1(b)` otherwise.
- **Gate 28A-2b (`P4/P3b` Mobility Null):** SUPPORT NULL iff at least one relaxed `beta* >= 0` core achieves `n_mob == 0`, `beta* > 0`, `|Sym(A)| == 1`; WEAKEN NULL iff every relaxed `beta* >= 0` core retains `n_mob > 0`.
- **Gate 28B (`H2` vs `H4`):**
  - `H2` (1-vertex Rattler-Illusion Null) PASS iff `k_disc^(m=1) == 0` across all audited baselines and `beta* >= 0` cores (zero genuinely path-disconnected, mutually exclusive, jammed `m = 1` pockets).
  - `H4` (Cooperative Switches) PASS iff `>= 1` baseline-consistent MWIS family (`m in {1, 2, 3}`) achieves `k_jammed >= 1` path-disconnected, mutually exclusive, locally jammed switches passing exact `Q = 10^85` `c1–c6` certification (`prod |F_i| > 12 g` recorded as strong lower-bound bonus). KILL `H4` (on tested `N_DEV` cores) otherwise.
- **Gate 28C (`H3` Bragg-Row Commensurability):** PASS iff across the 11-size `N_BRAGG` grid, `corr(Delta c_n, -cos(pi * phi_B)) >= 0.50` AND `max |a_3| <= 0.30` lattice units. Bonus PASS if `n = 91` achieves exact `Q = 10^85` certified `D < 1 / sin(pi / 30)`.

## Parity, Unknowns & Decision Rule

- **Parity:** `tol: 1e-12` on `float64` diagnostics; exact integer/rational verification (`tol = 0` on `d2_int >= Q^2` / `max_d2 / min_d2`) on all certified witnesses; waivers: `none`.
- **Unknown handling (`I6`):** Any candidate failing solver convergence, hitting the 5-round buckling cap with `beta* < 0`, or yielding inconclusive `beta*` (within `|beta*| <= 10^{-18}`) is reported explicitly as `[U]` with `n_unknown` count; never imputed or omitted.
- **Decision rule after the run:** All Track 28-2 outputs and Track 28-1 Lean 4 proofs go to the unexposed `L3` Verifier (`research/audits/001-cycle28-l3-audit.md`) before any PASS/KILL claim is promoted to `[V]` in `research/ledger.md`.
