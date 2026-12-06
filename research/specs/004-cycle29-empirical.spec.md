# Spec 004: Cycle 29 Empirical & Certificate Audit (`N_DEV` Only — Zero `N_CONFIRM` Exposure)

- Version: v1 (supersedes: none)
- Date (UTC): 2026-12-06T04:30Z
- Regime: `empirical` (`domains-math.md`, `I4.a`, `I5.c`)
- Question: On strictly `N_DEV` configurations, (29A) does rank-2 conical peeling certify `1483-final` (`1459 -> 1453`) to `d_f = 0` and does cable-pinned outward activation resolve `failed_zero_cables` on `n ≥ 1165` (`H2 + P3`), (29B) does boundary-to-rattler vacancy annihilation strictly beat `506-final` (`D = 23.29651196`, `n_mob = 13`) (`H1/P4`) and does `C_3` chiral `(L,L,L)` beat `D_3` `(M,M,M)` with equal-`D` `(L,L,R)` on `n ∈ {609, 678, 697}` (`H5`), and (29C) does `-sin(π φ_B)` replicate out-of-sample on 12 fresh sizes inside `704 < n < 913` (`P2 + H3` vs `P4`)?
- Hypothesis family: Competing Cycle 29 mechanisms `{P3+H2, H1/P4, H5, P2+H3 vs P4}` converged in `research/decisions/003-cycle29-direction.md`; prior `N_DEV` trials: `explore_trials = 28`.
- Inputs (sealed in `research/seals/004-cycle29-empirical.seal.json`):
  - `experiments/results/cycle28_pocket_jamming_bragg.json`
  - `experiments/results/cycle28_pocket_jamming_bragg_coords.json.gz`
  - `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`
- Oracle / metric: Exact big-integer squared-distance ratio certification (`Q = 10^85` for Arms 29A & 29B-1; `Q = 2^40` for Arms 29B-2 & 29C with ALL winning coordinates persisted in `cycle29_sector_vacancy_bragg_coords.json.gz` for `L3` `[V]` verification), SVD rigidity nullity `d_f`, Stiemke blocking prestress margin `t* > 0`, `|Sym(A)|`, and exact normal-arc support Fourier amplitudes `|a_3|, |a_6|, |a_9|`.
- Splits & Holdout Firewall (`I5.c`):
  - `explore = N_DEV` (all sizes strictly disjoint from `N_CONFIRM`; Arm 29C sizes strictly inside `704 < n < 913` AND strictly disjoint from Cycle 28's `N_BRAGG = {546..713}`).
  - `confirm = N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (peeks used/budget: `1/1`, **SEALED / FORBIDDEN**; `evaluated_confirm_sizes` MUST equal `[]`; `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be read, opened, or stat'd).

## Arms & Pre-Registered Protocols

### Arm 29A — Certification Repair (`P3 + H2`)
- **29A-1 (`1483-final` Zero-Motion Rank-2 Conical Peeling):** Load `28A2_g2_1483_uncon_c24win_final` (`Q = 10^85`) with ZERO coordinate changes. Iteratively peel any vertex `v` whose active member direction set `G_v = { (x_v - x_u)/‖x_v - x_u‖ : (v,u) ∈ S } ∪ { (x_u - x_v)/‖x_u - x_v‖ : (v,u) ∈ C }` fails full-rank 2D conical caging (`rank(G_v) < 2` or `0 ∉ int conv(G_v)`, which removes degree-2 collinear zero-cable strut vertices `{1123, 1128, 1133, 1166, 1167, 1168}`). Recompute SVD nullity `d_f`, Stiemke strict interior stress margin `t* > 0`, cable mass, Connelly `β*` (if `d_f > 0`), and `|Sym(A)|`. Persist certified core membership.
- **29A-2 (`n ≥ 1165` `failed_zero_cables` Forensics + Cable-Pinned Outward Activation):**
  - Targets: `{27A_gn85_26C_n1165, 27A_gn85_26C_n1395, 27A_gn85_26C_n1573, 27B_winner_n1573_q40}`.
  - Step 1 (Forensics): Log exact pre-peel vs post-3-core-peel cable count, boundary-vertex strut gap distribution (`d_min - 1` for cable-bearing vertices), and Stiemke pass-1 `z_vec` quantiles (`P3` vs `H2(b)` root-cause separation).
  - Step 2 (Fix): Run **cable-pinned outward contact activation** (holding outer cable-bearing pairs near `D` while expanding/relaxing interior slack via constrained SLTP/min-slack LP + incremental contact admission at `tol ∈ {1e-5, 1e-6}` followed by `Q = 10^85` `safe_chord_gn` + Chebyshev rattler re-centering + rank-2 conical peeling + Stiemke LP). Persist all converged `Q = 10^85` certificates.

### Arm 29B — Non-Local Vacancy Annihilation & `D_3` Chiral Sector Isomerism (`H1/P4 + H5`)
- **29B-1 (`506-final` Non-Local Boundary-to-Rattler Vacancy Annihilation):**
  - Baseline: `28A2_g2_506_c22win_final` (`D = 23.296511960028288`, `n_mob = 13`, `d_f = 0`).
  - For each of the 13 rattlers `r ∈ A \ V_core_ids`, test removing up to 3 highest-cable-degree extreme vertices `u ∈ ext(V_core)` (up to `39` trials) and inserting `u` into a locally re-triangulated/perturbed patch of radius `r_patch ∈ {2.5, 3.5}` around `r` (increasing local patch count by `+1`), followed by SLTP compression (`r0 = 0.08`, `max_iter = 220`, `polish_iters = 80`) + `Q = 10^85` `safe_chord_gn` + Chebyshev re-centering + rank-2 conical peeling + Stiemke certification! If any trial strictly beats `D < 23.29651196 - 1e-6`, run up to 3 greedy cascade rounds on the best improved state. Persist the best `Q = 10^85` certificate.
- **29B-2 (`D_3` Chiral `(L,L,L)` vs Achiral `(M,M,M)` vs `(L,L,R)` Empirical Test):**
  - Targets (strictly `N_DEV`, `n ≡ 0, 1 mod 3` in the `2b + D_3` Bragg regime): `n ∈ {609, 678, 697}`.
  - At each `n`:
    1. Run matched-budget exact **`D_3`-achiral (`(M,M,M)`)** optimization (enforcing both `120°` rotation `ρ` and mirror reflection `σ_1`) vs exact **`C_3`-chiral (`(L,L,L)`)** optimization (enforcing `120°` rotation `ρ` only, starting from chiral-perturbed `2b` `|a_3| = √3/12` seeds), quantifying exact `Q = 2^40` `D(MMM)` vs `D(LLL)` and chirality distance `min_σ Hausdorff(A_LLL, σ(A_LLL))`.
    2. On the best `C_3` `(L,L,L)` winner, construct the **Sector-3 reflected state `(L,L,R)`** by partitioning the outer mantle into 3 `< 60°` angular sectors around `0°, 120°, 240°` and reflecting Sector 3 across its bisector `σ_3`, recording both the rigid-flipped `D_pinned(LLR)` (with scaffold frozen) and unconstrained SLTP-relaxed `D_relaxed(LLR)` (`Q = 2^40` persisted!) plus exact non-congruence (`|Sym(LLL)|` vs `|Sym(LLR)|`).

### Arm 29C — Out-of-Sample Bragg-Row Confirmation in `N_CONFIRM`-Free Corridor (`P2 + H3` vs `P4`)
- **Sample (12 sizes strictly inside `704 < n < 913`, zero `N_CONFIRM` overlap, zero Cycle 28 `N_BRAGG` overlap):**
  - `N_BRAGG_29 = [720, 735, 751, 767, 783, 799, 816, 832, 849, 866, 883, 901]` (spanning two full periods `D / (√3/2) ∈ [32.20, 36.05]`).
- **Protocol:** At each `n ∈ N_BRAGG_29`, run **12 matched starts**:
  - `4` `D_6 (1a)` starts (`amp = 0.0`, `z_sh = (0, 0)`, `k_rep = 0..3`);
  - `4` `D_3 (φ_3 = π/6)` starts (`D3_2b_000`, `D3_2b_h050`, `D3_2b_a3star` initialized at theoretical `|a₃*| = √3/12 ≈ 0.14434`, `D3_1a_h050`);
  - `4` unbiased **random-disk** starts (`P4` seed-bias control, `k_rep = 0..3`).
- Optimize every start with `D2_hybrid_v2` + exact `Q = 2^40` monotonic polish, **PERSISTING ALL 36 WINNING `Q = 2^40` COORDINATE CERTIFICATES** (`best D_6`, `best D_3`, `best rand` per `n`) in `cycle29_sector_vacancy_bragg_coords.json.gz`. Compute `Δc_n := c_D3 - c_D6`, `φ_B := min(D_D3, D_D6) / (√3/2) mod 2`, support Fourier `|a_3|, |a_6|, |a_9|`, and empirical outer belt thickness `δR_shell := D/2 - R_grain(K_0)` from exact `A_2` grain vertices.

## Pre-Registered PASS / KILL Gates

- **Gate 29A-1 (`H2(a)` `1483-final` Rank-2 Peeling):** PASS iff zero-motion rank-2 conical peeling on `1483-final` yields `d_f == 0`, strictly proper Stiemke prestress `t* > 1e-10` with positive cable mass, and `|Sym(A)| == 1` (`L3` `[V]`). KILL `H2(a)` otherwise.
- **Gate 29A-2 (`H2(b)` `n ≥ 1165` Recovery):** PASS iff `>= 3/4` of `{26C_n1165, 26C_n1395, 26C_n1573, 27B_win_n1573}` converge to `Q = 10^85` cores with `cables > 0`, core residual `< 10^{-60}`, and valid Stiemke prestress (`L3` `[V]`). KILL `H2(b)` otherwise.
- **Gate 29B-1 (`H1/P4` Vacancy Annihilation on `n = 506`):** CONFIRM `H1/P4` SUBOPTIMALITY iff any vacancy-annihilated `Q = 10^85` Stiemke-certified core achieves `D_new < 23.29651196 - 1e-6` AND `n_mob_new < 13` (STRONG CONFIRM if `n_mob_new == 0`). WEAKEN `H1` otherwise.
- **Gate 29B-2 (`H5` `D_3` Chiral Sector Isomerism):** CONFIRM `H5` EMPIRICALLY iff at `>= 1` size in `{609, 678, 697}`, `D(LLL) < D(MMM) - 1e-5` AND `|D_relaxed(LLR) - D(LLL)| <= 1e-9` with certified non-congruence (`|Sym(LLL)| != |Sym(LLR)|`). KILL `H5` empirical mechanism on tested `N_DEV` sizes otherwise.
- **Gate 29C (`P2 + H3` vs `P4` Out-of-Sample Bragg Law — SOLE PRIMARY PHASE PREDICTOR):** PASS iff across all 12 sizes in `N_BRAGG_29`, **`corr(Δc_n, -sin(π φ_B)) >= 0.55`** (zero free phase parameters; one-sided `p < 0.032`). KILL `H3` in favor of `P4` look-elsewhere artifact otherwise. Secondary diagnostics (not gate-flipping): mean `|a_3|` of `2b` winners on `φ_B ∈ (1, 2)` vs `√3/12 ≈ 0.14434`, empirical `δR_shell`, and unbiased random-disk control correlation `corr(c_D3 - c_rand, -sin(π φ_B))`.

## Parity, Unknowns & Decision Rule

- **Parity:** `tol: 1e-12` on `float64` diagnostics; exact big-integer verification (`tol = 0` on `min_d2_int`, `max_d2_int`) on all persisted `Q = 10^85` and `Q = 2^40` certificates; waivers: `none`.
- **Unknown handling (`I6`):** Every arm explicitly reports `n_unknown` in the summary JSON (counting any LP failure, non-converged GN, or `|β*| <= 1e-18` inconclusive prestress as `[U]`, never silently re-labeled stable).
- **Decision rule after the run:** Both Track 29-1 (`Erdos103/SectorPatchSwitch.lean`) and Track 29-2 outputs go to the unexposed `L3` Verifier (`research/audits/002-cycle29-l3-audit.md`) before any claim is promoted to `[V]` in `research/ledger.md`.
