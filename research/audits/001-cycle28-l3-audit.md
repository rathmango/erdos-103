# Audit 001 — Cycle 28 Independent `L3` Verification (Track 28-1 Lean 4 + Track 28-2 Empirical)

- Date (UTC): 2026-12-06T03:46Z
- Role: Independent `L3` Verifier (`roles.verifier` family; fresh context; no participation in Debate 001 / Decision 001 or in either spec's design).
- Audited tree: `research/cycle28` at `5cf9a96` (seal commit) plus untracked Cycle 28 outputs, pinned by SHA-256:

| Artifact | SHA-256 |
|---|---|
| `Erdos103/PocketSwitchObstructions.lean` (24,307 B) | `875fbde91c35e7faf2b2421943a1f54227b999d29640277cd0d00c79b6772633` |
| `experiments/results/cycle28_pocket_jamming_bragg.json` | `4152e2d09a27fa41000883fbafbf4cbf3b974daf73549e8df57845691550b6de` |
| `experiments/results/cycle28_pocket_jamming_bragg_coords.json.gz` | `5ef83c50eadda9a4a7adf67f5c88e4a90d5d5a17d3ea64a200d69b471d4df973` |
| `experiments/audit_c28_pocket_jamming_bragg.py` (pinned only; **not** audited, imported, or executed) | `ea9c2f5d6c68354e61885a1c921d0a86066a445f7bb45fb3ac4760443b846e39` |

## 0. Verdict

| Track / Gate | Reported | Independent result | Verdict |
|---|---|---|---|
| **Track 28-1** (Lean, Spec 001) | PASS | Build exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`/`ofReduceBool`. All 7 statements plus the definition match the locked spec (alpha-equivalent `Expr`). Axioms are exactly `{propext, Classical.choice, Quot.sound}`. Frozen-module diff is 0 lines. `statement_amendments = 0`. | **PASS** `[V]` |
| Seals / holdout | — | Both seals verify. Input hashes = seal = `inputs_read_sha256`. `holdout_status` matches exactly. 0 `N_CONFIRM` sizes appear in either Cycle 28 file. | **PASS** `[V]` (see §4 disclosure) |
| Gate 28A-1 (`H1(a)`) | FAIL 3/4 | Bit-for-bit core freeze OK. `min ≥ 1−10⁻⁶⁰` on 4/4 cores. `|T₁(V_core_ids)|` = {174, 496, 827, 2212, 2242}, exact parity, so 3/4 ≥ 500. | **FAIL reproduced** `[V]`, with definition sensitivity **C1** |
| Gate 28A-2a (`H1(b)`) | FAIL 0/4 | The 4 gate members all report `failed_zero_cables` with `n_c_core = 0`. No certificates exist to re-check. | **FAIL consistent** `[L]` |
| Gate 28A-2b (`P4/P3b`) | `WEAKEN_NULL_MOBILITY_PERSISTS` | 506-final: `d_f = 0`, strictly proper (Stiemke) prestress exists, `|Sym| = 1`, `n_mob = 13`. 1483-final: `d_f = 6`, `n_mob = 24`, but β* = 0 (degenerate, structurally ≤ 0). | **WEAKEN reproduced** `[V]`, with discrepancy **D2** |
| Gate 28B (`H2` vs `H4`) | H2 PASS, H4 KILL | **0/153** sites have `π₀ ≥ 2`, under exact arithmetic and at 1e-40 tolerance. No vacancies and no distant components. `k_disc^(m=1) = 0`. | **H2 PASS reproduced and strengthened** `[V]`. **H4 KILL** `[L]`. Discrepancy **D1** |
| Gate 28C (`H3`) | FAIL | `corr(Δc, −cos πφ_B) = 0.1986019612 < 0.50`. `max|a₃| = 0.2310787833 ≤ 0.30`. Bonus `n = 91` not beaten. | **FAIL reproduced** `[V]` (Arm 28C D-values are `[L]`) |

**Overall:** Track 28-1 is **PASS**. Track 28-2 is **PASS with discrepancies**: every numerical quantity I could recompute matches, and every reported gate outcome is reproduced. None of the discrepancies changes a gate verdict, but D1 and D2 correct two classifications that the ledger must not promote as reported.

- **D1 (Arm 28B, site `v = 1174` on `28A2_g2_1483_uncon_c24win_final`).** The sole reported `pi0_local = 2` is a classifier artifact. `p0` lies strictly inside the 0.226606-diameter component, with clearance `1.399e-3` and no contacts at the 1e-60 level. The true `π₀ = 1`. The reported `n_sites_pi0_ge_2` should be 0 for that target, 0/153 overall.
- **D2 (Arm 28A-2 Group II, `1483_uncon_c24win`).** `stop_reason = "prestress_stable_beta_ge_0"` is recorded with `beta* = −2.24e-23`.
  - Spec 002's unknown rule says `|β*| ≤ 1e-18` is inconclusive and must be reported `[U]`.
  - Independently, the 6 flexes are 6 degree-2 vertices, each held by two collinear struts. For every proper stress, β* ≤ 0. β* = 0 is reached only if those 12 struts carry zero stress.
  - So the core is **not** certified prestress-stable. It should not be counted as a "stable core", and the buckling loop arguably should not have stopped. The gate verdict is unchanged because `n_mob > 0` anyway.
- **D3 (`I6.c`).** The results JSON has no explicit `n_unknown` count. Group II should report `n_unknown = 2`: 1483 has inconclusive β*, and `c25_winner_1573` ended in `rejam_failed:failed_eplus_lp`.
- **C1 (Gate 28A-1 operationalization).** Spec 002 writes `|T₁(K₀)| ≥ 500`, while the run used `|T₁(V_core_ids)|`. Recounting `506_c22win` three ways:
  - largest edge-sharing grain `K₀` (this repo's usage in Cycles 26–27): **186**, so FAIL;
  - `V_core_ids`: **496**, so FAIL;
  - all `n` points: **exactly 500**, which would make the gate **4/4 PASS**. The 4 extra triangles come from the 2 frozen vertices in `V_core_gn \ V_core_ids` (299, 314), not from re-centred rattlers.

  The FAIL is robust under the repo's established `K₀` meaning, but the decision log should state the operational definition explicitly. Re-scoring post hoc under the all-points reading would be an `I4.b/I4.d` violation.

## 1. Track 28-1 — Deductive audit (`Erdos103/PocketSwitchObstructions.lean`)

| Check | Method | Result |
|---|---|---|
| Frozen modules | `git diff 5cf9a96 -- Erdos103/ Challenge.lean Solution.lean`, `git status --short`, `git diff --cached` | 0 lines. The 56 tracked `Erdos103/*.lean` modules are unchanged. The only untracked module is the new file. The root `Erdos103.lean` is also unchanged, so the new module is not wired into the default target, consistent with the 0-diff policy. |
| Spec 001 seal | `shasum -a 256` + `assay verify` | `f7a33066…49e3` matches the seal, which is anchored in `5cf9a96`. |
| Build | `lake build Erdos103.PocketSwitchObstructions` | exit 0. Separately, a from-scratch `lake env lean Erdos103/PocketSwitchObstructions.lean` produced **0 bytes of output** (no warnings or errors). |
| Forbidden tokens | grep `sorry/admit/native_decide/ofReduceBool/axiom/unsafe/implemented_by/extern/opaque/set_option` | Only docstring mentions; none in code. |
| Statement lock | Lean meta-command: elaborate each spec statement verbatim; compare with the compiled constant's type (`Expr` alpha-equality `==`, `isDefEq`, binder-info list, binder-name list); definition checked by `rfl` | **8/8 match** (definition + 7 theorems). Every theorem has `alpha_eq = defeq = binderinfo_eq = true`. Only cosmetic difference: Theorem 2 names two binders `_hp₁, _hp₂` instead of `hp₁, hp₂`. Binder names don't change the statement, so `statement_amendments = 0`. |
| Axioms | `#print axioms` via `lake env lean` on all 7 theorems | Each is exactly `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, so the frozen dependencies are also `sorry`-free. |

**Proof soundness review (by hand):**

- **T1, finiteness.** Each `x ∈ F(A∖{p})` makes `insert x (A.erase p)` a minimiser: card `n`, 1-separated, diameter ≤ `minDiam n`, which forces equality. Under `h n < ⊤`, a maximal pairwise non-congruent family `R` exists (a finite max over `range (M+1)`). Then `dist x b₁` and `dist x b₂` lie in the finite set of distances realised inside `R`, and two circles about `b₁ ≠ b₂` meet in at most 2 points. `hn : 3 ≤ n` is used, and needed, to get `b₁ ≠ b₂`. Sound.
- **T2.** Follows from T1 by the intermediate value theorem on `t ↦ dist(γ t, p₁)`: its image is an infinite interval inside a finite set. `hp₁` and `hp₂` are unused, which makes the theorem slightly stronger than stated. Sound.
- **T3.** If no open-segment point entered any `B°(b,1)`, the straight segment would be a path in `F` (the diameter part holds by convexity of closed balls), contradicting T2. Sound.
- **T4.** If `1 ≤ dist p p' ≤ D`, then `p' ∈ diamHull A`. The frozen `isUnitSaturated_of_isMinimiser_of_h_lt_top` from `Tensegrity2` then gives some `x ∈ A` with `dist p' x < 1`, which contradicts either `x = p` or `p' ∈ F`. Sound.
- **T5.** `convexHull_min` with `closedBall p' D` gives `dist p p' ≤ D`, and T4 finishes. Sound.
- **T6.** The bilinear identity `4Σ wᵢⱼ|aᵢ−cⱼ|² = 4s(1−s)|p₁q₁|² + 4t(1−t)|p₂q₂|²` is closed by `linear_combination`. Then `4s(1−s) ≤ 1`. It is unconditional and assumes nothing about `|p₁q₁|` or `|p₂q₂|`. Sound.
- **T7.** T6 with `(p, p', b₁, b₂)`. The constant √3 is sharp: two unit-distance pairs straddling a bridge of length √3 give `|pp'| → 1`. Sound.

**Vacuity:**

- T1–T4 are non-vacuous because `h 3 = 1` (`SmallN.h_three`) and `h 4 = 1` (`SmallN.h_four`) are proved in the repo. For example, at `n = 3`, `F(A∖{p}) = {p, p*}` with `dist p p* = √3 > minDiam 3 = 1`, realising T4's second branch.
- T5 needs a non-extreme point. `h 7 = 1` (`BatemanErdos.h_seven`) with the hexagon-plus-centre minimiser supplies an instance.
- T6 and T7 are unconditional and plainly satisfiable.

Caveat: T1–T5 are conditional on `h(n) < ⊤`. Their content is that any minimiser with `h(n) < ⊤` has finite single-vertex free spaces. All 153 Track 28-2 mobile sites have connected free spaces of positive extent (§2.4), so none of those numerical configurations can be a minimiser with `h(n) < ⊤`. This is context only, not a verdict on them.

## 2. Track 28-2 — Zero-import empirical audit

I wrote standalone verification scripts from scratch. They use only the Python stdlib plus `numpy`/`scipy`/`mpmath`, and import nothing from `audit_c27_*` or `audit_c28_*`. They read only the sealed inputs and the two Cycle 28 result files. Exact work uses Python big integers; high-precision geometry uses `mpmath` at 110 digits. The scripts are Tier-3 scratch and not committed; their methods are in Appendix A.

### 2.1 Seals and holdout

- `assay verify` passes on both seals, anchored in `5cf9a96`.
- My own SHA-256 and byte counts for Spec 002 and its 3 sealed inputs match the seal JSON and `inputs_read_sha256` 4/4.
- Both Cycle 28 files record `spec_id = 002-cycle28-empirical-v1` and `git_head_sha = 5cf9a96…` (the seal commit).
- `holdout_status == {"confirm_peeks": 1, "evaluated_confirm_sizes": []}` exactly, in both files.
- Every `n` field, every certificate length, and every integer embedded in a label or key, across both files, was checked against `N_CONFIRM`. The distinct sizes are `{61, 91, 217, 506, 546, 561, 577, 593, 609, 626, 643, 660, 677, 697, 713, 1165, 1395, 1483, 1573}`. **Intersection with `N_CONFIRM` = ∅.**
- The Proposer script's only references to the holdout file are a deny-list and runtime guard (checked by grep).

### 2.2 Arm 28A-1 — exact recomputation (all `C(n,2)` pairs, big-int)

All 5 certificates are at `Q = 10^85`. For each one:

- `source_cert_key` is the 27A cert.
- The `V_core_gn`, `V_core_ids`, `struts_core` and `cables_core` lists are identical to the 27A source.
- **`V_core_gn` coordinates are bit-for-bit identical**.
- The changed points are exactly the `n − |V_core_gn|` rattlers (9 / 19 / 20 / 28 / 29), none of them in `V_core_gn`.
- `min_d2_int` and `max_d2_int` are **exactly equal** to the reported integers.
- The rational `c_lo`/`c_hi` bracket contains the recomputed `cₙ`, with width ≤ 1.9e-99.

| target | D recomputed (\|Δ\| vs rep) | cₙ recomputed (\|Δ\|) | √min_d2/Q − 1 (exact) | ≥ 1−10⁻⁶⁰ | T₁(V_core_ids) mine / rep | T₁(all n) | K₀ largest grain mine / rep (#grains) | T₁ before (27A) | max core res (rel. diff) |
|---|---|---|---|---|---|---|---|---|---|
| 217_c0 | 15.099377160854923 (6.4e-16) | 0.36919551451036866 (2.3e-17) | −7.13e-86 (rep 0.0) | ✓ | 174 / 174 | 174 | 74 / 74 (8) | 174 / 174 | 1.2139585e-75 (4.9e-18) |
| 506_c22win | 23.303937651728058 (1.7e-15) | 0.31691843281836078 (1.4e-17) | −2.09e-82 (rep 0.0) | ✓ | **496 / 496** | **500** | **186 / 186** (13) | 0 / 0 | 1.5779377e-81 (1.2e-17) |
| c25_winner_697 | 27.416878267739340 (8.7e-16) | 0.30590081766221965 (1.1e-17) | −5.19e-82 (rep 0.0) | ✓ | 827 / 827 | 828 | 581 / 581 (24) | 0 / 0 | 1.4216206e-81 (3.2e-17) |
| 1483_uncon_c24win | 40.113147065313789 (3.1e-16) | 0.32497237440589730 (2.1e-17) | −2.506e-73 (Δ 8.5e-83) | ✓ | 2212 / 2212 | 2214 | 2194 / 2194 (19) | 0 / 0 | 1.3640974e-71 (6.4e-17) |
| c25_winner_1573 | 41.411322277838871 (9.3e-16) | 0.23577491988858078 (1.2e-17) | −3.446e-73 (Δ 6.0e-82) | ✓ | 2242 / 2242 | 2255 | 1289 / 1289 (34) | 0 / 0 | 1.5971305e-72 (9.6e-18) |

- `D_before` and `c_before` (27A) match to ≤ 1.2e-15. `min_all_gap_before` matches to ≤ 7.1e-28.
- Re-centred rattler minimum clearance matches the reported `min_noncore_gap_after` on all 5: 3.5527e-4, 6.5001e-6, 9.4620e-7, 6.8914e-6, 4.1664e-5.
- Minor: for 217, 506 and 697, the reported `min_all_gap_after = 0.0` is a precision-limited rounding of the exact values −7.1e-86, −2.1e-82 and −5.2e-82. This is immaterial to the gate.
- The residual definition reproduces exactly as `max(|d2_s − min_d2|, |d2_c − max_d2|)/min_d2`.
- **Gate 28A-1:** `min ≥ 1−10⁻⁶⁰` holds 4/4. T₁ jumps 0 → 496–2242. `T₁ ≥ 500` holds 3/4 (506 has 496). **FAIL, as reported.** The `K₀` sensitivity is caveat C1.

### 2.3 Arm 28A-2 — saved certificates, rigidity, Stiemke prestress, symmetry

All three certificates are at `Q = 10^85`. `min_d2` and `max_d2` match exactly. All struts are exact 1e-60 unit edges, and all cables are within 1e-60 of `max_d2`.

For the matrix tests, the rigidity matrix `R` is assembled on `V_core_ids` with members `struts_core ∪ cables_core`, using float64 coordinates normalised by √min_d2. The SVD includes structural zeros. Stresses use signs ω = +w on cables (tension) and −w on struts (compression), with w ≥ 0, solved by HiGHS LP.

| cert | D (\|Δ\|) | cₙ (\|Δ\|) | √min/Q−1 | \|V\| / n_mob / \|S\| / \|C\| | max core res | T₁(V_ids) / rep (all-n) | smallest σ (trivial → next) | d_f mine / rep | stress-space dim | Stiemke t* (all members > 0) | \|Sym(A)\| |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 28A2_g1_27B_win_n697 | 27.437485728991927 (1.7e-16) | 0.28529335640963218 (2.4e-17) | −2.32e-79 | 683 / 14 / 1685 / 52 ✓ | 1.5395778e-78 (rep identical) | 873 / 873 (873) | 11 × ≤3.4e-15 → 3.81e-3 | 8 / 8 | 382 | 6.41e-8 | 1 |
| 28A2_g2_506_c22win_final | 23.296511960028288 (9.4e-16) | 0.32434412451813058 (2.1e-17) | −7.68e-81 | **493 / 13** / 1173 / 43 | 2.41e-80 | 551 / 551 (554) | 3 × ≤2.7e-15 → **1.70e-2** (gap 6e12) | **0 / 0** | 233 | **1.31e-7** (residual 5e-17) | **1** |
| 28A2_g2_1483_uncon_c24win_final | 40.113013812657038 (9.2e-16) | 0.32510562706264841 (1.8e-17) | −3.72e-76 | **1459 / 24** / 3863 / 75 | 2.04e-75 | 2231 / 2231 (2233) | 9 × ≤5.6e-15 → 6.57e-4 (gap 1e11) | **6 / 6** | 1029 | 5.79e-8 | 1 |

- **506-final.** The bar framework is infinitesimally rigid (`d_f = 0`). A **strictly proper** blocking prestress exists, with every one of the 1216 members loaded at ≥ 1.31e-7 under Σw = 1. That is Stiemke-feasible, and the margin is 9 orders of magnitude above the equilibrium residual. Positive cable mass holds: the max-cable-mass LP gives Σ_C w = 1.84e-3, and the identity Σ_C w|e|² = Σ_S w|e|² = 0.99816 checks. With `|Sym(A)| = 1` (all isometries fixing the centroid were tested at tolerance 1e-7), Roth–Whiteley gives an infinitesimally rigid tensegrity core with `n_mob = 506 − 493 = 13 > 0`. Confirmed.
- **1483-final, discrepancy D2.**
  - The 6-dimensional flex space is exactly the 6 perpendicular motions of vertices {1123, 1128, 1133, 1166, 1167, 1168}. Each has core degree 2, with its two struts collinear. With all other vertices pinned, the local null dimension is 6, and those 12 members are all struts, with 0 cables.
  - Hence for any proper stress, the energy `fᵀΩf = −Σ_{those 12 struts} w_s|D_e f|² ≤ 0`. So **β* ≤ 0**, with equality only for stresses that leave those 12 struts unloaded.
  - A Kelley cutting-plane LP gives max λ_min ∈ [−2.9e-25, ~2e-12]. The upper end is set by LP tolerance; the natural energy scale is ~1e-4. So β* = 0 to numerical precision, consistent with the reported −2.24e-23.
  - Within the core member set, these 6 chain vertices can move perpendicular while only lengthening struts. The core is therefore **not** prestress-stable certified. Per Spec 002 it is `[U]`.
- **Gate 28A-2a.** The 4 gate members (`26C_n1165`, `26C_n1395`, `26C_n1573`, `27B_win_n1573`) all record `confirm_status = failed_zero_cables`, `n_c_core = 0`, `cert_key = null`. The 9 Group I and 3 Group II targets match the spec lists. 0/4 → **FAIL**. `[L]`: failed runs leave no certificate to re-verify.
- **Gate 28A-2b.** The only confirmed relaxed core with β* ≥ 0 is 506-final, which is rigid with `n_mob = 13`. 1483-final is `[U]` with `n_mob = 24`. `c25_winner_1573` is `[U]` (re-jam LP failure). No core reaches `n_mob = 0`, so **WEAKEN_NULL** holds however the two unknowns resolve (`n_unknown = 2`).

### 2.4 Arm 28B — exact circular-arc free-space audit (all 153 sites, 7 targets)

For every `v ∈ A ∖ V_core_ids`, I computed `F(A∖{v}) = ⋂ B̄(b,D) ∖ ⋃ B°(b,1)` in normalised units (min distance = 1, `D = √(max_d2/min_d2)`) in two stages.

**Global stage.** A grid at `h = 0.02` over the bounding box ±1.2, with Lipschitz margin `δ = h/√2`, using KD-tree 2-NN and hull-based max distance.
- On all 7 targets, **no** grid point anywhere satisfies `d(x,A) ≥ 1−δ` while inside the diametral region. So there are no (n+1)-vacancies and no distant `F` components.
- For the 35 mobile sites on `conv(A)`, I recomputed the diameter constraint with `hull(A∖{v})` to allow antipodal relocation. No candidate lies more than 0.6 from `p0`.

**Local stage.** An exact circle arrangement in `mpmath` at 110 digits inside a 0.6-radius window around `p0`:
- All unit and diameter circles that can bind, plus the window circle.
- Every pairwise intersection.
- Arcs split at **all** intersections, each kept if its midpoint is feasible.
- Union-find over arcs, ray-cast membership for `p0`.

I ran this twice: exact (τ = 1e-90) and robust (τ = 1e-40 with vertex merge at 1e-35). No component touches the window.

| target | sites | π₀ ≥ 2 mine (exact / 1e-40) / rep | chord-obstructed sites mine (depth < −1e-12) / rep | max same-comp dist mine / rep |
|---|---|---|---|---|
| 28A1_recentered_217_c0 | 9 | 0 / 0 / 0 | 4 / 4 | 0.064486541 / 0.0644865413 |
| 28A1_recentered_506_c22win | 21 | 0 / 0 / 0 | 14 / 13 | 0.39539205 / 0.3953920496 |
| 28A1_recentered_c25_winner_697 | 21 | 0 / 0 / 0 | **18 / 18** | 0.15261071 / 0.1526107090 |
| 28A1_recentered_1483_uncon_c24win | 29 | 0 / 0 / 0 | 20 / 20 | 0.13977242 / 0.1397724164 |
| 28A1_recentered_c25_winner_1573 | 36 | 0 / 0 / 0 | 31 / 31 | 0.22581397 / 0.2258139689 |
| 28A2_g2_506_c22win_final | 13 | 0 / 0 / 0 | 9 / 9 | 0.22337780 / 0.2233777989 |
| 28A2_g2_1483_uncon_c24win_final | 24 | 0 / 0 / **1** | 14 / 13 (+site 1174) | 0.23999198 / 0.2399919787 |
| **total** | **153** | **0 / 0 / 1** | | |

- Per-site parity holds on all **63** listed `same_comp_obstructed_examples`. Both `max_same_comp_dist` and `max_same_comp_chord_obstructed_dist` agree to every digit I printed (8 significant figures).
- Chord-obstructed counts depend on the graze threshold. At depth < −1e-30, a further 1–3 sites per target show tangential grazes of 1e-14 to 1e-28, e.g. 697/356 at −4.8e-26. The remaining +1 on `506_c22win` (14 vs 13) is not gate-relevant.

**`c25_winner_697`: all 18 obstructed-chord sites (plus the graze site 356), path certificates.** In each case the straight chord from `p0` to the farthest arrangement vertex `q` of the same component enters some open unit disk. In each case there is an explicit path inside `F`: the straight ray from `p0` to the boundary, then circular boundary arcs to `q`. Sampled with exact arithmetic, the minimum slack along every certified path is ≥ −2.7e-110, which is zero at working precision.

| v | p0 clearance | max same-comp dist | farthest obstructed | obstructing vertex | chord min slack | arcs | path min slack |
|---|---|---|---|---|---|---|---|
| 386 | 3.929e-4 | 0.043619135 | 0.043619135 | 358 | −8.19e-5 | 1 | −6.7e-111 |
| 393 | 5.1e-82 (3 contacts) | 0.0066354128 | 0.0066354128 | 395 | −5.50e-6 | 0 | −1.7e-111 |
| 454 | 6.460e-5 | 0.11394551 | 0.075265399 | 414 | −5.75e-4 | 1 | −4.2e-111 |
| 458 | 9.46e-7 | 0.036833602 | 0.036833602 | 422 | −1.69e-4 | 2 | −6.7e-111 |
| 525 | 9.849e-5 | 0.048419373 | 0.048419373 | 595 | −1.70e-4 | 0 | −5.0e-111 |
| 530 | 1.34e-6 | 0.023728499 | 0.023728499 | 558 | −6.97e-5 | 1 | −9.1e-111 |
| 531 | 9.46e-7 | 0.042292268 | 0.030635889 | 477 | −1.17e-4 | 1 | −6.7e-111 |
| 556 | 9.46e-7 | 0.15261071 | 0.15261071 | 578 | −2.92e-3 | 1 | −4.2e-111 |
| 573 | 6.190e-4 | 0.132501 | 0.132501 | 547 | −1.90e-3 | 0 | −5.8e-111 |
| 578 | 9.46e-7 | 0.042593171 | 0.042593171 | 488 | −5.38e-5 | 1 | −6.7e-111 |
| 604 | 9.46e-7 | 0.048517767 | 0.048517767 | 550 | −2.94e-4 | 1 | −6.7e-111 |
| 613 | 9.46e-7 | 0.048478049 | 0.021977614 | 619 | −5.99e-5 | 1 | −8.3e-112 |
| 632 | 9.47e-7 | 0.080035705 | 0.080035705 | 590 | −8.01e-4 | 1 | −5.8e-111 |
| 634 | 9.11e-6 | 0.10252150 | 0.10252150 | 592 | −1.31e-3 | 1 | −5.8e-111 |
| 652 | 9.46e-7 | 0.0078437942 | 0.0037914653 | 656 | −1.35e-6 | 0 | −5.8e-111 |
| 667 | 9.46e-7 | 0.022744895 | 0.013292022 | 657 | −2.16e-5 | 1 | −2.7e-110 |
| 690 | 9.46e-7 | 0.0035683862 | 0.0035683862 | 632 | −1.15e-6 | 1 | −2.7e-110 |
| 692 | 9.46e-7 | 0.017405320 | 0.017405320 | 634 | −2.52e-5 | 2 | −2.7e-110 |
| (356) | 9.46e-7 | 0.0013756424 | graze −4.8e-26 | 352 | 0.0 (sampled) | 1 | −7.5e-111 |

The rattler regions are thin curved slivers, with Chebyshev clearance down to 9.46e-7 and length up to 0.15. Straight chords leave them, but circular boundary arcs stay inside: `π₀ = 1` holds against the straight-chord obstruction. The same certificate construction also succeeded on every obstructed site of the other 6 targets (0 failures across all 7; worst sampled slack −5.3e-110).

**Site `v = 1174` on `28A2_g2_1483_uncon_c24win_final` (D1):**
- `p0 = (−12.513913161103668, −13.044839472832880)` in normalised units. Clearance is 1.399e-3, with **no** unit or diameter contact within 1e-60. The ray from `p0` first meets ∂F at t = 5.12e-3.
- The exact and 1e-40 passes both give a **single** component of diameter **0.226606**. That equals the reported "other component" `comp_diam = 0.22660604`, and `p0` lies **inside it**.
- A fine-grid flood fill at `h = 5e-4` agrees: `p0`'s cell sits in one 13,932-cell component. Six 1–2-cell fragments are unresolved cusp tips of the same concave curved triangle.
- The reported `rep_xy` lies 0.0528 from `p0` with slack −1.0e-4. It is outside `F`, consistent with a centroid-type representative of a concave region. That explains the reported `dist_to_p0 = 0.0534` with "`max_same_comp_dist = 0.0`" for `p0`.
- The farthest vertex of the true component is at 0.17366. Its chord is obstructed by vertex 1222 at depth 3.1e-3, and an arc path is certified.
- **Verdict:** a tolerance/classification artifact. `p0` is not a separate (jammed) point, and there is no switch.

**Gate 28B:**
- `k_disc^(m=1) = 0` holds on all 153 sites: no site has any second component, jammed or otherwise. **H2 PASS**, `[V]`, stronger than the reported 1 site with `π₀ = 2`.
- **H4 KILL** is reproduced only as internal consistency, `[L]`. The `m ∈ {2,3}` summaries contain 276 recorded states: 0 `locally_jammed`, 0 `has_vacancy`, 31 `straight_barrier` (none jammed), and `n_barrier_jammed = 0` everywhere.
- On 5 targets, the listed clusters are fewer than `n_clusters_tested` (35/39, 17/20, 28/31, 5/6, 17/20). Apparently clusters with no alternative state are omitted from the listing.
- I did **not** re-run an independent cooperative-switch search.

### 2.5 Arm 28C — Bragg grid (11-row table) and `n ∈ {61, 91}`

- The grid sizes match `N_BRAGG` in the spec.
- Recomputed `c_d6` and `c_d3` from `cₙ = √(2√3/π·n) − D` match to ≤ 1.8e-15. Δc matches exactly.
- `φ_B = D/(√3/2) mod 2` uses `D = min(D_d3, D_d6)` (winner per row; `n_d3_wins = 5` ✓) and matches to ≤ 3.1e-15. `−cos πφ_B` matches to ≤ 6.9e-15.
- **corr(Δc, −cos πφ_B) = 0.1986019612** (|Δ| 7.7e-17). **max |a₃| = 0.2310787833** at n = 561. Mean Δc = 0.00522343124.
- **Gate 28C: FAIL.** The correlation is below 0.50; the `|a₃| ≤ 0.30` clause holds. The verdict doesn't depend on which D feeds `φ_B`: D6-only gives 0.1122, D3-only gives 0.1865.
- **Post-hoc diagnostic `[E]`, not gate-eligible:** corr(Δc, −sin πφ_B) = **0.6836** (0.6732 for D6, 0.7108 for D3). This phase-shifted statistic exceeds 0.50 but was not pre-registered. It cannot rescue Gate 28C (`I4.b`/`I4.d`). Testing it needs a new spec version plus `I3` debate, on fresh sizes.
- **Small n:**
  - n = 61: `1/sin(π/24)` = 7.66129757554039 against best D = 7.769912680500424, gap −0.10861510496.
  - n = 91: `1/sin(π/30)` = 9.56677223350563 against best D = 9.631025225017138, gap −0.06425299151.
  - Both match the reported values (|Δ| ≤ 1.4e-15), and both `1 + 3k(k+1)` identities check. **Bonus not achieved.**
- Arm 28C winners were not persisted as coordinates (`cert_key = null`), so the D values themselves are `[L]`.

## 3. Recommended ledger actions (for the Proposer; verdicts as of 2026-12-06T03:46Z)

- **Promote to `[V]`:**
  - Track 28-1 PASS (scope: the pinned file hash above, `5cf9a96` base).
  - Arm 28A-1 numbers and Gate 28A-1 FAIL, with the K₀ definition recorded.
  - Arm 28A-2 parity on the 3 saved certs: `d_f`, `n_mob`, Stiemke feasibility, `|Sym| = 1`.
  - Gate 28A-2b WEAKEN.
  - Gate 28B H2 PASS (0/153 with `π₀ ≥ 2`).
  - Gate 28C statistics and FAIL.
- **Keep `[L]`:**
  - Gate 28A-2a 0/4 (no certificates for failed runs).
  - Gate 28B H4 KILL (search not independently replicated).
  - Arm 28C D-values (no coordinates).
- **Reclassify:**
  - `1483_uncon_c24win` Group II β* becomes `[U]` (β* = 0, structurally ≤ 0; not prestress-stable certified).
  - Site 1174 becomes `π₀ = 1`.
  - Add `n_unknown = 2` (Group II).

## 4. Independence, exposure and limitations

- **Level `L3`.** Verifier family per `roles.verifier`, fresh context, no `I3` participation.
- **Brief contents.** The brief contained reported values (the claims) and a candidate explanation for site 1174. Every number above was recomputed from raw coordinates.
- **Proposer script.** I viewed only its holdout guard and input-loading lines, by grep. No algorithmic code was read, imported or executed.
- **Shared environment.** I used the same project Python environment (numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0). That is library-level sharing only.
- **Holdout firewall disclosure (`I9.d`).** Early in the audit, a filtered directory listing of `experiments/results/` (`ls -la | grep 'cycle2[678]'`) made `ls` call `lstat` on every entry, including the forbidden holdout file.
  - The grep filter suppressed its line, so **no metadata was displayed** and **no bytes were read**.
  - I made no further access of any kind, and I gained no information about `N_CONFIRM`.
  - I am logging this as a procedural firewall touch, not a confirm peek. All later commands used explicit file paths only.
- **Limitations:**
  - The `m ∈ {2,3}` cooperative search is not replicated.
  - Group I failed runs and Arm 28C optimisation are not re-run.
  - LP-based prestress margins are float64; the equilibrium residual is ≤ 9e-16, against Stiemke margins ≥ 5.8e-8.
  - The grid hole search is Lipschitz-sound at δ = 0.0142 but is not a symbolic proof.

## Appendix A — Methods (reproducible description)

1. **Exact pairs.** Python `int` over all `C(n,2)` pairs. A unit edge is `|d2 − min_d2|·10^60 ≤ min_d2`. `T₁` counts triangles of the unit-edge graph, restricted to `V_core_ids`, `V_core_gn`, or all `n`. Grains are union-find over triangles sharing an edge. `D = √(max_d2/min_d2)` and `cₙ` are computed in `mpmath` at 120 digits. The `≥ 1−10⁻⁶⁰` test is `min_d2·10^120 ≥ Q²(10^60−1)²`.
2. **Rigidity and stress.** `R` has rows `(pᵢ−pⱼ, pⱼ−pᵢ)` on core members. Use `scipy.linalg.svd`, with `d_f = dim ker R − 3`. The equilibrium is `Rᵀ diag(σ) w = 0` with σ = +1 for cables and −1 for struts. LP1 maximises cable mass subject to `Σw = 1`. LP2 maximises t subject to `w_e ≥ t`. The flex basis is ker R orthogonalised against translations and rotation. β* uses Kelley cutting planes on `max_w λ_min(Fᵀ Ω(w) F)`. A localisation test pins every vertex outside the candidate set.
3. **Symmetry.** For every point at the centroid-radius maximum, test the rotation and the reflection that map the farthest point onto it, via KD-tree nearest-neighbour matching at 1e-7.
4. **Free space.** The global grid and local arrangement are as described in §2.4. The membership of `p0` is found by casting the ray at angle 0.3 rad to the first boundary hit. Path certificates are ray segment ⊕ partial arc ⊕ BFS over boundary arcs, sampled at 41 points per piece, with minimum slack evaluated in 110-digit arithmetic.
5. **Lean.** I wrote a meta-command (`#spec_eq`) that elaborates each verbatim spec statement and compares it with the compiled constant's type: `Expr` alpha-equality, `isDefEq`, binder-info and binder-name lists. Then `#print axioms` on each theorem, all via `lake env lean`.
