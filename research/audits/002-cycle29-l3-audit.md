# Audit 002 — Cycle 29 Independent `L3` Verification (Track 29-1 Lean 4 + Track 29-2 Empirical)

- Date (UTC): 2026-12-06T05:14Z
- Role: Independent `L3` Verifier (`roles.verifier` family; fresh context for this audit; no participation in Debate 002 / Decision 003 or in the design of Spec 003 / Spec 004).
- Audited tree: `research/cycle29` at `ccd78bf` (seal commit) plus untracked Cycle 29 outputs, pinned by SHA-256:

| Artifact | SHA-256 |
|---|---|
| `Erdos103/SectorPatchSwitch.lean` (39,499 B) | `875ecb6c5f28ae9920e73c15dfeef73453add313b0ab5631af3b0349c402c0ee` |
| `experiments/results/cycle29_sector_vacancy_bragg.json` (29,357 B) | `d04942ba27e30822842147c55c6fd1b03568b7394977ba7d45a531b8cb3f8aed` |
| `experiments/results/cycle29_sector_vacancy_bragg_coords.json.gz` (730,862 B) | `b800ab210c0d1949e03c261da55ce985081dace40e75a8f8fcbca5cf3552cff7` |
| `experiments/audit_c29_sector_vacancy_bragg.py` (pinned only; **not** read, imported, or executed) | `c5a486f24688752104f05f2ecdcc73b906609b00b8432a42764e6274f153f0d6` |
| `research/specs/003-cycle29-lean-blueprint.spec.md` | `8c596c8f527bc725bdf073415b079aa614a90b4d18fe52962edcea80e7cbf3c6` |
| `research/specs/004-cycle29-empirical.spec.md` | `5e7223728a5dc9637b737a4f9d0c4c843f14df3aafa5c138b151c90b2e661045` |

## 0. Verdict

| Track / Gate | Reported | Independent result | Verdict |
|---|---|---|---|
| **Track 29-1** (Lean, Spec 003) | PASS | Build exit 0. A from-scratch compile prints 0 bytes, so there are 0 warnings, 0 `sorry`, and 0 `native_decide`/`ofReduceBool`. All 4 definitions/structure and all 7 theorems match the locked text (`Expr` alpha-equal, `isDefEq`, same binder infos and names). Axioms are exactly `{propext, Classical.choice, Quot.sound}`. The frozen-module diff is 0 lines. `statement_amendments = 0`. | **PASS** `[V]` |
| Seals / holdout | — | Both seals verify, anchored in `ccd78bf`. Input hashes, seal entries and `inputs_read_sha256` agree (3/3 inputs plus the spec). `holdout_status` is exact in both files. `n_unknown_total` is present. 0 `N_CONFIRM` sizes appear. The `N_BRAGG_29` corridor is valid. | **PASS** `[V]` (see the §4 disclosure) |
| All 47 certificates | — | `min_d2_int` and `max_d2_int` equal the persisted strings **exactly, 47/47**. Every `c_lo/c_hi` bracket contains the recomputed `cₙ` (width ≤ 2.2e-98). There are no duplicate points. | **`[V]`** |
| Gate 29A-1 (`H2(a)`) | PASS | Coordinates are bit-identical to `28A2_g2_1483_uncon_c24win_final`. Independent rank-2 conical peeling removes exactly {1123, 1128, 1133, 1166, 1167, 1168}, robustly for τ ∈ [1e-12, 1e-4], giving 1459 → 1453. `d_f = 0` (spectral gap 1.4e11), certified strictly proper Stiemke stress with t* = 5.6487e-8, positive cable mass, and `|Sym| = 1`. | **PASS reproduced** `[V]` |
| Gate 29A-2 (`H2(b)`) | FAIL 0/4 | The input-state forensics reproduce **exactly** (12/12 tuples). Rank-2 peeling cascades to 0 vertices and 0 cables on all 4 under the correct tension sign convention. Post-activation states were not persisted. | **FAIL**. Forensics `[V]`; post-activation `[L]`; caveat **C2** |
| Gate 29B-1 (`H1/P4`) | WEAKEN (`confirm_suboptimality = false`) | D = 23.293156538596845, which is 0.0033554214 below the 506 baseline and a new certified `n = 506` value. `d_f = 0`, certified Stiemke t* = 4.0275e-6, `|Sym| = 1`. But **`n_mob = 16 > 13`**. | **WEAKEN reproduced** `[V]`; protocol gap **D5** |
| Gate 29B-2 (`H5`) | KILL 0/3 | All 9 certificates are exact. D(LLL) < D(MMM) − 1e-5 holds on 3/3 sizes. \|D_relaxed(LLR) − D(LLL)\| = 31.2 / 67.6 / 41.3 ≫ 1e-9. | **KILL by rule reproduced** `[V]`; discrepancies **D1**, **D3**; caveat **C3** |
| Gate 29C (`P2 + H3` vs `P4`) | PASS, r = 0.8385 | All 36 certificates are exact, with float parity Δ = 0. **corr(Δc, −sin πφ_B) = 0.8384682500**. One-sided p = 3.28e-4 (t, 10 df) and 7.8e-4 (4×10⁶ permutations). r ∈ [0.829, 0.859] under the choice of D used in φ_B. | **PASS reproduced** `[V]`; discrepancy **D2** |

**Overall:**
- Track 29-1 is **PASS**.
- Track 29-2 is **PASS with discrepancies**: every recomputable number matches, and every reported gate outcome is reproduced. No discrepancy flips a gate verdict.
- D2 and D3 do change what the verdicts **mean**. The P4 random control in 29C never ran meaningfully, and the H5 test in 29B-2 was decided by a defective construction.

**Discrepancies:**

- **D1 (Arm 29B-2, `sym_LLL`).**
  - The JSON reports `sym_LLL = 1` at n ∈ {609, 678, 697}.
  - In fact, `|Sym(LLL)| = 3` at all three sizes: C₃ holds at matching tolerances 1e-7, 1e-5, 1e-3 and 1e-2.
  - `|Sym(MMM)| = 6` (D₃) and `|Sym(LLR)| = 1`.
  - This makes the gate's non-congruence clause true, but Gate 29B-2 still fails on its D clause. Verdict unchanged.
- **D2 (Arm 29C random-disk control).**
  - All 12 `rand` winners are **unjammed dilute configurations**, not optimised packings. At unit minimum distance:
    - max radius is 350–510;
    - each configuration has exactly 1 unit contact;
    - density n/(πR²) ≈ 0.001–0.002, against ≈ 1.15 for the D6 winners.
  - Hence `D_rand` ∈ [497.6, 995.0] and `c_rand` ∈ [−964.7, −469.1], which is why `c_rand` is negative.
  - `corr(c_D3 − c_rand, −sin πφ_B) = 0.0287` reproduces exactly but is meaningless, because `c_rand` noise dominates it.
  - The arm reports `n_unknown = 0`. Under Spec 004's unknown rule (non-converged runs are `[U]`), these 12 controls should be `[U]`.
  - Gate 29C is defined on Δc = c_D3 − c_D6 only, so the gate stands. However, the **P4 seed-bias contrast that the control was meant to supply is `[U]`**.
- **D3 (Arm 29B-2, LLR construction).**
  - `D_LLR_pinned` = 74.4 / 112.4 / 82.3 and `D_LLR_relaxed` = 56.8 / 94.7 / 68.8.
  - In the relaxed LLR certificates, 359 / 630 / 497 of the points lie more than 1 unit outside the LLL disk. LLR has max radius 46–72, against 13.2–14.1 for LLL.
  - The sector-3 reflection had already failed at the pinned stage, before relaxation.
  - The KILL follows the pre-registered rule, but the **H5 mechanism was not meaningfully tested**. I recommend recording H5 as untested `[U]`, not refuted.
  - Any retest is a new spec version that inherits all exposure counters (`I4.b`, `I4.c`, `I5.c`).
- **D4 (`I6.c` granularity).**
  - `n_unknown_total = 4` is present.
  - Only Arms 29B-1 and 29C carry per-arm `n_unknown` (both 0). Arms 29A-1, 29A-2 and 29B-2 have no per-arm field, although Spec 004 requires one for every arm. The total of 4 presumably counts the 29A-2 failures.
  - Suggested accounting: 29A-2 = 4, 29B-2 LLR non-converged = 3, 29C random controls = 12 (secondary only).
- **D5 (`I4.e`, Arm 29B-1 cascade).**
  - Spec 004 says that after an improving trial, the arm runs "up to 3 greedy cascade rounds on the best improved state". Only round 1 is logged (39/39 valid trials, 1 beating the baseline).
  - Whether rounds 2–3 ran and found nothing, or were skipped, is `[U]`.
- **D6 (minor, Arm 29B-2 chirality distance).**
  - Reported `lll_chirality_hausdorff` is 0.586 / 0.595 / 0.584.
  - My minimum over 3601 mirror axes through the centroid is 0.572 / 0.548 / 0.564. So the reported value is not the minimum over axes, or it uses a different centring.
  - LLL is clearly chiral either way.

**Caveats:**

- **C1 (Arm 29A-1 member list).**
  - The Cycle 28 `struts_core` omits 12 exact unit contacts, with |d²−min|/min ≈ 7.4e-76, all incident to the 6 removed vertices. Each of those vertices has 4 exact contacts: two exactly collinear struts (sin angle ≈ 1e-79) plus two on one side.
  - The vertices fail conical caging either way.
  - A second, fully independent pipeline gives the **same** 1453-core. It derives exact contacts from coordinates, takes the deg-3 core, then rank-2 peels; it also peels vertex 1165, which the deg-3 core keeps when all contacts are used.
  - The persisted 1453-core member sets equal the exact 1e-60 contact sets.
- **C2 (Arm 29A-2 strictness).**
  - The cascade to 0 is seeded by 6–10 interior, non-cable, non-hull vertices whose largest angular gap equals π to float precision (exactly collinear lattice-row struts). Under strict `0 ∈ int conv(G_v)` these fail, and the erosion runs 29–44 rounds to empty.
  - Every hull vertex in the deg-3 cores carries a cable and is caged in round 1. Even with all cable vertices pinned, every non-cable vertex is eventually peeled.
  - If exactly-π gaps are accepted (τ < 0), peeling stops after 1–2 rounds with cables > 0: 27B gives 1536 vertices and 85 cables, 26C_n1165 gives 1136/63, 26C_n1395 gives 1365/74, and 26C_n1573 gives 1543/84.
  - On the two relaxed cores I tested (27B and 26C_n1165), `d_f = 0` but the Stiemke LP gives **t* = 0**, so no strictly proper stress exists. Gate 29A-2 therefore fails under this sensitivity too, as far as I tested.
- **C3 (Arm 29B-2 baselines).**
  - The matched-budget MMM (D₃) optima are weak. At n = 609, D(MMM) = 26.168, against Cycle 28 Arm 28C D₃ = 25.594 and D₆ = 25.667. At n = 697, D(MMM) = 27.590, against 27.444 and 27.457. The Cycle 28 Arm 28C D values are `[L]`, since no coordinates were persisted.
  - LLL is also worse than those Cycle 28 values.
  - So "C₃ LLL beats D₃ MMM on 3/3 sizes" `[V]` compares two under-converged searches. It should not be promoted as a structural claim.
- **C4 (rigidity convention).**
  - Float parity at the 1e-12 tolerance required unit-normalised rigidity rows (force densities), the Proposer's convention. With raw rows, t* differs (5.786e-8 against 5.649e-8 for 29A-1), but every conclusion is the same.
  - At the Σw = 1 scale, 29A-1's t* ≈ 5.6e-8 sits below the HiGHS default primal feasibility tolerance (1e-7).
  - I therefore re-solved at the Σw = |E| scale and added a null-space projection certificate (§2.3). That certificate establishes strict positivity rigorously at float precision.

## 1. Track 29-1 — Deductive audit (`Erdos103/SectorPatchSwitch.lean`)

| Check | Method | Result |
|---|---|---|
| Frozen modules | `git diff ccd78bf -- Erdos103/ Challenge.lean Solution.lean` (stat), path-limited `git status --short` | 0 lines. The 57 tracked `Erdos103/*.lean` modules are unchanged, including `PocketSwitchObstructions.lean`, whose SHA `875fbde9…` equals the Cycle 28 audited pin. `Challenge.lean` and `Solution.lean` are unchanged. The only untracked module is the new file. |
| Spec 003 seal | `shasum -a 256` + `assay verify` | `8c596c8f…` matches the seal, anchored in `ccd78bf`. `research/oracle.md` row `S4-Cycle29-SectorPatch` records `statement_amendments = 0`. |
| Build | `lake build Erdos103.SectorPatchSwitch` | Exit 0 (7305 jobs). Separately, a from-scratch `lake env lean Erdos103/SectorPatchSwitch.lean` exited 0 with **0 bytes of output**, so there were no warnings or errors. |
| Forbidden tokens | grep for `sorry/admit/native_decide/ofReduceBool/axiom/unsafe/implemented_by/extern/opaque/set_option/debug.` | The only hits are 2 docstring lines (16–17) that describe the absence of these tokens. None appear in code. |
| Definition lock | A Lean meta-command elaborates verbatim copies of all 4 spec definitions in a scratch namespace. It compares type and value with `Expr.equal`, which is strict and includes binder names, after renaming constants. For the structure, it compares parameter count, field names, constructor type and all 5 projection types. | `collectiveFreeSpace`, `patchState` and `HasOrderThreeSymmetry`: type and value **exactly equal**, with the same safety and reducibility hints, and `rfl` also closes. `IsSectorPatchFamily`: 5 params, 0 indices, 1 constructor, fields `[scaffold_fixed, patch_chiral, disjoint_scaffold, disjoint_slots, cross_sep]` in order. The constructor and all 5 projection types are **exactly equal**. |
| Theorem lock | `#spec_eq`: elaborate each verbatim spec statement and compare it with the compiled type | **7/7**: `alpha_eq = defeq = binderinfo_eq = binder_names_eq = true`. Strict `Expr.equal` is also true on 5/7. On `isMinimiser_of_sectorPatchSwitch` and `pow_two_le_mul_h_of_scaffold_stabilizer_bound`, the only difference is the hygienic macro-scope name of the anonymous binder in `fun _ => false` (`x._@._stdin…` against `x._@.Erdos103.SectorPatchSwitch…`). That is an elaboration-context artefact, not a statement change. |
| Axioms | `#print axioms` on the 7 theorems and 3 definitions | Each is exactly `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`. |

**Proof soundness review (by hand; the kernel check is authoritative):**

- **T1, finiteness of `collectiveFreeSpace`.**
  - Each `x ∈ F_k(B, D)` makes `B ∪ range x` a minimiser: card `n`, pairwise ≥ 1, diameter ≤ `minDiam n`.
  - Under `h n < ⊤`, a finite family of pairwise non-congruent representatives exists. Each coordinate `x i` then has its distances to two fixed `b₁ ≠ b₂` (from `2 ≤ B.card`) in a finite set, and two circles meet in ≤ 2 points.
  - `Set.Finite.pi` finishes. Sound.
- **T2.** Follows from T1 by the intermediate value theorem on one coordinate where `x₁ i ≠ x₂ i`: a connected image inside a finite set is a point. Sound.
- **T3.**
  - Strict clearance gives slack `δ = min(mLo, mHi)/2 > 0`.
  - Rigidly translating `S` by `t·δ·e₀`, t ∈ [0, 1], keeps every cross distance inside `(1, minDiam n)`, so it is a nonconstant path in `F_{|S|}(A∖S, minDiam n)`.
  - If `h n < ⊤`, this contradicts T2. Sound.
- **T4.** Card equality uses the disjointness fields. Pairwise bounds:
  - scaffold–patch: via `scaffold_fixed` and isometry `dist_eq` (`dist(σx, b) = dist(x, σ⁻¹b)` with `σ⁻¹b ∈ B`);
  - intra-patch: by isometry;
  - inter-slot: by `cross_sep`.

  The diameter bound is ≤ `minDiam n`, so the configuration is a minimiser. Sound.
- **T5.** Intersecting `patchState ε` with slot `P j ∪ σP j` recovers the chosen face, and `patch_chiral` distinguishes the two faces. Sound.
- **T6.**
  - `HasOrderThreeSymmetry` is congruence-invariant, via the conjugate `f∘ρ∘f⁻¹`. So `A₀` and `A₁` are non-congruent, and the pair family gives `2 ≤ h n`. Sound.
  - Semantics check: in the plane, a non-identity isometry with ρ³ = id is a ±120° rotation. Reflections, translations and glide reflections all fail ρ³ = id. So the definition captures exactly C₃ rotational symmetry.
- **T7.**
  - `id ∈ G` (from `hanchor` with ε₁ = ε₂), so `M ≥ 1`. The case `h n = ⊤` closes by `ENat.mul_top`.
  - Otherwise, each congruence class of the `2^k` (injective, T5) minimisers (T4) has at most `|G| ≤ M` members, so `2^k ≤ M·|R| ≤ M·h n`. Sound.

**Vacuity:**

- **T1–T2** are non-vacuous. The antecedents are met at n ∈ {3, 4, 7}, using the repo's proved `h 3 = h 4 = h 7 = 1`, with `B` any ≥ 2-subset of a minimiser.
- **T3** has a conclusion consistent with the repo's proved `h 8 = ⊤` (`BezdekFodor8.h_eight`). I did not formally construct a strict-clearance instance.
- **T4, T5, T7** are satisfiable degenerately at k = 0 (empty patch family, any minimiser as base). I know of no instance with k ≥ 1.
- **T6** is a valid conditional with no known instance; it needs one C₃-symmetric and one non-C₃ minimiser of the same `n`.

These are conditionals by design. Their content is the reduction "sector-patch family with minimiser base ⇒ `2^k ≤ M·h(n)`".

## 2. Track 29-2 — Zero-import empirical audit

I wrote fresh standalone scripts using only the Python stdlib plus `numpy`/`scipy`/`mpmath`. They import nothing from `audit_c27_*`, `audit_c28_*` or `audit_c29_*`, and I did not read those files.

The scripts open only these files, each by explicit path:
- the two Cycle 29 outputs;
- the three sealed inputs: the Cycle 28 JSON, the Cycle 28 coords and the Cycle 27 coords.

Exact work uses Python big integers, and high-precision geometry uses `mpmath` at 130 digits. The scripts are Tier-3 scratch and not committed; Appendix A describes the methods.

### 2.1 Seals and holdout

- `assay verify` passes on seals 003 (1/1) and 004 (4/4), both anchored in `ccd78bf`.
- My SHA-256 of Spec 004 and its 3 inputs equals the seal entries, and the 3 input hashes equal `inputs_read_sha256`.
- Both Cycle 29 files record `spec_id = 004-cycle29-empirical-v1` and `git_head_sha = ccd78bf…`, the seal commit.
- `holdout_status == {"confirm_peeks": 1, "evaluated_confirm_sizes": []}` exactly, as an integer and an empty list, in **both** files.
- `n_unknown_total = 4` is present at top level and in `gates`. Its granularity is covered in D4.
- Every `n` field, every certificate length, and every integer embedded in any key or label of both files was checked against `N_CONFIRM`.
  - The distinct sizes are {506, 609, 678, 697, 720, 735, 751, 767, 783, 799, 816, 832, 849, 866, 883, 901, 1165, 1395, 1483, 1573}.
  - **Intersection with `N_CONFIRM` = ∅.** No key or label integer hits `N_CONFIRM` either.
- `N_BRAGG_29` equals the grid's `n` list exactly. All 12 sizes lie strictly inside (704, 913), with min 720 > 713, and the set is disjoint from Cycle 28 `N_BRAGG` = {546, …, 713}.
- Arm 29B-2 reuses 609 and 697, which is allowed because they are `N_DEV`. Only Arm 29C must avoid `N_BRAGG`.

### 2.2 All 47 certificates — exact all-pairs recomputation

For every certificate, I computed all `C(n,2)` squared distances in Python integers:

- `min_d2_int` and `max_d2_int` equal the persisted strings **exactly, 47/47**.
- `D = √(max/min)` and `cₙ = √(2√3/π·n) − D` were computed at 130 digits, and every rational `[c_lo, c_hi]` contains `cₙ` (47/47).
- All 47 certificates have n distinct points.
- For the Q = 10⁸⁵ certificates, `min_d2·10¹²⁰ ≥ Q²(10⁶⁰−1)²` holds: √min/Q − 1 = −3.7e-76 for 29A-1 and −1.7e-78 for 29B-1.
- For Q = 2⁴⁰, the scale is Q·(1 − ~1e-12), and D is scale-free.

| cert | D (exact, 20 s.f.) | cₙ |
|---|---|---|
| 29A1_rank2_1483_final | 40.113013812657038172 | 0.32510562706264841213 |
| 29B1_506_vacancy_best | 23.293156538596845276 | 0.32769954594957308731 |
| 29B2_n609 MMM / LLL / LLR | 26.167665736321770931 / 25.652585438034957717 / 56.828688691677049559 | −0.25398991401 / 0.26109038427 / −30.915012869 |
| 29B2_n678 MMM / LLL / LLR | 27.510069126825745462 / 27.114253438708432160 / 94.708166479513220710 | −0.16775791888 / 0.22805776923 / −67.365855272 |
| 29B2_n697 MMM / LLL / LLR | 27.589735085882594407 / 27.560743912636821431 / 68.835336403991437724 | 0.13304399952 / 0.16203517276 / −41.112557319 |
| 29C (36 certs) | see §2.7 | see §2.7 |

Every reported float `D`/`c` value is exactly the nearest double to my exact value. Examples: 29A-1 `D_cert` with |Δ| = 1.8e-15, 29B-1 `D_cert` with 1.7e-15, and the 506 baseline with 7.8e-16. The 29B-2 and 29C floats show |Δ| = 0 against my double rounding.

### 2.3 Arm 29A-1 — `29A1_rank2_1483_final` (Q = 10⁸⁵)

**Zero motion.** `xs_int_str`, `ys_int_str`, `min_d2` and `max_d2` are **bit-identical** to the Cycle 28 certificate `28A2_g2_1483_uncon_c24win_final`.

**Peeling.** I ran independent rank-2 conical caging:
- `G_v` = {(x_v − x_u)/|·| for struts} ∪ {(x_u − x_v)/|·| for cables}.
- A vertex is peeled if rank < 2 or the largest angular gap is ≥ π − τ.
- Starting from the Cycle 28 core (1459 vertices, 3863 struts, 75 cables), it removes **exactly {1123, 1128, 1133, 1166, 1167, 1168}** in one round, then is stable.
- This holds identically for τ ∈ {1e-12, 1e-9, 1e-6, 1e-4}. Each removed vertex's two core struts are collinear to sin θ ≈ 2–10 × 10⁻⁷⁹, with cos θ = −1.
- The resulting 1453 vertices, 3851 struts and 75 cables equal the persisted `V_core_ids`, `struts_core` and `cables_core` exactly.
- These also equal the exact 1e-60 contact sets on the core, and all 75 exact cables lie inside the core.
- See C1 for the independent pipeline from raw coordinates.

**Sign control.** Two sign changes were tested:
- Negating all members leaves the caging test invariant, since conv(−G) = −conv(G).
- Giving cables the strut sign, so that they push outward, **peels the core to 0** (1459 removed).

The certified core therefore depends on the correct tension convention, and the reported convention is that one.

**Certification:**

| quantity | mine | reported |
|---|---|---|
| max core residual `max(|d2_s−min|, |d2_c−max|)/min` | 2.0429171e-75 (struts 2.04e-75, cables 5.26e-76) | 2.0429171490e-75 |
| `n_mob` | 1483 − 1453 = 30 | 30 |
| SVD (unit rows), smallest 6 | 1.7e-15, 3.6e-15, 4.2e-15 \| **6.362489983073e-4**, 1.24163669e-3, 7.33618854e-3 | same: \|Δ\| = 1.1e-16 on the smallest nontrivial value; the other two agree to the 9 digits printed |
| `d_f` (ker dim − 3, at 1e-9) | **0** (spectral gap ≈ 1.4e11) | 0 |
| Stiemke t* (Σw = 1, unit rows) | **5.6486727285036e-8** | 5.648672728505e-8 (\|Δ\| 9.5e-21) |
| cable mass of the Stiemke solution | 0.024323198599761554 | 0.024323198599761627 |
| `|Sym(A)|` (full config / core) | **1 / 1** | 1 |

**Strictness certificate.** I re-solved at the Σw = |E| scale (|E| = 3926):
- min_e w_e = 2.2177e-4, with equilibrium residual ‖Mw‖₂ = 8.5e-12.
- The smallest nonzero singular value of M is 6.362e-4, so the minimum-norm correction that makes the equilibrium exact has ‖δ‖₂ ≤ 1.33e-8, which is below min w.
- An **exact strictly positive proper self-stress** therefore exists on the float framework. The stress space has dimension 1023.
- The raw-row identity Σ_C w|e|² = Σ_S w|e|² = 0.99937890277201 holds.

**Gate 29A-1: PASS** `[V]`. All four conditions hold: `d_f = 0`, t* > 1e-10, positive cable mass (≥ 75·t* > 0), and `|Sym| = 1`.

### 2.4 Arm 29A-2 — forensics on the four `n ≥ 1165` targets (Cycle 27 sealed coordinates)

The source certificates are `27B_winner_n1573_q40` (Q = 2⁴⁰) and `27A_gn85_26C_n{1165,1395,1573}` (Q = 10⁸⁵). Exact min/max and D match `D_init`.

The reported raw counts reproduce **exactly** under these definitions, in units where the minimum distance is 1:
- struts: d ≤ 1 + tol;
- cables: d ≥ D − tol (absolute).

The relative rule d ≥ D(1 − tol) over-counts cables at 1e-4.

| target | tol | raw struts / cables / cable-verts | deg-3 core verts / cables | rank-2 peel | reported |
|---|---|---|---|---|---|
| 27B_winner_n1573_q40 | 1e-6 | **3998 / 87 / 103** | 1538 / 85 | **0 / 0** (40 rounds) | identical |
| 27B_winner_n1573_q40 | 1e-5 | 4002 / 87 / 103 | 1540 / 85 | 0 / 0 | identical |
| 27B_winner_n1573_q40 | 1e-4 | 4039 / 87 / 103 | 1545 / 85 | 0 / 0 | identical |
| 26C_n1165 | 1e-6 / 1e-5 / 1e-4 | 2946/69/87; 2956/69/87; 2962/69/87 | 1139/63; 1142/63; 1145/63 | 0 / 0 (29 rounds) | identical |
| 26C_n1395 | 1e-6 / 1e-5 / 1e-4 | 3590/77/94; 3592/77/94; 3598/78/95 | 1365/74; 1366/74; 1370/75 | 0 / 0 (40 rounds) | identical |
| 26C_n1573 | 1e-6 / 1e-5 / 1e-4 | 4043/85/104; 4048/86/105; 4063/86/105 | 1544/84; 1547/85; 1550/85 | 0 / 0 (44 rounds) | identical |

- **Sign conventions.** The cascade to 0 occurs with the **correct** convention: tension cables pull inward, compression struts push outward. This is the same convention that yields the stable 1453-core in §2.3, so it is not a sign bug.
- **Mechanism and sensitivity.** See C2. The cascade is a property of the strict-interior rule at exactly collinear lattice-row struts, not an absence of cables in the contact graph. Relaxed cores keep cables but have t* = 0, as tested on 2 targets.
- **Gate 29A-2: FAIL 0/4.**
  - The pre-activation forensics are `[V]`.
  - The "cable-pinned outward activation" states, with `D_post_act` changing by ≤ 2.1e-5, were not persisted. No certificate exists, so the post-activation `zero_cables_after_rank2_peel` outcome is `[L]`.

### 2.5 Arm 29B-1 — `29B1_506_vacancy_best` (Q = 10⁸⁵)

- **Exact values.**
  - D_new = **23.293156538596845276136**, against baseline `28A2_g2_506_c22win_final` with D_base = 23.296511960028287779 (recomputed exactly from Cycle 28 coordinates).
  - **ΔD = −0.0033554214314425.** The clause D_new < 23.29651196 − 1e-6 holds.
  - c₅₀₆ = 0.32769954594957309, against baseline 0.32434412451813058.
  - `min ≥ 1 − 10⁻⁶⁰` holds.
- **Movement.** All 506 points differ from the baseline at the same index, and no point coincides verbatim, so the whole configuration was relaxed.
- **Core members.**
  - |V_core| = 490, so **`n_mob = 16`**, against a baseline of 493 and 13.
  - The 1188 struts and 39 cables equal the exact 1e-60 contact sets within the core. All 39 exact cables are in the core.
  - 7 exact unit contacts touch rattlers: the 16 rattlers have clearance from 0 (in contact) to 2.0e-4.
- **Max core residual:** 1.795e-77 (< 1e-60).
- **Independent pipeline.** Exact contacts → deg-3 core of 492 vertices → rank-2 peel removes {266, 326} → **the persisted 490-core**. Rank-2 peeling of the persisted core removes nothing.
- **Rigidity.**
  - Unit-row SVD: smallest nontrivial singular value 1.0202220255111e-2 (reported identical, |Δ| 2e-17).
  - **`d_f = 0`**, with spectral gap 3.5e12.
- **Stiemke.**
  - t* (Σw = 1, unit rows) = **4.0274756888e-6** (reported 4.027475688788e-6, |Δ| 4e-18).
  - Cable mass 0.0411638561012524 (reported 0.0411638561012525).
  - Strictness certificate: min w = 4.94e-3 (Σw = |E|), against a correction bound of 4.4e-11.
  - Stress space dimension 250.
- **`|Sym(A)| = 1`.**
- **Gate 29B-1: WEAKEN H1** `[V]`. The D clause holds, but `n_mob_new = 16 ≥ 13`, so `confirm_suboptimality = false`, as reported. Protocol gap D5 applies.

### 2.6 Arm 29B-2 — n ∈ {609, 678, 697}, 9 Q = 2⁴⁰ certificates

- Exact parity: D and c are equal to the reported values, |Δ| = 0, on all 9.

| n | D(MMM) | D(LLL) | D(MMM) − D(LLL) | D_relaxed(LLR) | \|D_LLR − D_LLL\| | \|Sym\| MMM / LLL / LLR (mine) | reported sym LLL / LLR |
|---|---|---|---|---|---|---|---|
| 609 | 26.167665736 | 25.652585438 | **0.515080** | 56.828688692 | 31.176 | 6 / **3** / 1 | 1 / 1 |
| 678 | 27.510069127 | 27.114253439 | **0.395816** | 94.708166480 | 67.594 | 6 / **3** / 1 | 1 / 1 |
| 697 | 27.589735086 | 27.560743913 | **0.028991** | 68.835336404 | 41.275 | 6 / **3** / 1 | 1 / 1 |

- C₃ LLL beats D₃ MMM by more than 1e-5 on **3/3** sizes `[V]`. See C3 for the weak-baseline context.
- The LLR clause fails on 3/3, by 31–68 units in D.
- **Gate 29B-2: KILL by the pre-registered rule** `[V]`, `sizes_passed = 0`. D1 corrects the reported symmetry orders, and D3 records that the LLR construction itself failed.

### 2.7 Arm 29C — 12 sizes × {D6, D3, rand}, 36 Q = 2⁴⁰ certificates

All 36 are exact. The reported `D_d6`, `D_d3`, `D_rand`, `c_*`, `delta_c_d3_minus_d6`, `phi_B_mod2` and `neg_sin_pi_phi_B` equal my recomputation with |Δ| = 0.0. The `best_d3_cell` labels match the certificates.

| n | D_D6 | D_D3 | c_D6 | c_D3 | Δc = c_D3 − c_D6 | φ_B | −sin πφ_B | \|a₃\| (D3 winner) | D3 cell | winner |
|---|---|---|---|---|---|---|---|---|---|---|
| 720 | 27.873291929416 | 27.894385851126 | 0.3031806924 | 0.2820867707 | −0.0210939217 | 0.185305 | −0.549824 | 0.163345 | 2b_000 | D6 |
| 735 | 28.222562618090 | 28.202503071790 | 0.2459019747 | 0.2659615210 | +0.0200595463 | 0.565445 | −0.978938 | 0.149218 | 2b_h050 | D3 |
| 751 | 28.485448954519 | 28.485285082363 | 0.2912082684 | 0.2913721405 | +0.0001638722 | 0.891974 | −0.332897 | 0.051329 | 1a_h050 | D3 |
| 767 | 28.834009532472 | 28.770869576515 | 0.2475744267 | 0.3107143827 | +0.0631399560 | 1.221739 | +0.641623 | 0.271232 | 2b_h050 | D3 |
| 783 | 29.185321261838 | 29.109364490365 | 0.1980252159 | 0.2739819874 | +0.0759567715 | 1.612599 | +0.938084 | 0.231836 | 2b_h050 | D3 |
| 799 | 29.437349682418 | 29.429129660919 | 0.2446916032 | 0.2529116247 | +0.0082200215 | 1.981832 | +0.057046 | 0.270647 | 2b_a3star | D3 |
| 816 | 29.696182065125 | 29.711826888849 | 0.2999636428 | 0.2843188190 | −0.0156448237 | 0.290197 | −0.790535 | 0.314182 | 1a_h050 | D6 |
| 832 | 30.012103976284 | 30.022893583645 | 0.2766939857 | 0.2659043783 | −0.0107896074 | 0.654993 | −0.883776 | 0.261312 | 1a_h050 | D6 |
| 849 | 30.375759239502 | 30.346788365592 | 0.2209148351 | 0.2498857090 | +0.0289708739 | 1.041453 | +0.129860 | 0.141563 | 2b_h050 | D3 |
| 866 | 30.674729095075 | 30.593606751068 | 0.2267538284 | 0.3078761724 | +0.0811223440 | 1.326454 | +0.855018 | 0.111135 | 2b_000 | D3 |
| 883 | 30.993319819180 | 30.910690932008 | 0.2099945771 | 0.2926234643 | +0.0826288872 | 1.692591 | +0.822477 | 0.110939 | 2b_h050 | D3 |
| 901 | 31.216238906250 | 31.249138182589 | 0.3035115615 | 0.2706122852 | −0.0328992763 | 0.045408 | −0.142170 | 0.098322 | 2b_000 | D6 |

- **Phase.** φ_B = min(D_D3, D_D6)/(√3/2) mod 2. D/h_B spans 32.19 to 36.05, two full periods as specified. `n_d3_wins = 8` ✓.
- **Gate statistic.** **corr(Δc, −sin πφ_B) = 0.8384682499791845**, which equals the reported value to all 16 digits.
  - t = 4.8655 on 10 df, giving a **one-sided p = 3.28e-4** under the Gaussian null. At r = 0.55, the same test gives p = 0.0320, consistent with the spec's "p < 0.032".
  - A permutation test with 4 × 10⁶ random permutations gives one-sided p = 7.8e-4.
- **Robustness.**
  - Spearman ρ = 0.727 and Kendall τ = 0.515.
  - The leave-one-out range of r is [0.807, 0.916].
  - Using D6 only in φ_B gives r = 0.8293; D3 only gives 0.8587; the maximum of the two gives 0.8496.
  - For reference, the Cycle 28 statistic corr(Δc, −cos πφ_B) is 0.2998 here.
- **Support-Fourier amplitudes.**
  - I computed |a_k| = (1/π)|∫ h(θ) e^{−ikθ} dθ| of the convex-hull support function analytically, over the normal arcs of the hull vertices in min-distance units.
  - |a₃|, |a₆| and |a₉| of every D3 winner, and |a₃| of every D6 winner, match the reported `*_unnorm` values to ≥ 10 digits.
  - max |a₃| (D3) = 0.3141823778.
  - The mean |a₃| over the six 2b-cell D3 winners with φ_B ∈ (1, 2) is 0.1895587735 = reported `mean_a3_2b_odd_half`, against √3/12 ≈ 0.14434.
- **Random control.** corr(c_D3 − c_rand, −sin πφ_B) = 0.0286574788, which equals the reported value but is meaningless (D2).
- **Gate 29C: PASS** `[V]`, with r = 0.8385 ≥ 0.55. This is a genuine out-of-sample test: the `−sin` statistic was flagged as post-hoc on the Cycle 28 sizes, then pre-registered in Spec 004 before these 12 fresh sizes were evaluated.
- **Scope.** The PASS supports the Δc phase law on `N_DEV` sizes 720–901. It does **not** discriminate against P4 seed bias, because that control never ran (D2).

## 3. Recommended ledger actions (for the Proposer; verdicts as of 2026-12-06T05:14Z)

- **Promote to `[V]`:**
  - Track 29-1 PASS. Scope: the pinned `SectorPatchSwitch.lean` hash on base `ccd78bf`, with `statement_amendments = 0`.
  - Gate 29A-1 PASS: the 1453-core of `1483-final` is infinitesimally rigid, carries a strictly proper prestress, and has `|Sym| = 1`, with `n_mob = 30`.
  - The `n = 506` certificate D = 23.2931565385968453 (Q = 10⁸⁵), improving the repo baseline by 3.355e-3, and Gate 29B-1 WEAKEN (`n_mob = 16`).
  - The Arm 29A-2 forensic counts, and the fact that strict rank-2 peeling empties all 4 targets.
  - Gate 29B-2 KILL by rule, together with D(LLL) < D(MMM) on 3/3.
  - Gate 29C PASS (r = 0.83847, one-sided p = 3.3e-4) and its secondary |a₃| diagnostics.
- **Keep `[L]`:**
  - Gate 29A-2 post-activation outcomes (no certificates).
  - The Cycle 28 Arm 28C D values cited in C3.
- **Reclassify or add:**
  - `sym_LLL` becomes 3 at all three 29B-2 sizes (D1).
  - The H5 mechanism becomes untested `[U]`, not refuted (D3).
  - The 29C P4 random control becomes `[U]`, non-converged 12/12, so `n_unknown` += 12 for the secondary diagnostic (D2).
  - Per-arm `n_unknown` should be added: 29A-2 = 4, 29B-2 LLR = 3 (D4).
  - 29B-1 cascade rounds 2–3 are `[U]` (D5).
  - Record the strictness sensitivity of the 29A-2 peel (C2) and the weak-baseline context of "C₃ beats D₃" (C3).

## 4. Independence, exposure and limitations

- **Level `L3`.** I am the verifier family per `roles.verifier`, with a fresh audit context and no `I3` participation in Cycle 29. I did not read `research/debates/` or `research/decisions/` for Cycle 29, and I did not read the Proposer script.
- **Prior exposure.** I authored the Cycle 28 audit (`001`). That audit flagged corr(Δc, −sin πφ_B) as a post-hoc diagnostic and recommended that any test of it use a new spec version on fresh sizes. Spec 004 adopts that statistic. I had no role in designing Spec 004, its sizes or its threshold.
- **Brief contents.** The brief included reported values, such as D, t*, r and the gate outcomes. Every number above was recomputed from raw coordinates or exact integers.
- **Shared environment.** I used the project Python environment (numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0) and the project Lean toolchain. The sharing is at library level only.
- **Holdout firewall disclosure (`I9.d`).**
  - During Part 1, I ran one **unrestricted** `git status --short` at the repo root. Git refreshes its stat cache over all tracked worktree files, so it `lstat`'d every tracked file under `experiments/results/`, including the tracked holdout `cycle19_witnesses_and_coords.json.gz`.
  - No content was opened or read, and nothing about that file was displayed. The output listed only the 4 untracked Cycle 29 paths.
  - I am logging this as a procedural firewall touch (metadata syscall only), **not** a confirm peek. I gained no information about `N_CONFIRM`.
  - Every later command used explicit file paths, and every later git command was path-limited.
  - For completeness: the session environment's own automatic start-of-session `git status` snapshot also performs such a stat refresh. I did not issue it.
- **Limitations:**
  - I did not re-run the 29A-2 activation, the 29B-1 vacancy search, the 29B-2 symmetric optimisations or the 29C multistart optimisation.
  - I did not compute β* (`d_f = 0` makes it unnecessary for 29A-1 and 29B-1).
  - LP margins are float64, made rigorous only at float level by the projection bound.
  - |Sym| uses KD-tree matching about the centroid at a fixed tolerance.

## Appendix A — Methods (reproducible description)

1. **Exact pairs.**
   - Python `int` over all `C(n,2)` pairs, using object-array rows.
   - A unit edge is `|d2 − min_d2|·10⁶⁰ ≤ min_d2`. A cable is `|d2 − max_d2|·10⁶⁰ ≤ max_d2`, with candidates taken from hull vertices.
   - `D` and `cₙ` are computed in `mpmath` at 130 digits. Brackets are compared as exact `Fraction` endpoints at 130 digits.
2. **Peeling.**
   - The deg-3 core is the iterated removal of vertices with member degree < 3.
   - Rank-2 conical caging computes angular gaps of `G_v` in 130-digit `atan2`. A vertex is peeled if rank < 2 or the max gap is ≥ π − τ.
   - The iteration runs to a fixpoint. Controls: all signs flipped, and cable sign flipped only.
   - Sensitivity uses τ ∈ {±1e-12, ±1e-9, ±1e-6, 1e-4, −1e-3}.
3. **Rigidity and stress.**
   - `R` has rows `(pᵢ−pⱼ, pⱼ−pᵢ)`, in both raw and unit-normalised versions; `d_f = dim ker R − 3`, from `numpy`/`scipy` SVD including structural zeros.
   - Equilibrium is `Rᵀ diag(σ) w = 0`, with σ = −1 for struts and +1 for cables, w ≥ 0.
   - Stiemke: maximise t subject to w ≥ t and Σw = 1 (or Σw = |E|), using HiGHS.
   - Strictness certificate: δ = −M⁺(Mw), with ‖δ‖₂ ≤ ‖Mw‖₂/σ_min⁺(M), checked to be < min w.
4. **Symmetry.** For every point at the maximum centroid radius, test the rotation and the reflection that map the farthest point onto it, with KD-tree matching at 1e-7, 1e-5, 1e-3 and 1e-2. Chirality is the minimum symmetric Hausdorff distance to the mirror image over 3601 axes through the centroid.
5. **Bragg statistics.**
   - Pearson r, Spearman ρ and Kendall τ.
   - One-sided p from Student t with n − 2 = 10 df, and from 4 × 10⁶ seeded random permutations.
   - Leave-one-out, plus the choice of D used in φ_B.
   - Support-Fourier coefficients are integrated analytically on each hull vertex's normal arc.
6. **Lean.** Two meta-commands, run via `lake env lean` against the built module:
   - `#def_match` and `#struct_match` elaborate verbatim spec copies in a scratch namespace. They compare `ConstantInfo` type and value, constructor type and projection types with strict `Expr.equal` after renaming constants.
   - `#spec_eq` compares each verbatim theorem statement using `==`, `Expr.equal`, `isDefEq`, the binder-info list and the binder-name list.
   - A hygiene diff locates the only strict-equality difference.
