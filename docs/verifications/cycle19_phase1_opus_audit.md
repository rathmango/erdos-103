# Cycle 19 Phase 1 — Pre-Implementation / Pre-Seal Audit, plus the Paper 2 Delta Stamp

- **Role:** Independent Verifier (Claude Opus), read-only. No repository file was modified (`git status` is clean).
- **Targets:**
  - `research/cycle19` @ `4445707` (debate, spec v1, Track 1A/1B blueprint).
  - `release/paper2-c18` @ `7ffafa06c029afb4630fec42d5fa9d9d13dd5ec6`.
- **Scripts:** `<local-audit-dir>/c19_phase1_opus_scripts/` (`exposure_scan.py`, `six_sector_stress.py`, `six_sector_margins.py`).
- **as_of:** 2026-12-02.
- **Scope note:** No Lean code exists yet for Track 1A or Track 1B. I audited the stated theorems and the blueprint mathematics, the public API they rely on, and a brute-force geometric model of the construction.

## Verdict Summary

| Part | Verdict |
|---|---|
| **0. Paper 2 `7ffafa0` delta** | ✅ **READY FOR PUSH / ZENODO / ARXIV / PALOMAR** (non-blocking residuals only) |
| **1. Track 1A** (`SharpOffLatticeAndStability`) | **PASS WITH NOTES**: the mathematics is sound and every needed API is public, except two private helpers that must be re-proved locally |
| **2. Track 1B** (`SixSectorBounds`, c_* ≥ 1/250) | **PASS WITH ONE REQUIRED CONSTANT FIX**: all separation inequalities hold, but **R ≥ 50,000 is too small**. Guard-zone losses require R₀ ≥ 117,157; use R₀ = 200,000 |
| **3. Spec** `cycle19-peak-cliff-jamming-u8-v1` | **NOT YET SEAL-READY**: blockers B1–B3 and clarifications C1–C9 below. `N_confirm` has zero committed optimization exposure `[V]` |

---

## Part 0 — Paper 2 `7ffafa0` Delta: ✅ READY

- **Diff.** `git diff d85e961..7ffafa0` touches only `ChallengePaper2.lean` (docstring), `formalization_paper2.yaml`, `paper2/{erdos103_paper2.tex, erdos103_paper2_arxiv.tar.gz, PALOMAR_SUBMISSION_GUIDE.md, OPUS_PREFLIGHT_AUDIT.md}`, and `experiments/results/cycle18_c16_506_kick2_polished.json` (provenance only). No Lean statement changed.
- **R1 ✓**
  - **Authors and venue:** YAML and tex now cite **A. V. Bondarenko**, D. P. Hardin, E. B. Saff, Proc. AMS 142(3) (2014) 981–988, arXiv:1204.4403 (bibkey `BondarenkoHardinSaff2014`).
  - **The "0 ≤ c_n ≤ 2" claim:** now stated as the primary-source inequality N^{1/d}Δ_d^{−1/d} − 2 ≤ D_d(N) ≤ N^{1/d}Δ_d^{−1/d}. That matches the arXiv text I found this session; `[S]`, from a search snippet of the PDF.
  - **Frozen-docstring misspelling:** disclosed as an erratum in the YAML.
- **R2 ✓.** The Schürmann 2006 title is corrected (*On packing spheres into containers (about Kepler's finite sphere packing problem)*, arXiv:math/0506200), and 2006 is now cited as "see also".
- **R3 ✓.** The `perim_le` (Reinhardt) hypothesis is disclosed in four places:
  - the `ChallengePaper2.lean` module docstring;
  - YAML `status.scope`;
  - YAML `fidelity.divergences`, which now says "Pillar 1's 8 asymptotic/defect/lattice theorems are 100% unconditional" and puts `card_le_sharp_oler` under the hypothesis caveat;
  - the tex: "Then:" replaces "Then unconditionally:", and a new "Attribution and formalization note" remark explains the hypothesis.
- **R4 ✓.** The 506 row now reads `491 / 19`. The 7-digit match is limited to n = 697 ("under the verifier's refined κ* = 0.0017014"), with "within 0.2% at n = 217".
- **O-items:**
  - **O2 ✓** YAML non-vacuity wording now excludes `eventually_lattice_defect_gt_pow_five`.
  - **O3 ✓** now reads "the 3 zero-rattler C15 `curved_hex_0` runs at n = 127, 217, 331".
  - **O5 ✓** the tex notes that certificate vectors are reproducible and hash-logged, not persisted inline.
  - **O6 ✓** n = 91 is described as N_exp, with the jammed winner and the jammed control both noted.
  - **O7 ✓** the n > 220 float-pre-screen disclosure is added, with brute-force re-checks.
  - **O9 ✓** provenance now points to `cycle16_h5_scaling.json`, and the external scratch-script reference is removed. The same fix is synced on `research/cycle19` in `4445707`.
- **Tarball ✓.** `paper2/erdos103_paper2_arxiv.tar.gz` contains one file, `erdos103_paper2.tex` (34,045 B), **byte-identical** to the committed tex. The tex is pure ASCII, all refs and cites resolve with no unused bibitems, and braces balance.
- **Independent 6-kernel re-run on `7ffafa0` `[V]`.**
  - Setup: a clean `git archive 7ffafa0` export in my scratchpad, with Mathlib packages shared read-only.
  - `lake build ChallengePaper2 SolutionPaper2` exits 0 (full source build, 3 min 15 s). The only warnings are the 31 expected Challenge `sorry`s.
  - `lake comparator --config comparator_paper2.json --paranoid --inadvisably-no-sandbox` exits **0**, with **all six kernels accepting**: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default.
- **Stamp:** **READY FOR PUSH / ZENODO / ARXIV / PALOMAR.** Use commit **`7ffafa06c029afb4630fec42d5fa9d9d13dd5ec6`** as the preflight-verified SHA.
- **Non-blocking residuals:**
  - O1 (hypothesis-free companion Oler theorem) is optional and not done.
  - Local `pdflatex` compilation is untested `[U]`; compile once before arXiv upload.
  - Branch-wide `assay lint` (O8) is recommended before the push.
  - The guide's description of how Palomar keys a registration is `[L]`.

---

## Part 1 — Track 1A (`SharpOffLatticeAndStability.lean`): PASS WITH NOTES `[V]` (analytic)

### 1.1 Unconditional uniform Ω(√n) off-lattice defect
**Setup.** Let T := √((2√3/π)·n), so that (π/(2√3))·T² = n. Let D := minDiam n = T − c_n ≤ T − δ, which holds eventually by `hdef`. Let S_on := (A.image f).filter (· ∈ Λ). Then |A.image f| = n (f is injective), and S_on has pairwise distances ≤ D (f is an isometry).

**Non-degenerate branch** (∀(a, b) ≠ 0, ‖a·v₁ + b·v₂‖ ≥ 1):
- `LatticeSecondOrder.card_lattice_subset_le_isodiametric_plus_two_thirds` is **public**. It needs exactly this hypothesis form, `1 ≤ D` (true for n ≥ 2), and pairwise `dist ≤ D`. It gives |S_on| ≤ (π/(2√3))·D² + 4000·D^{2/3}.
- Since 0 ≤ D ≤ T − δ (eventually T ≥ δ): |S_off| ≥ (π/√3)·δ·T − (π/(2√3))·δ² − 4000·D^{2/3}.
- (π/√3)·T = √(2π/√3)·√n ≈ **1.9046·√n**, and 1.9046 > 3/2 ✓.
- With D^{2/3} ≤ T^{2/3} ≈ 1.0331·n^{1/3}, the bound (3/2)·δ·√n holds once roughly 0.4046·δ·√n ≥ 4132·n^{1/3} + 0.907·δ², i.e. n^{1/6} ≳ 1.02×10⁴/δ.
- The threshold N₀ depends only on δ and on the `hdef` threshold, so it is **uniform in v₁, v₂, f and A** ✓.

**Degenerate branch:**
- If some (a, b) ≠ 0 has ‖a·v₁ + b·v₂‖ < 1, then, since 0 and a·v₁ + b·v₂ both lie in Λ and Λ is unit-separated as a set, a·v₁ + b·v₂ = 0.
- So v₁ and v₂ are ℤ-dependent and Λ ⊆ a line (Λ = {0} when v₁ = v₂ = 0).
- A unit-separated collinear S_on with span ≤ D has **|S_on| ≤ ⌊D⌋ + 1 ≤ D + 1**. This includes the edge cases S_on = ∅ and |S_on| = 1 ✓.
- Hence |S_off| ≥ n − T − 1 ≥ (3/2)·δ·√n for large n, for any fixed δ ✓.

**Instantiations ✓:**
- δ = 10⁻⁵ (`SecondOrderBounds.eventually_secondOrderDefect_ge`, public) gives **3/200000·√n**.
- δ = 1/250 (Track 1B) gives **3/500·√n**.

**Notes:**
- **N1-1.** The degenerate branch needs code that is not available publicly. `SecondOrderBounds.collinear_planarLattice_of_covolume_eq_zero` is **private**, so re-prove it locally (zero frozen edits), and add a new lemma bounding the cardinality of a collinear unit-separated set of diameter ≤ D. A cleaner case split is covolume ≠ 0 versus covolume = 0: covolume ≠ 0 forces a·v₁ + b·v₂ ≠ 0 for (a, b) ≠ 0, and then set separation from 0 gives the norm bound.
- **N1-2.** The debate log says "≥ 1/300·√n", but the correct δ = 1/250 constant is **3/500** (the blueprint is right). Fix the debate log via an append-only note.
- **N1-3.** "Optimal exponent 1/2" should be worded as optimal **for this method**: the armchair constructions realize O(√n) off-lattice points but are not known minimisers.

### 1.2 Quantitative SharpOler stability (∀ n ≥ 3, unconditional)
- **Master Deficit Identity ✓.** Oler gives n ≤ (2/√3)·Area + ½·Perim + 1. Substituting n = (π/(2√3))·(D + c)² gives (π/(2√3))·D² − n = −(π/√3)·c·D − (π/(2√3))·c², so (2/√3)·ΔA + ½·ΔP ≤ (π/√3)·(√3/2 − c)·D − (π/(2√3))·c² + 1 exactly as stated.
  - Sanity check at n = 3 (the Oler equality case, unit triangle, D = 1, c₃ = 0.81866): LHS = 0.4777 and RHS = 0.4779, nearly tight as expected.
- **Linear area stability ✓.** Use ΔP ≥ 0 (`HullDefectScaling.polyPerim_le_pi_mul_diam`, public) and drop −(π/4)·c² ≤ 0: ΔA ≤ (π/2)·(√3/2 − c)·D + √3/2 ≤ (π√3/4)·D + √3/2, using `zero_le_secondOrderDefect` (public). The bound remains valid algebraically even when c > √3/2 at finite n.
- **Cubic edge sum ✓.** `LatticeSecondOrder.polyArea_isodiametric_cubic_deficit` (public) gives (1/(48D))·Σℓ³ ≤ (π/4)·D² − polyArea. Hence Σℓ³ ≤ 48D·ΔA ≤ 24π·(√3/2 − c)·D² + 24√3·D, exactly as stated.
- **Max edge ✓.** ℓ³ ≤ (12π√3 + 24√3)·D² = 106.866·D² < 125·D² for D ≥ 1, so **ℓ ≤ 5·D^{2/3}**. The cubic lemma's diameter hypothesis holds with D = diam A ✓.
- **API.** `SharpOler.card_le_sharp_oler`, `polyArea_isodiametric_cubic_deficit`, `polyPerim_le_pi_mul_diam`, `polyArea_le_isodiametric_deficit`, `zero_le_secondOrderDefect`, `minDiam_two` and `minDiam_mono` are all public. **No frozen file needs to change.**

---

## Part 2 — Track 1B (`SixSectorBounds.lean`, c_* ≥ 1/250): PASS WITH ONE REQUIRED CONSTANT FIX

### 2.1 Discrete C₆-shift averaging `[V]` (algebraic, plus a numeric spot check)
- **Rotation of the shift grid.** R₆₀(s_{a,b}) = (a/N)·e₂ + (b/N)·(e₂ − e₁) = s_{−b, a+b} exactly. Reducing indices mod N changes s only by A₂ vectors, and R₆₀(A₂) = A₂, so **R₆₀(s_{a,b} + A₂) = s_{(−b) mod N, (a+b) mod N} + A₂ as sets** ✓.
- **Bijection.** The map has inverse (a′, b′) ↦ (a′ + b′, −a′) mod N, so it is a bijection of Fin N × Fin N ✓ (numerically confirmed for N = 7).
- **Base count.** Σ_{a,b} |(s_{a,b} + A₂) ∩ B(0, R)| = |(1/N)·A₂ ∩ B(0, R)| = |A₂ ∩ B(0, N·R)|, because the N² cosets partition (1/N)·A₂ ✓.
  - A column-wise lower bound (count ≥ 2f(x_k) − 1 per column, plus a 1D Riemann-sum bound for Σ dArm·2f, no 2D measure theory) gives an average ≥ (2π/√3)·R² − C·R/N with C ≈ 6.4.
  - With N = ⌈10⁵·R⌉ the error is ≤ about 6.4×10⁻⁵ points, which is negligible.
  - **Note N2-4:** this needs a 1D Riemann-sum lemma; 1D interval integrals are already used in `SecondOrderBounds`.
- **CRITICAL CHECK ✓.**
  - Rotating by 90° maps e₁ ↦ (0, 1) (pure vertical) and e₂ ↦ (−√3/2, ½). In armchair coordinates, s_x = −(b/N)·dArm and s_y = a/N + b/(2N).
  - Column k sits at x_k = dArm·(k − b/N) and has recess t_k = frac(f(x_k) − hCut − (k mod 2)/2 − a/N − b/(2N)).
  - For fixed b, the column set is fixed, and as a runs over Fin N, t_k runs over a 1/N-spaced grid shifted by a constant. So #{a : t_k ∈ [t₁, t₂)} = (t₂ − t₁)·N ± 1, and the average is (t₂ − t₁) ± 1/N exactly ✓.
  - The k mod 4 ∈ {0, 1} rule loses at most ±2 columns per band.

### 2.2 Five-band separation `[V]` (analytic identities plus brute force at R = 50,000 and R = 150,000)
**Interpretation used** (the blueprint is terse; the Lean definitions must match this):
- Doubled points: p_{L/R} = (x_k ∓ ½ − sgn(x)·s₀, f(·)), on the circle and shifted uphill toward x = 0.
- Single point: (x_k, f(x_k)).
- Carve |x| ∈ [u₀R + 2, u₁R − 2]; place in [u₀R + 4, u₁R − 4]; columns in |x| < 2 and in the inter-band gaps are left untouched.

**Adjacent-column identity (exact, curvature cancels).** When t_k ≥ tLo > ½ + σ_max·dArm, the neighbouring columns satisfy top_{k±1} = top_k + ½ with no wrap, and t_{k±1} < tLo, so **k ± 1 never receive a placement**. The tLo margins in the five bands are +2.08, +2.08, **+1.89**, +2.45 and +2.65 ×10⁻⁴ (σ = x/√(R² − x²) at u₁) ✓.

**Single placement:**
- distance to column k = hCut + t_k ≥ 1;
- distance to column k ± 1 is √(3/4 + (hCut + t_k − ½)²) ≥ 1.

Both hold exactly, with **equality at t_k = tLo**: zero slack, which the non-strict separation allows. The Lean proof must therefore be exact, not margin-based.

**Doubled pair.** At t = tDbl with exact circle heights, the worst-case distance minus 1 over each band is:

| Band | p_R–col k | p_L–col k | **p_R–col k+1** | **p_L–col k−1** |
|---|---|---|---|---|
| 0 | +0.509 | +0.522 | +3.40e-4 | **+2.36e-4** |
| 1 | +0.496 | +0.535 | +3.40e-4 | +3.99e-4 |
| 2 | +0.482 | +0.548 | +4.64e-4 | +2.96e-4 |
| 3 | +0.468 | +0.560 | +3.75e-4 | +3.26e-4 |
| 4 | +0.454 | +0.572 | +2.93e-4 | +3.26e-4 |

**Other pairs:**
- p_L–p_R: horizontal distance 1.
- Doubled pair vs column k ± 2: horizontal 2·dArm − ½ ∓ s₀ ≥ 1.148.
- Doubled pair vs a single in column k ± 2: horizontal ≥ 1.148 (the mod-4 rule rules out a double there).
- Double vs double at |k − k′| ≥ 3: horizontal 3·dArm − 1 = 1.598.
- Guard gaps: placed points are ≥ 2 horizontally from any uncarved column.
- The x = 0 seam: placements are ≥ 8 apart, and the sign flip of s₀ is harmless.
- Separate sectors: |x| ≤ 0.075R corresponds to ±4.3°, so sectors are ≥ 0.867R apart.

**Brute force.** Full one-sector builds (both halves, all 5 bands) over random (s_x, s_y):
- R = 50,000, 40 trials: min distance over pairs involving a placed point = **1.0000000032**.
- R = 150,000, 12 trials: **1.0000000005**.
- Every check passes ✓. The only sub-1 value seen (lattice–lattice) is floating-point rounding of an exact distance of 1.

### 2.3 Gain total and the required constant fix
- The ideal gain is 12 half-sectors × Σ_b (u₁ − u₀)/dArm × (1 − tDbl)/2 × √3/(2π) = **0.004320** ✓, matching the blueprint.
- **N2-1 (must fix).** The guard design carves the strips [u₀R+2, u₀R+4) and (u₁R−4, u₁R−2] **without any placements**. Each band-half therefore loses about (4/dArm)·hCut ≈ 2.2 points, plus (8/dArm)·g. In total:
  - **c_* ≥ 0.004320 − 37.50/R**;
  - Monte-Carlo agrees with this model: 108.4 vs 107.9 points per sector at R = 50,000, and 375.7 vs 369.1 at R = 150,000.
- **At R = 50,000 this gives c ≈ 0.00357 < 1/250.** R ≥ 117,157 is required (R = 150,000 gives 0.004070). The statement "|S| ≥ (2π/√3)R² + G·R for all R ≥ 50,000" with G sized for 1/250 is false.
  - **Fix:** use **R₀ = 200,000**, which gives c ≈ 0.004133, or carry an explicit −C constant. Because the final theorem is ∀ᶠ n, this only changes constants (n ≳ 1.5×10¹¹).
- **N2-2.** Doubled-pair margins (≥ 2.36×10⁻⁴) and tLo margins (≥ 1.89×10⁻⁴) are positive but small. The Lean proof needs explicit curvature bounds |f(x ± d) − f(x) ∓ f′(x)·d| ≤ d²/(2R·(1 − u²)^{3/2}), which is about 2.6×10⁻⁶ at R = 50,000 and smaller at R₀ = 200,000.
- **N2-3.** These checks validate **my reading** of the blueprint (§2.2). The Lean definitions (the uphill shift as an x-translation of both doubled points by sgn·s₀, the untouched seam |x| < 2, and the carve/placement windows) must match it exactly.

---

## Part 3 — Spec `cycle19-peak-cliff-jamming-u8-v1`: NOT YET SEAL-READY

### 3.1 `N_confirm` exposure `[V]`
`exposure_scan.py` scanned every tracked `experiments/results/*.json` (n-keys, point-array lengths, n-lists), every `experiments/*.py` and `docs/**`.
- **Result:** **zero** optimization or archive exposure for all 10 integers {247, 264, 384, 364, 499, 517, 690, 704, 913, 928}.
- `cycle16_a2_baselines.json` contains only n ∈ {331, 506, 697, 902, 1057} ✓.
- The only mentions are **design-time pure-A₂ baseline values**: in `docs/debates/cycle19_abduction_debate.md` (c₄₉₉(A₂) and c₉₁₃(A₂), plus the N_confirm list) and in the spec itself. These are disclosed (the selection used them). Carbon's Stage-1 scratch probes on these n are `[L]`, since the debate asserts confirm_peeks = 0.

### 3.2 Blockers
- **B1 (I4.a/I4.b/I4.c disclosure).** Part B's outcomes are **already observed**. Carbon's Stage-1 findings F1 and F3 executed the Part B procedures:
  - F1 Round-0 certification: 17/17 non-91 Part-3B winners and 9/9 Tier-A winners;
  - F3 on n = 217 (all S₁ edges, |a| ≤ 2): exact −2.5337×10⁻⁹ at t = 10⁻³;
  - F3 on n = 697: collision at t ≥ 10⁻⁵.

  The spec must add a §0-style **pre-seal exposure disclosure** saying that Part B is a replication/diagnostic whose results are known. It must also label as **post-hoc re-specs** both the new E⁺ slack floor (10⁻³, from the Cycle 18 verifier diagnostic) and the F3 LP change (all S₁ edges, |a| ≤ 2, versus Cycle 18's w-tight rows and |a| ≤ 100), each with its reason. The Cycle 18 sealed verdicts stand unchanged.
- **B2 (spec determinism).** The seed tables are not fully determined:
  - T2 lists "h ∈ {0.48, 0.52}" for 4 seeds;
  - T3 lists "k_vac ∈ {3, 6}" for 4 seeds;
  - T4 lists {3, 6}-sector × {10°, 20°, 30°} (6 combinations) for 4 seeds;
  - T1 has no rule for hitting exactly n when an A₂ disk at a Wyckoff centre does not contain exactly n points (trim/pad rule).

  Enumerate all 16 seeds per n explicitly (parameters plus RNG seeds), pin the trim/pad rules, and put them in the sealed script.
- **B3 (I5.e equal budget, pooling).** Part C adds origin runs (`a2_disk_origin`, `a2_reul3_origin`, `max_iter = 1200`) at **n = 247 ∈ N_confirm**, but the spec does not say whether they enter c^max(247) for Gate A or the Gate C evaluation. If they do, 247 gets 18 runs against 16 everywhere else. State that they are **excluded** from Gates A and C (descriptive only), or run the same extra seeds for all 10 n.

### 3.3 Clarifications (recommended before sealing v2)
- **C1.** Gate A-H2's second clause (Δc̄_pair ≥ +0.06) is partly **seed-determined**: T1 seeds exact A₂ peak disks, and Δ_A₂ ≈ 0.29–0.35 is known in advance. Interpret a positive result as "lattice-shell structure persists among best-found packings", not as proof of an optimizer artifact. Add a descriptive sensitivity analysis (Δ without T1; Δ relative to Δ_A₂).
- **C2.** Define "KKT-certified" for Gates A and C exactly: stress_inf_res ≤ 1e-10 **and** `motzkin_ok`, active tolerance, and the exact-separation requirement.
- **C3.** Give runtime planning: 160 runs × `max_iter = 1200` at n up to 928 is likely hours. State per-run iteration and time caps, say the budget is not a stopping rule, and require run-level n_unknown accounting for non-converged or non-KKT runs.
- **C4.** The [U] #8 "decision" in B2.2 has no explicit classification rule. Pre-register the criteria for:
  - "descent persists" (e.g. the Cycle 18 qualifying-pair rule with thresholds);
  - "converts to first-order flex" (E⁺_robust > 0);
  - "second-order-rigid / jammed".

  Also pin the step sizes and the polish/stop parameters.
- **C5.** Add an N_confirm read-once rule: no pilot or tuning runs on N_confirm, confirm_peeks budget = 1, and any re-run after viewing demotes N_confirm to explore data (I5.c).
- **C6.** Gate C-H4-Penalty's `certified_any_full_n_release` counts trivial single-rattler Round-0 releases. That is weak evidence for H4, so report the rattler-free/collective-only subset separately.
- **C7.** "Jammed" now uses E⁺_robust = 0, whereas Cycle 18 used raw E⁺. Report both for comparability.
- **C8.** In pair 2, the cliff (364) has the smaller n while the other four pairs have the cliff at the larger n. The drift effect is negligible against the 0.06/0.04 thresholds, but note it.
- **C9.** Persisting full `pts` plus exact witnesses (§2.5) is good (I2.b). Also persist the SLTP seed configurations, so that I4.a/I2.b verification does not require re-running seed generators.

---

## Remaining `[U]` / `[L]`
- No Track 1A/1B Lean code exists yet. Proof feasibility for the curvature bounds, the 1D Riemann-sum count and the collinear lemma is `[E]`.
- Carbon's Stage-1 scratch work on N_confirm is `[L]` (zero, per the debate).
- `pdflatex` compilation of the Paper 2 tex is `[U]`.

**Sources:** [AMS Proc. 142(3)](https://www.ams.org/journals/proc/2014-142-03/S0002-9939-2013-11657-6) · [arXiv:1204.4403](https://arxiv.org/pdf/1204.4403)
