# Cycle 6 Independent Verification Audit — Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_32d7db54ac5e`. **Date:** 2026-11-30.

**Repository changes:** this report is the only file written. No Lean file was modified, and `Erdos103/Defs.lean` has the same sha256 as `HEAD` (`a80e29dd…`).

**Scripts and evidence:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c6_claude_audit/`

| File | Contents |
|---|---|
| `a1_audit.py` → `a1_out_fixed.json`, `all_a1_out.json` | 90-digit polish, KKT/LP, rattlers |
| `a5_krawczyk.py` | interval certification |
| `b6_core.py` | stressed-core LP, symmetry, passenger release |
| `b7_pockets.py` → `pockets_check.txt` | pocket-radius audit |
| `a3_image_match.py`, `a9_from_image.py`, `overlay_n48.png`, `zoom_n43_v36.png`, `cmp_n43/48.png` | Friedman GIF registration |
| `n48_imgstart_out.json` | the second n = 48 configuration |
| `palomar/llms.txt` | Palomar submission rules |

Input sha256 values:
- `cycle06_probe_n43_50.json`: `511c041c…`
- `cycle06_pocket_inradius_n8_50.json`: `14f982a4…`
- `cycle04_n32_certified.json`: `9e95d5e4…`

---

## Executive summary

| Item | Verdict |
|---|---|
| A1 build / fresh compile / forbidden tokens | **PASS** |
| A1 `#print axioms` (all 177 public declarations, all 9 modules) | **PASS**. Every result ⊆ `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. |
| A2 `Defs` unchanged and faithful to formal-conjectures | **PASS** |
| A2 statement faithfulness / quantifiers / hidden hypotheses | **PASS**. No plateau or conjectural hypotheses, and the quantifier order is correct. |
| A2 `hfull` vs `hsep` | **FLAG (info):** `hfull` is *redundant*, because `hsep` already implies covolume ≠ 0. Harmless. |
| A2 docstrings | **FLAG (minor):** one non-existent theorem name, one private-lemma docstring mismatch, plus wording notes. |
| A2 non-vacuity | **FLAG (info):** both main theorems are correct implications, but no n is known to satisfy their antecedent. `eventually_not_isMinimiser_of_covolume_gt` is genuinely unconditional and non-vacuous. |
| A3 Palomar readiness | **NOT READY as is.** Porting to the Lean `module` system, a Challenge file, `comparator.json`, `formalization.yaml` and the reusable preflight workflow are all required. |
| B1 n = 43–50 feasibility and Krawczyk | **PASS**: all 8 stressed cores certified at radius 1e-60. |
| B1 match vs Van Horn (GIF + re-optimisation) | **7/8 identical.** **n = 48 is a NON-CONGRUENT TWIN of Van Horn's configuration with the SAME D²** (see §B1.3). This is a major finding. |
| B1 producer diagnostics | **FLAG:** passenger list for n = 45 (41 is core, not a passenger); active counts at n = 46 and 49 include pairs that are inactive at the exact root. |
| B2 pocket radii, n = 8–50 | **PASS**: every reported pocket has ρ_sim > 0 at 90 digits against the certified cores, and the counts match. **FLAG:** the "independent balls" claim fails for the coupled rattler pairs at n = 28 (0,7) and n = 49 (30,47). Freedom is still positive, with a halved joint radius. |
| B2 n = 2–50 summary statistics and n = 32 rat = 0 | **PASS** (recomputed; see §B2.3) |

---

## PART A — Lean 4 modules (`Eisenstein`, `BoxBM`, `Bridge`, `Lattice`)

### A1. Compilation and axioms — PASS
- `lake build`: `Build completed successfully (3414 jobs).`, `EXIT=0`.
- Fresh `lake env lean` on `Eisenstein.lean`, `BoxBM.lean`, `Bridge.lean`, `Lattice.lean` and `Erdos103.lean`: every one exits 0 with **completely empty output**, i.e. 0 errors, 0 warnings, 0 linter messages.
- Forbidden-token grep (`sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, opaque, set_option, macro, elab, syntax, csimp, ofReduceBool, trustCompiler, run_cmd, #eval, #exit, decide := true, import Lean`, …): the only hits are the phrase "`sorry`-free" in three module docstrings.
- `#print axioms` on all 177 `theorem`/`lemma` declarations across the 9 modules (namespace-qualified):
  - 148 use `[propext, Classical.choice, Quot.sound]`;
  - 13 use `[propext, Quot.sound]`; 4 use `[propext]`; 12 use no axioms (the `EisensteinInt` `@[simp]` coordinate lemmas);
  - all subsets of the standard three; **zero** `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
- `card_unitsFinset` uses kernel `decide`, not `native_decide`.

### A2. Statement faithfulness — PASS (with flags)
- **Defs.** `Erdos103/Defs.lean` is byte-identical to `HEAD`. It remains faithful to `FormalConjectures/ErdosProblems/103.lean` (commit `7db2ea3`, as audited in Cycle 4).
- **Eisenstein:**
  - The multiplication (a + bζ)(c + dζ) = (ac − bd) + (ad + bc + bd)ζ is correct for ζ² = ζ − 1, with ζ = (1 + i√3)/2.
  - N(a + bζ) = a² + ab + b² = |a + bζ|². `conj` is correct, and `EuclideanDomain` uses nearest-integer rounding (N(r) ≤ ¾·N(w)).
  - `isUnit_iff_natNorm_eq_one` and `unitsFinset` (6 units) are correct.
  - `card_normFinset_le`, i.e. r_{A₂}(M) ≤ 6τ(M) for M > 0, is proved by a clean induction on the smallest prime factor:
    - split/ramified case: z = π^j·π̄^{e−j}·w, giving ≤ e + 1 choices;
    - inert case: p | z.

    No mod-3 classification is used. This is correct and is exactly the uniform bound I recommended in Cycle 5.
  - `card_divisors_pow_nine_le` (τ(M)⁹ ≤ (14⁹)^256·M) and `card_normFinset_pow_nine_le` are correct. The constant is astronomically loose, which is irrelevant under `∀ᶠ`.
- **BoxBM:**
  - `OpenBox` is a nonempty open axis-parallel rectangle.
  - `box_brunn_minkowski`: (√ΣA + √ΣB)² ≤ vol(⋃A + ⋃B) for pairwise-disjoint nonempty families, by Hadwiger–Ohmann induction on `A.card + B.card`. The statement is faithful; `totalArea` equals the union's measure under disjointness.
  - `unitSquareUnion_symm_volume_le`: |S| ≤ vol(½(U − U)). Correct.
- **Bridge:**
  - `a2Vec (a,b) = (a + b/2, (√3/2)·b)` and `a2Lattice = range a2Vec` give the unit A₂ lattice.
  - `IsTriangularLatticeSubset A :≡ ∃ f : Plane ≃ᵢ Plane, f '' A ⊆ a2Lattice` is faithful, with isometries allowed.
  - `card_diamPaired_le_normFinset`, `volume_le_polar_integral` (needs only measurability plus a continuous nonnegative radial majorant), `volume_disk_eq`, `pi_div_four_mul_minDiam_sq_le` (Lemma 3a, all n) and `integral_supCos_sq_le` (∫c² ≤ 2π − π/(9N²) for symmetric unit Φ) are all correctly stated.
  - **Main theorem:** `∀ᶠ n in atTop, (∃ A, IsMinimiser n A ∧ IsTriangularLatticeSubset A) → h n = ⊤`.
    - No extra hypotheses; `h` and `IsMinimiser` come from `Defs`.
    - The quantifier order (eventually in n, then ∃ A) is the intended one.
    - The internal chain is M ≤ 144²k⁸ together with r(M)⁹ ≤ C·M, with N₀ = max 4 (4(144¹⁸C⁸ + 1) + 20). It is consistent with the module doc and with Route Ω.
- **Lattice:**
  - `sqrt_three_div_two_le_covolume`, `exists_isometry_planarLattice_eq_a2`, `eventually_not_isMinimiser_of_covolume_gt` and `eventually_h_eq_top_of_lattice_minimiser` are all faithful.
  - The last one concludes `covolume = √3/2 ∧ h n = ⊤`, eventually in n.
  - `eventually_not_isMinimiser_of_covolume_gt` assumes **only** `√3/2 < covolume`. It needs neither `hsep` nor `hfull`, which makes it a stronger and correct statement: for example, Z² (covolume 1) eventually contains no minimiser.
- **`hfull` vs `hsep` (answer):** `covolume v₁ v₂ = 0` can **never** satisfy `hsep`:
  - if v₁ = 0, take (a, b) = (1, 0);
  - if v₂ = λv₁ with λ = p/q rational, then q·v₂ − p·v₁ = 0;
  - if λ is irrational, Dirichlet approximation makes a + bλ arbitrarily small and nonzero.

  So `hfull` is **implied by** `hsep`. It is a redundant but harmless standard full-rank hypothesis. Removing it would need a Dirichlet argument in Lean, so keeping it is fine.
- **Non-vacuity:**
  - Both bridge theorems are implications whose antecedent (a lattice minimiser for some large n) has **no known instance**. All known records for n ≤ 50 are non-lattice.
  - Their real content is the contrapositive: if h(n) < ⊤, then no minimiser for that n lies in A₂, and none lies in any unit-separated lattice either.
  - `eventually_not_isMinimiser_of_covolume_gt` is genuinely non-vacuous and unconditional.

**Docstring flags:**
1. `Lattice.lean` module doc, item 2, names `isTriangularLatticeSubset_of_covolume_eq`. **No such declaration exists**; the theorem is `exists_isometry_planarLattice_eq_a2`.
2. `Bridge.lean`, `exists_extreme_inner_ge` (private): the docstring speaks of pairs "⟪x − y, u⟫ ≤ ⟪a − b, u⟫". The lemma is single-point: ∀ x ∈ X, ∃ a ∈ ext, ⟪x, u⟫ ≤ ⟪a, u⟫.
3. "(Unconditional)" in the two main docstrings is accurate (no extra hypotheses), but it may read as stronger than it is given the non-vacuity status above. Suggest adding "(antecedent not known to be satisfiable)".
4. `eventually_not_isMinimiser_of_covolume_gt`: the docstring says "full-rank planar lattice"; the hypothesis `√3/2 < covolume` already implies full rank, and no separation hypothesis is needed. Worth stating, since it is a strength.

### A3. Palomar Registry readiness (Cycle 7)
Source: the public `https://submit.palomar-registry.org/llms.txt` (fetched; copy saved in the scratch directory). The binding policy is `PalomarRegistry/PalomarPolicy` CONTRIBUTING.md and specification.md, which I did not fetch.

**Required changes:**
1. **Lean module system.** Every committed `.lean` file must begin with `module`, with doc comments after it, `public import`s, and `@[expose] public section` or exposed definition bodies wherever statements depend on them (`Plane`, `IsSeparated'`, `IsMinimiser`, `Congruent`, `h`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`, `covolume`, `IsLatticeSubset`). Then rebuild and rerun Comparator. None of our 9 files currently uses `module`.
2. **Line limits.** Each file must be ≤ 10 000 lines; ours max out at 1 403 (OK). The Challenge file must be ≤ 1 000 lines and ≤ 100 KiB.
3. **`Challenge.lean`.** It should contain only the definitions and the two theorem statements, with `sorry`. **Recommendation:** use the upstream definitions verbatim (`Metric.IsSeparated'` and the `ℝ²` notation), either by pinning formal-conjectures as a dependency or by reproducing it name-for-name. Our `Erdos103.IsSeparated'` is a different constant, and Comparator matches constants, not meanings.
4. **`Solution.lean`** re-exports the proofs. **`comparator.json`** lists the theorem names and the permitted axioms `[propext, Classical.choice, Quot.sound]`. **`formalization.yaml`** carries the metadata.
5. **Preflight.** Run the reusable workflow `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@<full-sha>` with `mode: full`, `execution_profile: palomar-standard-v1`, a 12-character lowercase alphanumeric `request_id`, `options` containing `comparator_config_path` and a truthful `authorization_relationship`, and the same pinned `pipeline_commit`. Submit only after `status: pass`. A local `lake build` is not an equivalent check.
6. **Editorial risk.** The cycle-4 debate notes that a rejection is permanent. Both main results are conditional bridges whose antecedent has no known instance. The unconditional exclusion theorem and the **n = 48 twin** (§B1.3) are the strongest content. Consider pairing them, for example with a Lean-certified explicit pair of non-congruent configurations with equal r² — a substantial but finite task.

---

## PART B — Numerics: n = 43–50 and pockets, n = 8–50

Method:
- 90-digit Gauss–Newton polish on the exact active set (pairs with |d − 1| or |D − d| < 1e-11). Every n converged quadratically to residual ≤ 1e-85.
- Stress via LP (max–min multiplier). Passengers are vertices all of whose active edges are unstressable.
- Rattlers are vertices with no active edge.
- Interval Krawczyk test on the gauge-fixed stressed core. Overdetermined cores use a QR-pivoted square subsystem; the remaining equations are enclosed to ≤ 5e-89.

### B1.1 Table, n = 43–50 (all D² are Krawczyk-certified; the enclosures agree with the listed digits to ≥ 50 digits)
Stress sign convention below: cables > 0, struts < 0. The coordinator's convention "ω_strut > 0, ω_cable < 0" is the same thing after a global sign flip.

| n | D² (30 digits) | Friedman | s | c | stressed core | s+c vs 2·core−2 | rank / 2·core−3 | core LP t* | rat (free) | passengers | tri | \|Aut\| | c_n | core gaps (strut / cable) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 43 | 40.634064449969584053063316437476 | 40.63406+ ✓ | 72 | 12 | 43 | 84 = 84 | 83/83 | 0.00409 | 0 | — | 7 | 1 | 0.511318 | 0.0220 / 1.21e-3 |
| 44 | 41.633700778888331636252966362978 | 41.63370+ ✓ | 73 (+2 pass.) | 11 | 43 | 84 = 84 | 83/83 | 0.00903 | 0 | 15 | 9 | 1 | 0.512992 | 2.05e-4 / 3.48e-3 |
| 45 | 42.366441050003470701847052334795 | 42.36644+ ✓ | 84 (+3) | 9 (+3) | 42 | **93 > 82** | 81/81 | 0.01102 | 0 | 32, 38, 44 (C₃ orbit) | 31 | **3 (C₃)** | 0.535167 | 0.208 / 8.69e-4 (×3) |
| 46 | 43.716145205102978632916863787199 | 43.71614+ ✓ | **73** | **12** | 43 | **85 > 84** | 83/83 | 0.02205 | 3 (12, 17, 31) | — | 12 | 1 | 0.510137 | 7.27e-4 / 1.47e-2 |
| 47 | 44.594525209282339037261238097294 | 44.59452+ ✓ | 74 | 12 | 44 | 86 = 86 | 85/85 | 0.00992 | 3 (4, 6, 24) | — | 12 | 1 | 0.521039 | 0.0132 / 8.20e-3 |
| 48 | 44.981688224747080020576462323318 | 44.98168+ ✓ | 93 | 12 | 48 | **105 > 94** | 93/93 | 0.07131 | 0 | — | 19 | **3 (C₃)** | 0.568295 | 0.188 / 0.0750 |
| 49 | 46.944828980578247789030386021991 | 46.94482+ ✓ | 76 (+1) | 10 | 43 | **86 > 84** | 83/83 | 0.01032 | 5 (20, 23, 30, 34, 47) | 40 | 17 | 1 | 0.498896 | 0.0106 / 1.17e-3 |
| 50 | 47.933295399497044661660467765049 | 47.93329+ ✓ | 82 (+1) | 14 | 49 | 96 = 96 | 95/95 | 0.00641 | 0 | 19 | 6 | 1 | 0.501765 | 5.03e-4 / 1.46e-2 |

- **Every stressed core is a strict isolated local minimiser** (first-order sufficient condition: full-rank augmented Jacobian and strictly positive LP stress). Newton residuals are 1e-86 to 1e-89, and min d − 1 and max d − D are both ≈ 1e-90.
- **Friedman:** all 8 values are consistent with truncation. For n = 46, 47, 48, 49, 50 they are consistent *only* with truncation (rounding would change the last digit), so Van Horn's entries truncate.
- **Targeted answers:**
  - **n = 43:** pure **Species A**. It is square, has a one-dimensional self-stress, t* > 0, rat = 0 and |Aut| = 1.
  - **n = 44:** one zero-stress **passenger** (v15, contacts (3,15) and (15,31)). It is releasable: after moving 1e-4 it is free with clearance 3.3e-5, and the recentered pocket gives ρ = 4.07e-4. The stressed 43-core is square with t* = 0.0090.
  - **n = 45:**
    - The producer's / my first LP passenger list [32, 38, 41, 44] was **wrong for v41**. That vertex carries stressed edges and belongs to the core.
    - The correct passengers are **32, 38, 44**, one C₃ orbit. Each has one strut and one cable contact at zero stress. All are sequentially releasable (clearance ≈ 1e-4 / 1.5–2.9e-5), with recentered ρ = 0.02449.
    - The 42-core is overdetermined by 11 (self-stress dimension 12) and Krawczyk-certified with that core.
  - **n = 46:**
    - The producer's "s_gap = 1.3e-6" refers to pair (17,19), which is **genuinely inactive** at the exact root: d − 1 = **1.3478e-6** (90 digits).
    - However the producer's tolerance (1e-6) also counted three closer pairs as active, and these are **all inactive at the exact root**: (17,36) has d − 1 = **8.74563e-8**; (20,31) has **1.18645e-7**; the cable (31,39) has D − d = **1.05732e-9**.
    - So the exact counts are s = 73, c = 12 (the file says 75/13). The rattlers 12, 17, 31 are free even at the raw positions.
    - The **4.48e-5 pocket of v17 is genuinely, strictly open**: ρ_sim = 4.475761493e-5 at 90 digits, matching the file.
    - The core is overdetermined by 1 and consistent.
  - **n = 47:** three free rattlers (raw clearances 7.7e-3, 2.5e-5, 2.8e-5; recentered 0.0316, 1.37e-3, 4.32e-3). The core is square with t* = 0.0099.
  - **n = 48:** rat = 0; the exact symmetry group is **C₃ (order 3, rotations only, chiral)**; 19 unit triangles; overdetermined by 11 (self-stress dimension 12); very robust gaps (0.188 / 0.075); a central unit equilateral triangle (radius 1/√3). **D² is the largest real root of the irreducible sextic x⁶ − 74x⁵ + 1453x⁴ − 6944x³ + 13760x² − 12288x + 4096** (residual 4e-76). See §B1.3.
  - **n = 49:** "rat = 6" is confirmed as 5 free rattlers plus 1 releasable passenger (v40, contact (39,40) at zero stress, plus a near-contact (24,40) open by 6.58e-10). All six have ρ_sim > 0 *simultaneously* in the recentered configuration. However rattlers 30 and 47 share one pocket: after recentering they are only 1.0238 apart, so they cannot move independently within their full ρ balls (see §B2.2). The core is overdetermined by 2, and the file's s = 78 includes the 6.58e-10 pair (exact s = 77 with the passenger edge).
  - **n = 50:** one releasable passenger (v19, contact (19,31)); ρ = 0.0154. The 49-core is square with t* = 0.0064.

### B1.2 Registration against Van Horn's GIFs (`mm43`–`mm50`)
- All 8 GIFs give exactly n detected dots.
- Similarity registration against our configurations gives RMS 0.008–0.019 units (max ≤ 0.08) for n = 43, 44, 45, 46, 47, 49, 50, where 1 px ≈ 0.03 units.
- SLSQP started from the GIF dot positions converges to **our exact D²** (to ≤ 5e-13) for n = 44, 45, 46, 47, 49, 50, so those are the same configurations.
- **n = 43:** the image-start run landed in a *different* strict local minimum. It has D² = 40.634065922365871846… (**+1.47e-6 above ours**), differs from ours by one contact flip (our strut (16,36) is replaced by a cable (36,41)), and sits only 0.0022 units RMS from ours. Pixel inspection of `mm43.gif` (`zoom_n43_v36.png`) settles it: blue **(16,36)** is present (25/40 samples blue) and red (36,41) is absent (9/40). **Van Horn's n = 43 is ours**, the lower of the two minima.

### B1.3 MAJOR FINDING — n = 48 has two non-congruent rigid minimisers with identical D²
- Our n = 48 registers to Van Horn's GIF with RMS **0.110** (max 0.18). The outer 21 points match; the inner 27 points are re-packed.
- SLSQP from Van Horn's image converges to a **second configuration** (`n48_imgstart_out.json`). It registers to the GIF with RMS **0.011**, so **this second one is Van Horn's**.
- Both configurations:
  - are Krawczyk-certified (radius 1e-60) strict isolated local minimisers;
  - have rat = 0, s = 93, c = 12, rank 93/93, t* = 0.07131, C₃ symmetry and 19 unit triangles;
  - have **D² equal to ≥ 85 digits** (difference 0.0 at 90-digit precision; identical 50-digit Krawczyk enclosures);
  - have D² satisfying the same irreducible sextic (residual 3.9e-76 for each). Exact equality is not symbolically proven, but the numerical evidence is overwhelming.
- They are **not congruent**:
  - the congruence-invariant `sqSum` differs: **16363.3208… vs 16350.0224…** (`Release.lean`'s `sqSum_congr` makes this a valid invariant);
  - 603 of the 1128 sorted pairwise distances differ, by up to 0.145;
  - the best registration allowing reflections still has RMS 0.109;
  - the inner centroid-radius spectra differ (ours: 1.382 ×6, 1.577 ×3, …; Van Horn's: 1.261 ×3, 1.476 ×3, 2.256 ×6, 2.467 ×6, …), while the outer shell (radii 3.239 ×6, 3.323 ×6, 3.408 ×6, 3.488 ×3) is identical.
- Mechanism: the outer shell plus its cables fixes D, and the overbraced interior admits two distinct rigid fillings.
- **Consequence:** if 44.98168822474708… is the global optimum D(48)², then **h(48) ≥ 2 with no rattler mechanism at all**. This is the first rigid multiplicity candidate found in the project, and is directly relevant to the `erdos_103.variants.two_le` question. The global optimality of n = 48 is of course unproven.

### B2. Pocket inradius audit (n = 8–50)
**B2.1** I polished **all** n = 8–50 configurations from the producer's raw sources to residual ≤ 4e-86. For each reported pocket vertex I evaluated, at 90 digits against the polished core plus all recentered rattlers, the simultaneous clearance ρ_sim = min(min d − 1, D − max d).
- **The rattler/passenger counts match the file for all 43 n.** (Passengers use the edge criterion: 28 → {0, 7}; 44 → {15}; 45 → {32, 38, 44}; 49 → {40}; 50 → {19}.)
- **Every ρ_sim > 0.** All match the file to ≥ 7 significant digits.
- Every recentered configuration is globally valid: min d − 1 ≥ −1e-79 (active core struts) and max d − D ≤ 1e-79.

Required near-wall cases (raw clearance → recentered ρ_sim, 90 digits):

| n | Vertex | Raw clearance | Recentered ρ_sim |
|---|---|---|---|
| 26 | v0 | 4.654e-9 | 0.0101709 |
| 28 | v0 | passenger (0) | 0.00256109 |
| 28 | v7 | passenger (0) | 0.00256109 |
| 34 | v17 | 3.134e-7 | 0.0156768 |
| 34 | v23 | 0.0190 | 0.0300368 |
| 39 | v2 | 7.95e-4 | 3.0512e-3 |
| 39 | v3 | 1.11e-10 | 3.3749e-3 |
| 39 | v23 | — | 0.100618 |
| 39 | v27 | — | 0.0267831 |
| 44 | v15 | passenger | 4.06519e-4 |
| 45 | v32, v38, v44 | passengers | 0.0244941 (each) |
| 46 | v12 | 9.76e-3 | 0.0147983 |
| 46 | v17 | 8.75e-8 | **4.475761e-5** |
| 46 | v31 | 1.06e-9 | 5.98255e-3 |
| 47 | v4, v6, v24 | — | 0.0315795, 1.37375e-3, 4.32123e-3 |
| 49 | v20, v23, v30, v34, v40, v47 | — | 0.0127182, 9.95782e-3, 0.0237429, 9.13697e-3, 0.0130476, 0.0237867 |
| 50 | v19 | passenger | 0.0154336 |

So `h_eq_top_of_free_point` applies cleanly to the recentered certified local minimum for n ∈ {8, 11, 18, 20, 21, 25, 26, 28, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50}, **conditional on global optimality**. For the passenger cases, the recentered configuration (equivalently, sequential release, which I verified) supplies the free point.

**B2.2 FLAG (docstring and claim in `pocket_inradius.py`).** The script claims "for multiple rattlers we also verify pairwise ‖z_i − z_j‖ − ρ_i − ρ_j ≥ 1 so all rattlers move independently". That check is **not performed**, and it **fails** for two coupled pairs:
- n = 28 (0,7): d − 1 = 0.00256, so ρ₀ + ρ₇ = 0.00512 > 0.00256;
- n = 49 (30,47): d − 1 = 0.02379 against ρ_sim ≈ 0.0237 each.

Their *joint independent* radii are half the pair slack: **1.28e-3** and **1.19e-2**. These are still strictly positive, so the "positive simultaneous freedom" conclusion stands, but the stated per-vertex ρ_sim are one-at-a-time radii. Every other multi-rattler pair has slack ≥ 0.88, so the independence criterion holds there.

**B2.3 Summary statistics (recomputed; n = 2–7 are rigid; "rattler" includes passengers):**

| Range | n with rattlers/passengers | Rigid n | Bulk fraction |
|---|---|---|---|
| n = 2–20 | 4/19 (21.1 %) | {2–7, 9, 10, 12–17, 19} | 4/209 = 1.91 % |
| n = 21–33 | 4/13 (30.8 %) | {22, 23, 24, 27, 29–33} | 5/351 = 1.42 % |
| n = 34–42 | 8/9 (88.9 %) | {37} | 17/342 = 4.97 % |
| n = 43–50 | 6/8 (75.0 %) | {43, 48} | 17/372 = 4.57 % |
| n = 34–50 | 14/17 (82.4 %) | {37, 43, 48} | 34/714 = 4.76 % |
| n = 2–50 | 22/49 (44.9 %) | 27 values | 43/1274 = 3.38 % |

- The n = 32 file `cycle04_n32_certified.json` has coordinates identical to the Cycle-4 audited set, so **rat = 0 is certified** (Species A, Krawczyk, Cycle 4).
- **Caveat:** the file's `n_struts`/`n_cables` were computed with a 1e-6 tolerance and over-count at n = 26 (41→40), 34 (c 10→9), 39 (55→54), 46 (75/13→73/12) and 49 (78→77). The pocket conclusions are unaffected.

**Remaining open items:**
- global optimality (everything h = ⊤ is conditional on it);
- a symbolic proof of D²-equality for the n = 48 twins (e.g. via the shared outer sub-framework) and of the overdetermined extra equations;
- the Palomar module-system port.
