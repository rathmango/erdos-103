# Cycle 20 Phase 1 Audit (Pre-Implementation / Pre-Seal)

- **Target:** `research/cycle20` @ `51f6cdf4`.
- **Files audited:**
  - `docs/debates/cycle20_abduction_debate.md`
  - Carbon's Stage-2 notes, `stage2_convergence.md`
  - Carbon's benchmark, `bench_d3_decide.lean`
  - `docs/specs/cycle20_u8_highprec_spec.md` (v1)
- **Role:** independent, read-only verifier. No repository file was modified, and `git status` is clean.
- **Code:** my own checks are in `<local-audit-dir>/c20_phase1_opus_scripts/`.
- **What I ran:**
  - The Track 1C benchmark, compiled from a private copy.
  - Exact integer re-derivation of both Track 1C witnesses.
  - Pre-flight edge counts and Stage-1 core membership for the Track 2 targets. For Stage 1 I used both my own maximum-support-stress LP and the sealed C19 `run_stage1_v4`.
- `N_confirm` was not touched.

## Verdicts

| Track | Verdict | One-line reason |
|---|---|---|
| **1A** `CircularityAndWidthStability.lean` | **PASS WITH FIXES** | All constants are exact, including the Barbier factor. Fixes: pin `C_in`; take the zero of the *translated* odd part; the D-Lipschitz bound needs its own proof; one cited lemma does not exist. |
| **1B** `GlobalRigidityAndHullSharp.lean` | **PASS** | Every signature matches. The edge cases (n = 3 with D = 1; m = 3, stars, collinear configurations) close, and the Sym2 edge counts have no factor-of-2 problem. |
| **1C** `CurvedHexComplete.lean` | **PASS WITH FIXES** | The checker design is sound and the benchmark compiles. However, the k = 6 witness that was benchmarked is the Q = 1000 variant, which **fails** the zero-Taylor `6k/3.1416` shortcut. The Q = 2000 witness the blueprint cites reproduces exactly and passes, but it has not been benchmarked. |
| **2** `cycle20_u8_highprec_spec.md` v1 | **PASS WITH FIXES — NOT seal-ready** | 7 blockers. The most serious: all three 217_t0.005 "near-active struts" are **rattler–core** pairs, and an absolute 1e-6 gap gate makes the outcome "genuine small gap" (which would refute H7) unclassifiable. |

---

## Track 1A — Circularity and width stability (PASS WITH FIXES)

Notation:
- D = minDiam n, c = c_n = secondOrderDefect n, A = polyArea P, L = polyPerim P.
- For a `WidthPartition` W:
  - w_k = ⟨v₊ − v₋, u⟩
  - g_k = ⟨c_k, u⟩, with c_k = ½(v₊ + v₋), equal to `oddSupportFun` on the arc
  - the arcs cover [β₀, β₀ + π]

**(a) Perimeter identity and 4A ≤ DL ✅**
- Cauchy's formula ∑ₖ∫ w_k = L is correct. It telescopes exactly like `sum_edgeArc_support_eq_two_mul_polyArea`: d/dθ⟨v, t⟩ = −⟨v, u⟩, then use `ht_edge`.
- 0 ≤ w_k ≤ ‖v₊ − v₋‖ ≤ D gives w² ≤ D·w. Combined with `two_mul_polyArea_le_half_sum_width_integral`:
  2A ≤ ½∑∫(w² − w′²) ≤ ½·D·L, so **4A ≤ DL** ✅.

**(b) O(1) Barbier deficit — the factor is exact ✅**
- From 4A ≤ DL: (D/4)(πD − L) ≤ πD²/4 − A.
- `linear_isodiametric_area_stability`, part `.1`, gives πD²/4 − A ≤ (π/2)(√3/2 − c)D + √3/2.
- Hence πD − L ≤ (4/D)[(π/2)(√3/2 − c)D + √3/2] = **2π(√3/2 − c) + 2√3/D**. This matches the blueprint exactly.
- The lower bound 0 ≤ πD − L is `polyPerim_le_pi_mul_diam`.
- No assumption c ≤ √3/2 is needed: the derivation itself forces the right-hand side to be ≥ 0.

**(c) Width-stability tent ✅ (proof-route fix needed)**
- Write g = D − w ≥ 0. Over any window of length π, ∫g = πD − L, because w is π-periodic (Cauchy identity plus `Function.Periodic.intervalIntegral_add_eq`).
- If g(θ*) = M, a D-Lipschitz g lies above the tent M − D|θ − θ*|. Its base 2M/D ≤ 2 < π fits inside one period, so M²/D ≤ πD − L and **w ≥ D − √((πD − L)D)**.
- Substituting (b) gives ≤ √(2π(√3/2 − c)D + 2√3) ✅.
- **Fix F1A-1:** `supportFun_lipschitz` only gives the constant ∑‖vᵢ‖, not D.
  - Translating the origin to a vertex would give 2D, and with it a factor √2 loss.
  - Prove D-Lipschitz directly from w(θ) = maxᵢ,ⱼ⟨vᵢ − vⱼ, u(θ)⟩. Each term is ‖vᵢ − vⱼ‖ ≤ D Lipschitz, and a max of D-Lipschitz functions is D-Lipschitz. This takes about 15 lines and needs no partition.

**(d) Steiner centre, Parseval, outer and inner disks ✅ (two fixes)**

Re-derived:
- **Identity.** 2A = ½∑∫(w² − w′²) − 2∑∫(g′² − g²). This is the split at `HullDefectScaling:2110`.
- **Factor 1.** Hence ∑∫(g′² − g²) = ¼∑∫(w² − w′²) − A ≤ πD²/4 − A ✓.
- **Translation invariance.** Shifting by z₀ gives g̃ = g − φ with φ = ⟨z₀, u⟩. Then:
  - ∫ over a π-window of (φ′² − φ²) = 0;
  - ∫(g′φ′ − gφ) = [gφ′] taken over [θ, θ+π], which is 0 because gφ′ is π-periodic.
  - So the deficit is translation-invariant ✓.
- **Steiner centre.** z₀ = (2/π)∫_half g·u = (1/π)∫_full g·u, which kills the n = ±1 modes; antiperiodicity kills the even modes. Hence ∫g̃′² ≥ 9∫g̃², so **∫g̃′² ≤ (9/8)(πD²/4 − A)** ✓.
- **Pointwise bound.** If g̃(θ₀) = g̃(θ₀ + π) = 0, then 2|g̃| ≤ ∫|g̃′| ≤ √(π∫g̃′²), so |g̃| ≤ √((9π/32)(πD²/4 − A)) ✓.
- **Outer radius.** h_{P−z₀} − D/2 = −(D − w)/2 + g̃ ≤ |g̃|. With linear area stability, (9π/32)·(π/2) = (3π/8)² and (9π/32)·(√3/2) = (3π/8)²·√3/π, which gives exactly **R_out ≤ D/2 + (3π/8)√((√3/2 − c)D + √3/π)** ✅.

Fixes:
- **Fix F1A-2 — the zero must be of g̃, not g.**
  - The blueprint cites `exists_oddSupportFun_eq_zero (… already in HullDefectScaling.lean)`. **That lemma does not exist.** The IVT zero appears only as a local `have hzero` inside `sum_widthPartition_odd_wirtinger`.
  - The zero is also of the *untranslated* g. The Cauchy–Schwarz step needs a zero of **g̃ = g − ⟨z₀, u⟩**.
  - The fix is easy: g̃ is continuous and π-antiperiodic, so IVT applies to g̃ directly. Export a general lemma for any continuous antiperiodic function.
- **Fix F1A-3 — pin C_in.**
  - The blueprint leaves C_in undefined.
  - The argument gives h_{A−z₀}(θ) ≥ D/2 − ½√((πD − L)D) − max|g̃|. So the honest radius is

    r_in = D/2 − ½√(2π(√3/2 − c)D + 2√3) − (3π/8)√((√3/2 − c)D + √3/π).

  - For an absolute constant, use c ≥ 0 (`zero_le_secondOrderDefect`), D ≥ 1, and √(aD + b) ≤ √((a + b)D). That gives C_in* = ½√(√3(π+2)) + (3π/8)√(√3/2 + √3/π) = 1.49210 + 1.40256 = **2.89466**.
  - So **C_in = 3** (or 29/10) is safe. **C_in = 2.8 or 2.85 would be false** under this proof route.
  - The inner statement is non-vacuous only for D > 4C_in² ≈ 33.5, i.e. n ≳ 1000. State this in the docstring.
- **Containment.** "closedBall ⊆ convexHull" needs a separation argument. Mathlib's `geometric_hahn_banach_point_closed` on the compact `convexHull` works cleanly; the edge half-planes from `support_nonneg` work too, but are harder.

Implementation notes:
- `AddCircle.tsum_sq_fourierCoeffOn` exists, and its signature matches (checked in the pinned Mathlib).
- For ĝ′(n) = in·ĝ(n), use **`fourierCoeffOn_of_hasDeriv_right`**. It needs only continuity plus a *right* derivative on `Ioo`, so it avoids piecewise integration by parts. Define g̃′ as the right-continuous step derivative: the arc that starts at θ.
- **Size.** The blueprint's 350–450 lines is optimistic. I expect 600–900 lines because of the Fourier/MemLp plumbing. This is a schedule risk, not a correctness issue.

## Track 1B — Global rigidity and sharp hull edge (PASS)

**(a) Sagitta ✅**
- **Distance to z\*.** The parallelogram law gives ‖x − mᵢ‖² ≤ D² − L²/4, so ‖x − z\*‖ ≤ D and z\* ∈ `diamHull A`. This uses `Defs.diamHull`: ∀x ∈ A, dist ≤ Metric.diam A.
- **Orientation.** `support_nonneg` gives 0 ≤ det2(e, q − vᵢ) with det2 u v = u₀v₁ − u₁v₀, so the polygon runs counter-clockwise.
  - n_out = (e₁, −e₀) then satisfies ⟨q − mᵢ, n_out⟩ = −det2(e, q − mᵢ) ≤ 0.
  - Here det2(e, q − mᵢ) = det2(e, q − vᵢ), because mᵢ − vᵢ is parallel to e.
- **Saturation.** dist(z\*, q) ≥ s for every q. `isUnitSaturated_of_isMinimiser_of_h_lt_top (hn : 3 ≤ n) (hh : h n < ⊤)` gives some q at distance < 1, so s < 1.
- **Final step.** Since D ≥ 1: s < 1 ⇔ D² − L²/4 > (D − 1)² ⇔ L < 2√(2D − 1).
- **Edge cases.**
  - L ≤ D always holds (both endpoints lie in A), so the radicand is ≥ 3D²/4.
  - At n = 3, D = 1 and the claim is just L ≤ 1 < 2.

**(b) Hopf–Pannwitz ✅**
- **Step 1 (farthest point is extreme).** The convex-combination argument is correct.
- **Step 2 (signature).** `diam_chords_alternate_of_disjoint` concludes (b < a ∧ a < c) ∨ (c < a ∧ a < b), with a = step(i₁, j₁), b = step(i₁, i₂), c = step(i₁, j₂).
- **Step 2 (the argument).** With (i₁, j₁, i₂, j₂) = (u, φu, v, φv), suppose v ≠ φu and u ≠ φv. Minimality gives a < b. Also step(v, φv) < step(v, u) = m − b, so c = b + step(v, φv) < m. Hence a < b < c, which contradicts both disjuncts.
- **Distinctness.** All 6 distinctness hypotheses follow from the strict chain and the injectivity of step. In particular, m = 3 is ruled out automatically, and stars or shared endpoints need no special case.
- **Bijection.** `CyclicPoly` has `v_inj` and `v_surj`, so m = |extremePts A|.
- **Bound by π·D.** |ext| ≤ πD follows from edges ≥ 1 and `polyPerim_le_pi_mul_diam`.
- **Collinear sets** are excluded by `not_collinear_of_isMinimiser_three`.

**(c) Bilateral nullity and the Maxwell bound ✅**
- `collective_linear_release_h_eq_top` takes `v : Plane → Plane`, `hnonconst : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q`, weak `0 ≤ ⟪…⟫` on unit pairs, and `⟪…⟫ < 0 ∨ v p = v q` on `dist = Metric.diam A`. This matches the blueprint's description.
- On ker Ψ_cable, both the inner product and det2 against p_e − q_e ≠ 0 vanish, so v_p = v_q, and `Or.inr` applies. Under h n < ⊤ the field must be constant, so dim ker Ψ_cable = 2. Then rank–nullity gives both bounds.
- **No factor-of-2 problem:**
  - `incidentUnitEdges A A` and `diamEdges` are images into `Sym2` of the filtered A ×ˢ A, so (p, q) and (q, p) collapse.
  - Each constraint is symmetric in (p, q), so any `Quot.out` representative works.
  - At n = 3 (D = 1) unit edges and diameter edges coincide. The rows are then duplicated, which is harmless for rank–nullity.
- **Notes:**
  - Extend `v : A → Plane` to `Plane → Plane` by `dite`.
  - State `h n < ⊤` and `IsMinimiser` explicitly in both theorem names and signatures. The cross-check against archived C16/C15 counts holds, e.g. 697: 1394 ≤ 1697 + 108 + 2.

## Track 1C — Complete curved-hex refutation (PASS WITH FIXES)

**Checker logic (audited in Carbon's `bench_d3_decide.lean`) ✅**
- **Ordering.** `checkXSorted` uses strict lexicographic order, which gives Nodup and lets `card = n` follow.
- **Separation.** `checkSepFrom` stops at the first q with p.x + Q ≤ q.x. This is sound because x is non-decreasing along a lexicographically sorted list, and every skipped pair has d² ≥ (Δx)² ≥ Q².
- **Hull membership.** `checkTriMatch` checks five things:
  - rows aligned to `pts` (p = r.p);
  - `vb` and `vc` are in `hull`;
  - Δ = detZ v0 vb vc > 0;
  - w₀ = detZ p vb vc ≥ 0, w_b = detZ v0 p vc ≥ 0, w_c = detZ v0 vb p ≥ 0;
  - v0 ∈ hull, checked separately.

  These are exactly the barycentric weights: w₀ + w_b + w_c = Δ and Δp = w₀v0 + w_b·vb + w_c·vc. Degenerate rows (p = vb or p = v0) are valid.
- **Diameter transfer.** The transfer is exactly Mathlib's `convexHull_diam`. The hull list does **not** need to be a subset of the points (it is anyway: 29/29 and 33/33).
- **Trig bound.** `Real.sin_lt` and `Real.pi_lt_d4 : π < 3.1416` both exist.
- **Benchmark.** I compiled a private copy of the benchmark:
  - **exit 0**, 5.85 s wall / 3.8 s user;
  - `#print axioms` gives **[propext]** for both;
  - 0 uses of `native_decide` or `set_option`.

**Witness numbers (my exact integer checks)**

| Witness | min d² | max d² | D | 6k/3.1416 | 1/sin(π/6k) | Zero-Taylor shortcut |
|---|---|---|---|---|---|---|
| k = 7, Q = 500, in the benchmark | 250,258 ≥ 500² | 44,299,033 | 13.311504 | 13.368984 | 13.381490 | ✅ |
| k = 6, **Q = 1000 / eps = 1.002, in the benchmark** | 1,002,116 | 131,566,660 | **11.470251** | 11.459129 | 11.473713 | **❌** (needs a Taylor sin bound) |
| k = 6, **Q = 2000 / eps = 1.001** (blueprint; rebuilt from the C10 archive `hop_b0_5`, centroid-centred, round-half-even) | 4,004,730 | 525,210,145 | **11.458732** | 11.459129 | 11.473713 | ✅ (margin 3.97e-4) |

- **Fix F1C-1.**
  - The "3.00 s, zero-Taylor" claim for k = 6 was benchmarked on the *Q = 1000* witness, which fails the shortcut.
  - Use the Q = 2000 witness and re-benchmark it.
  - The hull-pair constant must satisfy D2b < (72000/3.1416)² = **525,246,559.49**, e.g. 525,240,000.
  - For extra margin, eps = 1.0006 gives D = 11.454122.
- **Fix F1C-2.**
  - The benchmark is a plain file with no `module` header and no imports.
  - Re-benchmark inside the real `module` file with `public import` Mathlib and the `public section` conventions, because unfolding non-exposed definitions under `decide` can behave differently there.
  - Keep the data definitions in the same module as the `decide` proofs.
- **Provenance note.** The k = 7 witness comes from a **new** SLTP run at the exposed integer n = 169, seed 6. This does not affect validity, since the integer data certifies itself, but record it for I4/I5 hygiene.
- **Bridging obligations** (about 260–320 lines is plausible):
  - soundness of each Bool checker;
  - the sortedness invariant;
  - the integer→ℝ scaling map is injective;
  - `minDiam_le_of_mem`;
  - the k ≥ 8 cases are already covered by `minDiam_curvedHex_lt_of_eight_le`.

## Track 2 — Spec v1 (PASS WITH FIXES — **not seal-ready**)

**Pre-flight facts reproduced ✅**
- 217 `a2_reul3_1`: 473 struts + 26 cables = **499** active at every tolerance from 1e-9 to 1e-6, against 2n − 3 = 431.
- 697 `a2_disk_02`: 1697 + 54 = **1751** active at 1e-8; 1701 + 54 = **1755** at 1e-7; against 2n − 3 = 1391.
- 217_t0.001: 482 active, with clean gaps ≥ 5.6e-4.

### Blockers (resolve in v2 before writing or sealing the script)

- **T2-B1 — The 217 near-active struts are rattler contacts.**
  - In 217_t0.005, **all three** near-active pairs touch rattlers: (130,143), (131,159), (144,186), with rattlers 130, 131 and 186.
  - I checked this with my own maximum-support-stress core and with the sealed C19 `run_stage1_v4` at both 1e-9 and 1e-7: |S₁| = 208, and the rattlers are {126, 130, 131, 186, 188, 190, 195, 196, 197}.
  - Consequences:
    - (i) The C19 B2.2 failure at 217_t0.005 was a *rattler-placement* artifact.
    - (ii) H7's claim that the float64 horizon matches "217's residual 6e-7 gaps" is unsupported: these gaps belong to free rattlers.
    - (iii) Spec v1 keeps rattlers fixed and gates *all* C(n,2) pairs on zero gaps in (1e-45, 1e-6), so this start will fail spuriously.
  - **Fix:**
    - Apply the gauge's rigid motion to the rattlers too.
    - Specify a deterministic re-placement of the rattlers (for example, maximise each rattler's minimum clearance).
    - Apply the gap gate to core–core pairs; for rattler pairs, require only strict feasibility.
    - Replace the undefined "strict-margin centering step".
- **T2-B2 — The absolute 1e-6 gap gate cannot classify a genuine small gap.**
  - If 697's four **core–core** struts at 4.44e-8 (confirmed in S₁) are genuinely inactive at 100 digits, every start fails the gate and lands in `hp_polish_failed_target [U]`. That outcome (which would refute H7) cannot be expressed.
  - **Fix:** use a resolution-based gate at dps = 100:
    - active ⇔ gap < 1e-60;
    - inactive ⇔ gap > 1e-30;
    - fail only on the ambiguous band (1e-60, 1e-30).
  - Report the full gap spectrum, and pre-register the mapping to H7: gaps close → supports H7; a stable positive gap → refutes H7 for 697; 217 → not applicable.
- **T2-B3 — The qualification omits the stress-sign check.**
  - §3's qualification lists only `max_active_err`, `stress_inf_res_hp` and gaps. It omits **`min_omega_supp > 0`** (from §2.1), the sign convention, the normalisation, and the Motzkin check the dispatch asked about. Without the sign check, a negative "stress" could qualify.
  - **Fix:** in §3, require ω ≥ 0 on all active edges, Σ_cables ω = 1, a strictly positive support, residual < 1e-50, plus the Motzkin LP. Use the C19 `certify_kkt_c19` sign convention, cited verbatim.
- **T2-B4 — The candidate set and selection are ambiguous.**
  - The tolerance variants (1e-9 and 1e-6) are given for 217_t0.005 and 697_t0 but **not** for 697_t1e-05.
  - It is undefined how these variants enter "start index 0 < 1".
  - **Fix:** enumerate the candidates with indices, for example:
    - 217: c0 = t0.005 @ 1e-9, c1 = t0.005 @ 1e-6, c2 = t0.001 @ 1e-9;
    - 697: c0 = t0 @ 1e-9, c1 = t0 @ 1e-6, c2 = t1e-05 @ 1e-9, c3 = t1e-05 @ 1e-6;

    then select by maximum c, breaking ties by the lowest index.
- **T2-B5 — The polish algorithm has holes.**
  - Case 1 requires ‖F‖ < 1e-65 and Case 2 requires a stall ≫ 1e-40, so **[1e-65, 1e-40] belongs to neither**.
  - Case 2's drop rule ("F_e > 0 … *or* test the clean 1e-9 subset") is a free choice.
  - A least-squares minimum of an inconsistent system can leave struts at F_e < 0, which is infeasible.
  - The Case-1 "projected steepest-descent/SQP step on D along the tangent cone" has no direction rule, step rule or termination rule. Yet it is the step that actually decides [U] #8.
  - **Fix:** specify a deterministic primal-dual active-set Newton/SQP at 100 digits:
    - add pairs that become violated;
    - drop the most negative multiplier;
    - cap the iterations;
    - terminate at a KKT point with complementarity.

    Alternatively, declare the sealed script authoritative for the algorithm, as in C19 R1, while keeping every *decision threshold* in the spec.
- **T2-B6 — Stage 2/3 inputs are underspecified.**
  - It is not said which box (1.0 or 10.0) drives the classification. Disagreement, or a box-10 `solver_unknown` (seen at 697 in C19 B2.2 and at 1057 in B3), would push the result into outcome 6.
  - `E+_raw` versus `E+_robust`, τ_σ, and the meaning of `robust_min` at box 1.0 are not specified.
  - The rank threshold is "spectral gap cleanly", with no number.
  - The float64-versus-mpmath choice for the LPs and the SVD is not stated.
  - **Fix:**
    - Box 1.0 decides and box 10.0 is descriptive only.
    - Use the raw E⁺ at τ_σ = 1e-12, since there are no spurious float edges at hp.
    - SVD rank: σ > 1e-30·σ_max, with a required gap of ≥ 1e10.
    - Cite C19 `run_f3_second_order_audit` as the κ\* definition.
- **T2-B7 — Epistemic tags overclaim.**
  - Outcomes 3 and 4 are tagged [V], but they rest on:
    - float64 LP/SVD run on hp coordinates;
    - the numerical consistency of an **over-determined** (hyperstatic) system. ‖F‖ < 1e-65 does not prove that an exact solution exists, and interval methods cannot certify redundant equalities.
  - κ\* ≤ 1e-12 is a float threshold, not a proof of rigidity.
  - **Fix:**
    - Tag outcomes 3 and 4 (and the κ\* part of 5) as **[E-hp]**.
    - Keep **[V]** only for statements checked exactly: the release certificate in outcome 2, and the strict-decrease ladder in outcome 5. Both are checked in exact rationals on the dyadic hp configuration.

### Further items (non-blocking, fix in v2)

- **Post-hoc disclosure.** Outcome 5 drops C19's |Δρ²/ρ²| ≥ 1e-8 requirement. That is exactly the criterion that blocked 217 in C19 B2.1 (−2.53e-9). Disclose it as a post-hoc re-spec (I4.b).
- **Pre-seal runs.** Prohibit running the hp script on 217 or 697 before the seal, or disclose every run with logs. Develop the script on a non-target configuration such as 127 `hop_b0_5`. The classification is deterministic, so pre-seal runs would allow tuning toward a target class.
- **Wording.** "Exact Stage-1 core" is a misnomer: Stage 1 is an LP. "Full-n exact release certified in 100-digit arithmetic" is self-contradictory; make it exact rational, i.e. C19 `certify_linear_witness_exact` on the dyadic hp configuration.
- **Seal.** The seal commit must contain spec v2 and the script, as in C19 I4.a. Persistence (§4) is otherwise fine.

---

## Reproduction (read-only)

| Check | What I ran |
|---|---|
| Benchmark | `lake env lean` on a private copy of Carbon's `bench_d3_decide.lean`, plus `#print axioms`: exit 0, [propext] |
| `parse_bench.py` | Benchmark witnesses: exact all-pairs, hull versus true hull, bound tests |
| `w127.py` | Rebuilds the k = 6 witness from `cycle10_n127_crossover.json` (`top_distinct_certified[0]`) at Q = 2000 / 1000 |
| `core_members.py`, `core697.py` | Track 2 cores and rattler membership of the near-active pairs: own LP (217 only; it returned no solution on 697) and the sealed C19 `run_stage1_v4` (both targets) |
