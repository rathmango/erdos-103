# Cycle 24 Phase 1 v3 delta re-audit

**Part B — NEEDS SPEC V4.** V3 closes the geometric-jamming overclaim. The revised shell rules contain two exact counting errors, and Gate 24B still has a screening gap and a witness-binding mismatch. The prescribed endpoint serializer also fails to produce the advertised scalar format. These are pre-seal defects.

Reviewed only the Part B specification delta **cbe310d..2b45fe8**. Source and independent arithmetic checks below are **[V]** as of **2026-12-02 16:13 UTC**. Runtime behavior of the future script remains **[U]**. The worktree stayed clean. No held-out data was accessed, no target point sets were generated or optimized, and no sub-workers were started. Shell checks count scalar integer representations.

## V4-B1 — Exact cold shell and smoke fixture

The v2 factor-of-four error is fixed. The cold 1483 cutoff is q=403 and the uncompressed shell has D²=1612. However, §3.3 incorrectly says the remainder is 6 mod 12 and demands a size-six orbit first. Exact counts give **1459 points below q=403 and 24 on it**, so the remainder is **24 ≡ 0 mod 12**. The wedge representatives (19,2) and (14,9) are strictly interior and both have 12-point orbits. There is no size-six orbit on this shell. Include both 12-orbits under the generic C22 rule.

The §1.2 assertion for the 151-point smoke fixture is also wrong. There are **139 points below q=39 and 12 on it** from representative (5,2). The first reachable shell for 151 is **q=39**. There are already 151 points below q=43, and the full q=43 shell takes the count to 163. The independent counter used 4q=(2a+b)²+3b² with an exact integer square and parity test.

The six shared starts crossed with two restrictions plus four separate symmetry-breaking runs give the intended 16 IDs. Preserve one generated array per paired start, including normalization and ordering, and log equality at both dispatches. Keep paired comparisons distinct from pooled record comparisons.

## V4-B2 — Gate 24B loses eligible candidates and can attribute a lead to another witness

**Screening.** Let ε=10⁻⁵ and δ=10⁻⁷. A runner with Q40 score 1−ε−δ is excluded against a leader scoring 1. If the leader loses δ and the runner gains δ at Q85, both pass retention and the runner is now ε−δ behind. The v3 screen can therefore omit a true Q85 near-best D₆ candidate, invalidating a universal near-best mobility claim across the matrix. This exact Fraction example is independent of interval straddles. Upgrade all D₆ candidates, or screen using c40_hi ≥ max_lo(S_d6_40)−ε−2δ. The extra 2δ accounts for both witnesses' allowed movement. The original ε screen is wide enough to retain a maximum since ε>2δ, and only fails to preserve all near-best members. Apply the widened screen to the unconstrained arm as well if retaining its claim about close runners-up.

**Joint lead.** Gate 24B.2 proves that the D₆ maximum leads or ties within ε and that *some* D₆ witness within ε of that maximum has full labelled coverage. Those can be two different Q85 configurations. Even with point intervals, U=1, D=1−ε and a fully covered witness scoring 1−2ε trigger the branch. The covered witness is outside the lead margin against U. Either require the same covered witness's c85_lo ≥ unc_max_hi−ε, with directed straddle handling, or label the outcome as the conjunction of a family record comparison and a separate near-best structural observation. If the witness-specific lead is adopted, make branch 4's absence-of-full-coverage test explicit rather than deriving it from branch 2 failing.

**Failure sets.** Define required upgrade IDs before certification. Gate 24B.1 checks failures inside sets described as “certified,” which can erase failures and leave a maximum undefined. Require successful matching certificates for all planned upgrades before constructing the maxima. In 24A, line 128 upgrades controls conditionally while §4 requires all four Q85 control values. Upgrade the four controls unconditionally and use the same base interval in the upgrade rule and gate. Keep Step-7 failure separate from Step-6 certification, and route required missing mobility outcomes explicitly.

## V4-B3 — The exact endpoint serialization recipe does not execute as specified

In the pinned workspace mpmath 1.3.0, c_iv.a and .b are interval objects. mp.nstr(endpoint,45,rounding='d'/'u') emits a bracketed interval at context precision, not a directed 45-digit scalar. Converting to an mpf first and passing rounding raises **TypeError**. Both behaviors were reproduced on ±√2. Extract the exact binary endpoint into a rational and serialize that exact value, or serialize it with Decimal ROUND_FLOOR / ROUND_CEILING at 45 significant digits. The latter was independently checked on both signs by parsing the strings as Fractions and checking enclosure. Keep the exact endpoints for gate arithmetic and explicit three-way results. The defect is in serialization. The enclosure formulas and mathematical retention bound remain sound.

## V4-B4 — Definitions removed in the rewrite must remain part of the seal

Restore or normatively incorporate the v2 definitions the v3 text still needs. In §2.3 this includes the squared strut/cable residual F, the M_pinv refinement update, and the construction/scaling of M_hat, U_hat and V_hat and of λ_lo, u_hi, v_hi and e_hi. Line 100 gives the final singular-value formula but leaves its inputs underdefined. In §3.4 restore R₀=√(√3 n/(2π)), R_core=R₀−√3, largest eligible M in the s1 hexagon, the soft-core objective and the center_uv30 coordinate conversion. Specify that both the SLTP and the L-BFGS-B polish in d6_opt stay in the symmetry lift, including a generator-domain rule that preserves orbit cardinality. A named algorithm and a commit-pinned reference are sufficient when they fix the same choices.

## Checks that pass

- **V3-B1.** The near-activity residual and positive-stress result are explicitly labelled-matrix statements. Full coverage is no longer called jamming or zero mobility. The earlier mobile rectangle remains consistent with these revised labels.
- **V3-B2, partial.** 24A's primary improvement and mobility predicates now refer to the same Q85 witness. The retention bound and max-interval construction are valid. The 24C relative cable-count inequality is the exact square of d ≥ (1−10⁻⁷)D. Its thresholds and deterministic reporting tie rule are coherent.
- **Other notes.** The pre-open allowlist, pre-cast modular reduction, heuristic cap handling, nonlinear pocket acceptance and fixed-scale equal-diameter test address the earlier notes. For Step 7, integer radical floors work. For a scale S=2⁴⁰, use floor(sqrt(Δ S²)) for the plus root and ceil(sqrt(Δ S²)) before subtracting for the minus root. Make the first violating strut root, no-limit case and cable root explicit, then keep the final Fraction check. Select and rank candidate directions by certified displacement if candidates have different norm.

Correct the four items before sealing. Add the two shell cases, retention-band crossing, mixed-witness lead, failed-upgrade and signed endpoint cases to the planted smoke suite. No finding here requires any change to Part A.
