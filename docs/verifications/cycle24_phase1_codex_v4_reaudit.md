# Cycle 24 Phase 1 v4 delta re-audit

**Part B — NEEDS SPEC V5.** V4 fixes the shell counts and the Gate 24B witness and screening logic. Two of the requested fixes remain unexecutable as written. The named interval endpoint attributes do not exist in the workspace mpmath, and the restored certified-rank and constrained-polish recipes use unsupported or inexact numerical operations.

Scope is strictly the four delta items in the specification at **1ae59fe** on **research/cycle24**, relative to **2b45fe8**. **[V]** marks source review and independent workspace arithmetic or API checks as of **2026-12-02 16:22 UTC**. Script and future smoke outcomes remain **[U]**. No repository edits, holdout access, target point-array generation, target runs or sub-workers.

## V4-B1 — Shell and pairing logic resolved

Independent scalar counts confirm **139+12 at q=39** and **1459+24 at q=403**. The latter shell has two 12-orbits with representatives (19,2) and (14,9), and uncompressed D²=1612 [V]. The six shared starts, separate reporting and matching array hashes resolve the paired-design problem. Hash the arrays actually presented to each optimizer after initialization. Clarify that the 1483 smoke item calls a scalar counting helper only. Section 1.2 otherwise limits synthetic point-array fixtures to its four non-target sizes, while its named build_d6_origin_cut(1483) call can be read as generating a target array.

## V4-B2 — Gate logic resolved

All seven D₆ candidates are covered. With retention radius δ, any Q85 ε-near-best unconstrained witness obeys c40_hi≥max_lo(S_uncon_40)−ε−2δ, since converting the witness and its comparator costs at most δ each. The independent Fraction check covers the v3 crossing example and boundary cases [V]. Gate 24B.2 now requires one witness to support both lead inequalities and full labelled coverage. The earlier mixed-witness example fails branch 2. Branch 4 explicitly requires a nonempty outside-core set and positive mobility from every confirmed near-best witness. Failed Step 6 and missing Step 7 are checked against planned IDs before maxima. The control upgrades are unconditional. Form U_24A after the baseline certificates and before candidate upgrades, and allow skipped_empty_R only for an empty R.

## V4-B3 — Directed mathematics passes, prescribed endpoint API fails

In mpmath **1.3.0**, neither endpoint._mpf_ nor interval._mpf_a / ._mpf_b at line 64 exists for these interval objects [V]. Use the actual binary pair interval._mpi_, mapping the first tuple to lo and the second to hi. Direct tuple-to-Fraction followed by directed Decimal conversion passed the signed ±√2 enclosure checks [V]. Do not insert a context-rounded scalar conversion. Also replace the literal iv.sqrt(rho_sq_frac) at line 145 with iv.sqrt(iv.mpf(num)/den). The literal call with Fraction raises NotImplementedError in this environment [V]. Put the working conversions in the normative smoke recipe.

## V4-B4 — Equations restored, exact implementation and D₆ solver conflict remain

The F residual, stress update, seed constants and integer radical floor rules are now specified. The signed root floors and final segment check are mathematically sound. Two pre-seal defects remain.

1. **Integer and outward arithmetic at lines 114–128.** np.rint(...).astype(object) boxes Python floats, not Python ints. In a checked 28-bit toy product, (2²⁸−1)² lost one unit before any integer cast [V]. Explicitly convert rounded entries to Python ints before forming T_int or doing limb operations. The stated iv.sqrt(Gram_integer / q²) also evaluates a Python float division first if followed literally. A checked Gram value q²+1 with q=2²⁸ then gives a false upper bound of 1 [V]. Enclose numerator and denominator before division for all Gram and Gershgorin quantities, and convert weights and other Fractions by directed numerator/denominator division. Require the existing adversarial smoke comparisons to exercise these exact conversion paths.
2. **D₆ solver domain at lines 79 and 84.** Lifted ambient trust constraints and the oblique Cartesian wedge constraint are coupled linear inequalities. The interior radial lower bound is nonlinear. They are not box bounds in the specified Cartesian generator variables. The LP requires a reduction of the radial constraint, and L-BFGS-B cannot enforce the coupled constraints as written. A local SciPy toy call with a linear inequality warned that L-BFGS-B cannot handle constraints and returned an infeasible minimizer [V]. Lock one implementable treatment before sealing. For example, limit the lifted ambient box to SLTP, justify when the radial bound is redundant, and specify box-compatible wedge coordinates for polish. If the entire written domain must be enforced, use a corresponding constrained solver and pin its rules. This choice affects the paired treatment.

No additional data or target execution is required to implement these repairs. After correction, exercise the actual serializer, rank path and D₆ domain on the planned smoke fixtures before co-seal.
