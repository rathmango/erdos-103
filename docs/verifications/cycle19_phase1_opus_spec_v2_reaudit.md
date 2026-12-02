# Cycle 19 Spec v2 Re-Audit (`cycle19-peak-cliff-jamming-u8-v2`)

- **Target:** `docs/specs/cycle19_peak_cliff_jamming_and_u8_spec.md` at `research/cycle19` @ `89c8ced` (sha256 `b77d34c4…c18619`, 146 lines). I also checked the append-only debate addendum.
- **Role:** read-only verifier. No repository file was modified.
- **Reference:** the Phase 1 audit (`docs/verifications/cycle19_phase1_opus_audit.md`), items B1–B3 and C1–C9.

## Verdict: READY TO SEAL, after one narrow one-line edit (R1). No further audit round is needed.

All three blockers and all nine clarifications are resolved in substance. The only remaining issue is some prose in the seed-generator descriptions that leaves the procedure open to more than one reading (R1). Close it before the seal commit with **either**:
- (a) one sentence stating that the sealed script `experiments/audit_c19_peak_cliff_jamming_u8.py`, committed together with this spec, is authoritative for all seed-generator and selection details; **or**
- (b) the specific fixes listed under R1.

## Item-by-Item Status

| Item | Status | Evidence in v2 |
|---|---|---|
| **B1** Part B prior outcomes; post-hoc re-specs | ✅ | §0.1 discloses the observed F1 (17/17, 9/9) and F3 (−2.5337e-9 at t = 1e-3 for n = 217; collision at t ≥ 1e-5 for n = 697) outcomes, and labels B1/B2.1 as pre-documented replications. Only B2.2 and B3 are unobserved. §0.2 labels the E⁺ slack floor (10⁻³) and the all-S₁, \|a\| ≤ 2 LP as post-hoc re-specs, each with its reason, and states that Cycle 18's verdicts stand. |
| **B2** Full seed enumeration and cardinality rules | ✅ mostly (see R1) | §3.1 lists 16 seeds per n, each with label, topology and parameters, and a per-run RNG `default_rng(190000 + 100n + seed_id)`. Tie-breaking `(key, atan2, x, y)`, the T2 ring/trim/pad rule, and the T3/T4 L-BFGS objective with β and rescaling are all given. |
| **B3** Equal budget / pooling | ✅ | §1.2: exactly 16 runs per N_confirm integer; the origin seeds are seeds 0 and 3; zero extra runs at n = 247. Part C origin runs are now only at the exposed {103, 127, 169, 217} and are never pooled into Gates A or C (§1.3, §5). |
| **C1** Seed-determined Gate A clause | ✅ | Gate A is split into A-H2-CliffBreak, then A-ShellPersist (with the mandatory no-T1 sensitivity and the ratio to Δ_{A₂}), then A-H3, then Inconclusive. The outcomes are mutually exclusive and exhaustive by evaluation order, and the interpretive wording is appropriate. |
| **C2** KKT definition | ✅ | §2.2 requires exact separation, `stress_inf_res ≤ 1e-10`, `motzkin_delta ≤ 1e-10` at active tolerance 1e-9, and LP status ok. |
| **C3** Runtime / non-truncation | ✅ | §2.6: max_iter 600, a 10 s limit per LP, an explicit non-stopping planning target, and `n_unknown_runs` accounting. |
| **C4** [U] #8 decision rule | ✅ (one detail under R1) | §4.3 pins the starting t values and polish parameters, and gives a 5-way classification that is exclusive and exhaustive. The "persists" condition requires \|Δρ²/ρ²\| ≥ 1e-8, κ* > 1e-7, and q ∈ [0.5, 2]·κ*(1 + 1/D²). |
| **C5** Read-once rule | ✅ | §0.3: no pilot runs, confirm_peeks = 1, and demotion to [E] on any re-run. |
| **C6** Collective vs Round-0 release | ✅ | §2.5 and Gate C report both sub-flags and `n_collective_certified_winners` separately. |
| **C7** Raw vs robust jamming | ✅ | §2.4: Gate C uses `jammed_robust`, and `jammed_raw` is reported alongside it. |
| **C8** Pair-2 orientation | ✅ | Noted in §1.1. |
| **C9** Persistence | ✅ | §2.7 persists `pts_init`, `pts_final` and exact witness payloads for every N_confirm run, every winner, every jammed run and every Part B run, plus a gzipped archive whose SHA-256 is recorded in the main JSON. |
| Debate addendum (N1-2, N2-1) | ✅ | Appended, not rewritten (I7.b): (3/500)·√n, "optimal for this method" wording, R₀ = 200,000, and a v2 superseding note. |

## R1 — Narrow Residual: Ambiguous Wording, One-Line Fix

1. **T2 trim:** "remove excess ring points with largest index *(or smallest nearest-neighbor gap, tie-break by angle)*" gives two alternative rules. Pick one.
2. **T3 vacancies:** "remove `k_vac` in `[0.35, 0.85] R_n`" does not say *which* points are removed. Specify, for example, `rng.choice` without replacement over the annulus points sorted by `(r², atan2, x, y)`.
3. **T4 wedges:** the wedge construction and the "clash-resolve" step are not defined (lattice center, wedge assignment, the deletion rule for pairs closer than 1).
4. **Seed 3:** the Reuleaux-3 radial function `r_reul3(θ)` (orientation and normalization) is not defined in the spec.
5. **B2.2 selection:** "select the best … configuration" should state the criterion, for example maximum exact c_n with ties broken by the smallest t_init.
6. **Seal list:** name the script to be sealed (`experiments/audit_c19_peak_cliff_jamming_u8.py`) in the spec's sealing/status line. The I4.a commit must contain spec v2 and that script before any `cycle19_*.json` is written.

Option (a) from the verdict resolves items 1–5 at once, provided the script exists and is committed in the same seal commit.

## Minor Wording Fix (non-blocking)

- Gate A-H2-CliffBreak's gloss, "breaks C16's `0.205–0.221` cliff ceiling", is inaccurate. C16's cliff winners were 0.2407 at 506 (0.2485 polished), **0.2897 at 697**, 0.2048 at 902 and 0.2214 at 1057. Rephrase as "exceeds the C16 cliff winners' level at comparable n". The 0.28 threshold on the three-cliff average (517, 704, 928) is still a meaningful bar, since C16-like values at those n average about 0.25.
