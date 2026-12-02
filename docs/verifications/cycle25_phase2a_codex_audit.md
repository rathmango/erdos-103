# Cycle 25 Phase 2A Independent Audit (Codex `gpt-6.2-sol xhigh`)

**Overall Pre-Execution Verdict:**
- **Part A (Lean 4 Formalization — Tracks 25-1A, 25-1B, 25-1C):** **PASS** (audited at `93706d72cf5ce72beb039ab26219ccfafe5de796`; carried forward with 0-line diff at `6065a0ebb666f8b9c790515322c073269f60295b`).
- **Part B (Track 25-2 Pre-Execution Script Audit):** **READY TO EXECUTE** (delta re-audit at `6065a0ebb666f8b9c790515322c073269f60295b`, resolving all 5 blockers and 5 alignment items from the initial `93706d7` review).

---

## Stage 1 — Initial Audit (`93706d72cf5ce72beb039ab26219ccfafe5de796`)

**Verdict:** Part A — **PASS**. Part B — **NEEDS FIXES**.

Audited `research/cycle25` at `93706d72cf5ce72beb039ab26219ccfafe5de796`. The worktree was clean before and after verification. The Track 25-2 sealed run was outside the audit. No holdout contents were accessed.

### Part A — Lean 4

- [V] The diff from `4f9cb68` preserves all 46 frozen modules and `Solution.lean`. It adds three modules and appends exactly their three public imports to `Erdos103.lean`. `lake build Erdos103 Solution` exited 0 with 7,597 jobs and zero warnings or errors. Direct `lake env lean` checks on the three new modules also exited 0 without diagnostics.
- [V] A temporary Lean probe checked all 23 theorem types against the independently restated locked blueprint by definitional equality and all four definition bodies by `rfl`. All 27 declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The comment-stripped scan found none of the forbidden proof or code tokens.
- [V] The bulk proof uses the `5/8` cosine threshold, covers exterior rectangle and vertex-ball cases through nearest-point projection, handles coincident degree-six centers explicitly, and preserves the strict upper edge bound with the `+1` constant (`BulkCrystallinityAndDefectScaling.lean:1183, 1854, 2595, 2806`). The antipodal proof derives three distinct sites, moves away from active struts, and uses the squared diameter slack with a positive step. The frontier argument obtains a supporting vector after deriving noncollinearity (`AntipodalReleaseAndArchObstructions.lean:251, 293, 319, 545`). The symmetry proof transfers central symmetry to the extreme points, integrates the odd support term to recover the center, and counts six-element orbits after erasing the origin (`ChiralWidthAndSymmetryObstruction.lean:505, 592`).

### Part B — Initial Pre-Execution Findings (All Resolved at `6065a0e`)

1. **Weyl–Farkas interval squaring (`B1`):** Self-multiplying zero-crossing intervals (`diff_iv * diff_iv`, `rv * rv`) could produce negative lower endpoints and raise `ComplexResult` in `mp.iv.sqrt`.
2. **Shared oracle gate Step-7 predicate (`B2`):** `_is_oracle85_ok` omitted the inherited Cycle 24 v6 Step-7 status rule (`ok` for nonempty `R`, `skipped_empty_R` for empty `R`) across Gates 25A-Diag, 25A-Buckle, and 25C (while preserving raw `oracle85_valid` start-frame selection per Spec v3 line 64).
3. **Gate 25A-Buckle missing planned/qualifying kicked upgrades (`B3`):** Required persisting `planned_upgrade_ids` and independently requiring a valid certificate for every qualifying/planned upgrade and all 4 controls before interval comparisons.
4. **Terminal LP failure accounting (`B4`):** `any_norm_lp_failure` included failures outside the terminal fields of the four named records `(probe_norm_pre, probe_norm_post, peel_post, peel_pre)` specified in Spec v3 line 59.
5. **Arm 25C failed-family label & quotient (`B5`):** Required conditioning `quotient_lb` (`None` on `clauses_failed`) and `[V]` tag strictly on `all_6_clauses_ok`.
6. **Five alignment items (`A`–`E`):** (A) Step 3 strict 1-pass zero-drop confirmation; (B) strict `< 10^-70` core activity check; (C) `top2_2e3` marks `skipped_no_candidates` when `< 2` candidates exist; (D) `c24_ref` reads `winner_c40_lo_str`; (E) invalid-start records populate safe nullable defaults so collectors preserve invalid rows without crashing.

---

## Stage 2 — Part B Delta Re-Audit (`6065a0ebb666f8b9c790515322c073269f60295b`)

**Verdict:** **Part B: READY TO EXECUTE**

[V] Scope as of 2026-12-02 22:03 UTC. HEAD on `research/cycle25` was `6065a0ebb666f8b9c790515322c073269f60295b`. The delta from `93706d72cf5ce72beb039ab26219ccfafe5de796` changes only `experiments/audit_c25_postgn_chiral_pockets.py` (+255/−60). There are zero Lean, spec, or result changes. The staged diff and the script's worktree diff are empty. Part A's prior PASS carries forward.

### Prior Blockers Verified

| Item | Independent evidence |
| --- | --- |
| B1 | Both interval norms use true interval squaring. The 130-digit unit-square fixture and exact 3-by-4 rectangular equilibrium returned `ok` with positive certified margins. Lines 2004 and 2084. |
| B2 | The gate helper enforces `skipped_empty_R` for zero outside-core sites and `ok` for a positive count. Invalid Step-7 rows yielded Branch 1 in Gates 25A-Diag, 25A-Buckle, and 25C. Start-frame selection uses the raw Q85 helper. Lines 4202–4232 and 5277–5285. |
| B3 | The gate independently unions qualifying kicked slots, supplied planned IDs, and all four controls. Tests verified Branch 1 for a missing upgrade at the exact inclusive threshold, a missing zero-rattler upgrade below that threshold, an explicitly planned but absent upgrade, each missing control, and an upgrade with failed Step 7. A valid kick just below the threshold with a positive rattler count did not require upgrading. The driver passes and persists the planned IDs. Lines 4347–4391, 5409, 5598–5600, and 5668. |
| B4 | Only the terminal failure fields in the four attempted records feed `any_norm_lp_failure`. The mocked first-try failure with a successful retry left that flag false and set `extra_stage_lp_failure` true. Both branch outputs carry the separate telemetry. Lines 2388–2398, 2482, and 3108. |
| B5 | The original seven-site counterexample returned `clauses_failed`, null `quotient_lb`, an exploratory tag, and the diagnostic raw quotient. Early exits also return null certified bounds and exploratory tags. Gate 25C safely handled the null and still required all six clauses for verification. Lines 3803–3816, 3861–3874, 3941–3954, 4020–4021, 4064–4073, and 4622–4631. |

### Prior Alignment Items Verified

- [V] **A.** Step 3 allows one pass and requires zero drops. An injected one-drop response made exactly one confirmation call and returned Branch Ia. Lines 2731–2744.
- [V] **B.** Both squared-activity checks reject equality at `10^-70` by exact integer comparison. Lines 3027–3040.
- [V] **C.** `top2_2e3` logs `skipped_no_candidates` with fewer than two candidates. Line 5321.
- [V] **D.** Both Cycle 24 reference fields read `winner_c40_lo_str`. Lines 5633–5636.
- [V] **E.** Both nonfinite and coincident synthetic starts reached the worker's non-eligible return and serialized with `allow_nan=False`. Collector code retains invalid rows and handles nullable diagnostics. Lines 755–797, 5189–5199, 5373–5385, and 5480–5499.

[V] The requested `-W error -u ... --smoke-test` command exited 0 with all five groups passing. A second invocation and the independent in-memory probes ran with an external Python guard that recorded zero experiment-data opens, result-path stat attempts, write opens, or mutation events. No sealed execution or holdout access occurred. No repository files were written.
