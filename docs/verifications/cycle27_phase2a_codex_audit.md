# Erdős #103 · Cycle 27 Independent Phase 2A Audit (Codex `gpt-6.2-sol xhigh`)

| Track | Final Verdict | Sealed Commit |
| :--- | :--- | :--- |
| **Part A · Track 27-1 Lean 4** | **`PASS [V]`** | `86f58e0` |
| **Part B · Track 27-2 Python** | **`READY TO EXECUTE [V]`** (Round 3) | `c8efcb8` |

**Audit Scope.** Strictly read-only independent verification on branch `research/cycle27` (2026-12-03 UTC) against the sealed Phase 1 blueprint ([cycle27_lean_blueprint.md](../specs/cycle27_lean_blueprint.md)) and Track 27-2 specification ([cycle27_stiemke_buckling_deconfounded_pockets_spec.md](../specs/cycle27_stiemke_buckling_deconfounded_pockets_spec.md), Spec v6 at `55cc300`). No repository files were modified by the verifier, the full sealed benchmark was not run during Phase 2A, and the sealed holdout archive was never read or statted.

---

## Part A · Track 27-1 Lean 4 Formalization — `PASS [V]` (`86f58e0`)

1. **Frozen Boundary Intact:** Base `179491f` contains 52 frozen Lean modules. The full diff through `86f58e0` (and unchanged through `c8efcb8`) adds strictly the four specified modules and four `public import` lines to `Erdos103.lean` (lines 55–58). Zero lines changed in any frozen module or `Solution.lean`.
2. **Isolated Clean Rebuild:** An isolated `lake build Erdos103 Solution` (copied into a clean temporary directory with cached build products removed for all four new modules, `Erdos103`, and `Solution`) succeeded with **0 errors and 0 warnings**.
3. **Axiom & Definitional-Equality Probes:**
   - Independent `#print axioms` probes across all **17** public theorems returned strictly `[propext, Classical.choice, Quot.sound]`.
   - A second independent Lean probe elaborated all **17** blueprint theorem signatures and **3** definition bodies (`20/20`) and verified exact definitional equality against the compiled modules (`RelativeCrystalQuotientAndPocketLocalization.lean`, `RotationalCrystallographicObstructions.lean`, `ConnellyPrestressAndBucklingEscape.lean`, `EvenHarmonicCapAndBarbierSobolev.lean`).
   - Zero `sorry`, `admit`, `native_decide`, custom `axiom`, machine-local paths, or orchestration identifiers exist in the new modules.

---

## Part B · Track 27-2 Python Pre-Execution Audit — `READY TO EXECUTE [V]` (`c8efcb8`)

### Round 1 Audit (`26abd15`) → 10 Findings Resolved at `383a4b4`
- **Verified baseline behaviors:** All five canonical input archive SHA-256 digests matched Spec v6 pins; symlink and canonical-path checks enforced before decode; no `threads=1` HiGHS option; `ST-1..ST-7` passed under SciPy `1.18.1` / mpmath `1.3.0` with `-W error` and **0** I/O attempts under `experiments/results/` verified by a pre-I/O interposer; `100`-digit `_mpi_` decoding, exact `Fraction` interval comparisons, and core Arm 27A/27B/27C mathematics matched Spec v6.
- **10 Round 1 blockers fixed at `383a4b4`:**
  1. Anchored `_HIGHS_CROSSOVER_REGEX` strictly to SciPy `1.18.1`'s exact single-option crossover warning message (with ST-7 regression verifying unrelated `OptimizeWarning` mentioning `run_crossover` still raises).
  2. Locked down public `open_tracked(rel_path: str) -> bytes` (removing injectable allowlist/root/smoke parameters; isolating symlink test mock privately) and enforced `guard_not_confirm` across all public coordinate, geometry, and gate entry points (keeping `_raw` helpers strictly private for already-guarded internal subset/intermediate peels).
  3. Restricted blocking-LP slack fallback strictly to primary equality infeasibility (`status == 2`), never solver limit/error (`status == 1`, verified by ST-3 mock).
  4. Added genuine `100`-digit iterative `rcond=1e-9` pseudoinverse equilibrium stress refinement (`Q = 2^{200}`) in `certify_weyl_rank_and_farkas_branch_ib`.
  5. Persisted all 400 support Fourier mode amplitudes (`mode_amplitudes_1_400`) in `compute_normal_arc_fourier` (verified in ST-4).
  6. Removed unregistered LP displacement/objective caps (`0.08`, `1.05`) in `_run_local_frozen_hull_min_sep_lp` and upgraded raw nonlinear qualification to exact dyadic-integer `_exact_raw_f64_d2_extrema_frac`.
  7. Replaced float64 KD-tree prefiltering in `compute_approx_relative_grain_quotient` with exact integer-centered conservative bit-shifted integer bucket filtering (verified under `(+10^{100}, -10^{100})` translation in ST-6).
  8. Totalized Gate 27A/27B/27C top-level checks against unhashable IDs, duplicate confirmed CIDs, and mismatched slot-to-base associations.
  9. Hardened `run_full_sealed` so incomplete/invalid Arm 27B/27C records never raise `IndexError`/`KeyError` before gate routing.
  10. Replaced `float("inf")` on empty GN cores with `None` and enforced `allow_nan=False` in both summary and coordinate JSON writers.

### Round 2 Audit (`383a4b4`) → 3 Remaining Blockers Resolved at `c8efcb8`
1. **Outward interval squaring on exact equilibrium (`certify_weyl_rank_and_farkas_branch_ib`):** Replaced `rv * rv` (which produces negative lower bounds when `0 ∈ rv`, crashing `mp.iv.sqrt`) with outward interval squaring `rv ** 2` (`lo >= 0` unconditionally), plus explicit `u_hi > 0 and v_hi > 0` guard and ST-3 exact-equilibrium regression on a 3-4-5 rectangle (`0 ∈ res_v`).
2. **Exact algebraic notch certification (`_certify_notch_candidate_exact`):** Replaced 100-digit `mpf` notch filtering (which could round exact boundary `det == 0` to `+7.14e-102 > 0`) with an exact pure-integer algebraic decision procedure over $\mathbb{Q}(\sqrt{3}, \sqrt{K})$ covering all three Spec v6 §4.1 predicates (strict CCW hull containment, non-self exclusion, retained diameter containment), with an explicit ST-5 exact hull-boundary rejection test.
3. **Nested gate totalization (`evaluate_gate_27a/27b/27c`):** Added `_in_str_set`, `_safe_finite_float`, strict string-before-`Fraction` guards, and nested `grains` / `grains.n_grains` integer validation so malformed nested fields route cleanly to Branch 3 without raising.

### Round 3 Final Sign-Off (`c8efcb8`) — `READY TO EXECUTE [V]`
- Independently verified all three Round 2 fixes at `c8efcb8`.
- Re-ran `ST-1` through `ST-7` (`-W error`) with **zero** `experiments/results/` I/O.
- Verified **`120 / 120`** `python -O` holdout-guard rejections across public entry points.
- Verified exact 3-4-5 equilibrium stress certification, rejection of the exact 6-point hull-boundary notch fixture, and **`429`** nested gate mutations producing **zero** uncaught exceptions.
- Cleared Track 27-2 for sealed benchmark execution at commit `c8efcb8`.
