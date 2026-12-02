# Cycle 16 Phase 2: Independent Verification Audit (Lean Tracks 1–2 and Sealed H5)

**Role:** Verifier. Read-only: no tracked file was modified.

**Scripts:** `<local-audit-dir>/c16_phase2_audit/`:
- `w1_winners.py`: exact oracle, KKT LPs, core ranks and finite-move ladder on the winners.
- `w2_gates.py`: gate recomputation, OLS sensitivity, special seeds.
- `rerun/`: a sandboxed full re-run of the sealed probe.

**as_of:** 2026-12-01 UTC.

**Independence:** L2. I wrote my own code; I had seen the proposer's spec and probe.

## Verdicts

- **Part A (Lean): PASS WITH NOTES** (cosmetic docstring and naming items, plus one scale caveat).
- **Part B (sealed H5): PASS WITH NOTES.**
  - Data, sealing and gate logic are reproduced exactly, including a bit-exact re-run of all 54 runs.
  - The verdict `decay_consistent_lower_bound_limited` is correctly computed, but must be framed asymmetrically (§B4).

---

## Part A: Lean 4

1. **Builds — PASS.**
   - `lake build Erdos103.HullDefectScaling` succeeds (7,301 jobs), as does `lake build Erdos103.LatticeSecondOrder` (7,303 jobs).
   - `lake build Erdos103 Solution` succeeds (7,327 jobs) with **0 warnings**.
   - Fresh `lake env lean` recompiles produce **no output**: `HullDefectScaling` in 13.0 s, `LatticeSecondOrder` in 10.5 s.
2. **Forbidden keywords — PASS.** I grepped both files for `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, `unsafe`, `opaque`, `maxHeartbeats`, `maxRecDepth` and `dbg_trace`. The only hits are the word "`sorry`-free" in the two module docstrings.
3. **Axioms — PASS.** `#print axioms` on **all 60** non-private declarations (35 in `HullDefectScaling` + 6 defs/structures; 11 theorems/lemmas + 8 defs in `LatticeSecondOrder`):
   - 55 use exactly `[propext, Classical.choice, Quot.sound]`;
   - `zParaBound` uses `[propext]`;
   - `zDet` and `zGcd` use none;
   - zero `sorryAx`, zero `ofReduceBool`.
4. **Frozen files — PASS.** `git diff --name-only research/cycle15` lists only:
   - `Erdos103.lean` (+2 `public import` lines);
   - the two new Lean files;
   - `docs/RESEARCH_PROTOCOL.md`, `docs/debates`, `docs/specs`, `docs/verifications`;
   - the `experiments` files.

   `Challenge.lean`, `Solution.lean`, `VoronoiPacking`, `BezdekFodor8`, `DefectBridge`, `Lattice`, `PlateauElimination` and every other frozen module are untouched.
5. **Statements, vacuity, constants — PASS WITH NOTES.**
   - **No hidden vacuity.**
     - `WidthPartition` comes with a constructor, `exists_widthPartition : Nonempty (WidthPartition P)`.
     - The headline bounds (`polyArea_le_reinhardt_even`, `polyArea_le_isodiametric_deficit`, `polyArea_isodiametric_cubic_deficit`) take only `P : CyclicPoly` and a diameter bound.
     - The minimiser results take `IsMinimiser` (non-empty by `exists_isMinimiser`).
   - **Constants are consistent** with my Phase 1 derivations:
     - `D ≤ 3·m²`;
     - `n ≤ 36·m⁴` (uses `n ≤ 4D²`, from `0.907 + 1.814 + 1 ≤ 4`);
     - `n ≤ 576·|E_D|⁴` (since `m ≤ 2|E_D|`);
     - the cubic `1/(48D)`;
     - `|S| ≤ (π/(2√3))·D² + 4000·D^{2/3}`;
     - `c(S) ≤ 4500·|S|^{−1/6}`.
   - **Phase 1 fixes — all implemented ✔:**
     - `not_collinear_of_isMinimiser_three` and `three_le_card_extremePts_of_not_collinear`;
     - `extremePts_coe_eq_extremePoints` (bridge to Mathlib);
     - the `m ≥ 5` DefectBridge upgrade, for both A₂ and general unit-separated lattices;
     - "zero `BoxBM`, zero 2D `volume` bridge" phrasing;
     - honest attribution (Hurwitz/Bonnesen–Fenchel; "to our knowledge"; "folklore-adjacent to Jarník/Andrews/Bárány");
     - the `UnifiedCaging` citation corrected.
   - **Pick.** `card_zTriangle_pick` states `2·|T ∩ ℤ²| = det + gcd(p) + gcd(q) + gcd(p − q) + 2`, which is exactly Pick. `card_convex_lattice_le_pick` gives `|S| ≤ polyArea/covol + ½Σgcd + 1`. The unimodular-coset plus parallelogram-involution route avoids bounding-box casework altogether, and is kernel-checked ✔.
   - **Notes:**
     1. **Stale docstring name.** The `HullDefectScaling` module docstring cites **`cyclicPoly_width_decomp`**, which does not exist. Other unresolved backticked names are local hypotheses, `CyclicPoly` fields or Mathlib lemmas, which is fine.
     2. **Misleading name.** `polyArea_le_reinhardt_even` holds for **all** `m`; "even" is confusing. Rename, or explain it in the docstring.
     3. **Scale caveat.** `not_lattice_minimiser_of_secondOrderDefect_ge` needs `n > (4500/δ)⁶`, which is about 1.3·10²⁶ for `δ = 0.2`. The docstring should say explicitly that it **cannot** be combined with H5-scale numerics (`n ≤ 1057`) to exclude lattice minimisers.
     4. **Comparator coverage.** The new theorems are not in `Challenge`/`Solution`.

---

## Part B: Sealed H5

### B1. Sealing integrity — PASS WITH NOTES

**What the deviations changed.** `git diff 5c500a4 b93cda9` touches only `probe_c16_h5_scaling.py` and the spec's deviation log:
- `run_sltp`: adds `time_limit: 10.0` and a `highs-ipm` fallback **only when `status == 1`**;
- `res3`: adds `time_limit: 20.0` and an IPM fallback on any failure (`res3` is diagnostic only).

**No change** to the targets, seed generator, master seed `2026120116`, band, `r_cap`, `r_min`, tolerances, `max_iter`, oracle, KKT criteria or thresholds ✔.

**Reproducibility.** A sandboxed re-run of the committed probe (362 s) reproduced **all 54 runs bit-exactly**: `pts`, `kkt`, `exact_oracle` and the gate evaluation, including the two formerly cycling `n = 1057` seeds ✔.

*Notes:*
- A wall-clock `time_limit` is a reproducibility hazard on a loaded or slower machine. IPM-fallback triggers are not logged per run; `n_lp_fail > 0` in 28 of 54 runs does not distinguish them.
- The sealed code would not have terminated on the two cycling seeds. Their recorded trajectories therefore exist only because of the post-seal fallback, as disclosed.

### B2. Winners independently re-verified — PASS

All five winners (`331 a2_disk_04`, `506 a2_disk_06`, `697 a2_disk_02`, `902 a2_disk_06`, `1057 a2_disk_04`):

- **Exact oracle.** Exact all-pair integer arithmetic over the dyadic coordinates matches the JSON's `D_ratio_exact` and `c_n_ratio_exact` exactly. All five are **strictly unit-separated** (`min d² − 1` from +5·10⁻¹⁷ to +4·10⁻²⁸).

  | `n` | `c_n` | Cliff gain over A₂ |
  |---:|---:|---:|
  | 331 | 0.330820 | 0.2264 |
  | 506 | 0.240725 | 0.1358 |
  | 697 | 0.289675 | 0.1894 |
  | 902 | 0.204763 | 0.1000 |
  | 1057 | 0.221397 | 0.1259 |

- **KKT.**
  - `res1` (normalised stress, own LP) is between 2·10⁻¹⁴ and 6·10⁻¹².
  - The Motzkin descent LP gives `δ* ∈ [−2.7·10⁻¹³, 0]`, i.e. no descent.
  - Strut and cable counts match the JSON exactly; the 1e−12…1e−7 ladder is stable up to ±2–4 struts.
- **Core ranks** (own max-support LP).
  - Reproduced to within ±1–8 core vertices (support-threshold sensitivity).
  - All-contacts cores are full rank, except 1057, where I get 2052/2053.
  - **Stressed-only deficits are confirmed:** 506 −9, 697 −2/−3, 902 −2, 1057 −9…−14; 331 none.
- **Rattlers.** Escape-LP counts (17 / 15 / 13 / 20 / 17) and exact-`Fraction` finite-move ladder counts — `≥ 1e−6`: 17/12/13/20/17; `≥ 1e−8`: 17/14/13/20/17 — **match the JSON exactly**.

### B3. Pre-registered summary and gates — PASS (recomputed exactly from the 54 raw runs)

**Validity** (`kkt_certified ∧ final_r < 1e−10`):

| `n` | Valid / total | Required |
|---:|---|---:|
| 331 | 8/8 | 6 |
| 506 | 6/8 | 6 (**at threshold**) |
| 697 | 10/10 | 8 |
| 902 | 9/12 | 9 (**at threshold**) |
| 1057 | 14/16 | 12 |

The `valid_converged` flags agree with the rule (0 mismatches).

**Other gate quantities:**
- `Δ_{16 vs 8} = 0.0`: the best `n = 1057` seed (`a2_disk_04`) is among the first 8.
- `β̂ = −0.33839`.
- Decay conditions: `c₉₀₂ ≤ 0.295`, `c₁₀₅₇ ≤ 0.285`, `c₁₀₅₇ ≤ c₃₃₁ − 0.04` and `β̂ ≤ −0.10` all hold.

**Verdict:** `decay_consistent_lower_bound_limited` ✔.

### B4. Special seeds and honest framing

- **`n = 1057 a2_disk_06` and `a2_reul3_07`** (the cycling guard): both converge after the fix (valid, KKT, `r_min` stop) to poor local optima, `c = +0.127` and `+0.013`. They do not affect the best value or the verdict.
- **`n = 902 a2_reul3_09`:** `c = +0.21783`, strictly separated, Motzkin OK, `final_r = 5·10⁻¹⁴`. It fails KKT only on `res1 = 1.9·10⁻¹⁰` (threshold 10⁻¹⁰), so it is correctly excluded from `c_best` under the sealed rule. It is nonetheless a valid **`[V]` lower-bound witness, `c₉₀₂ ≥ 0.21783`**: KKT status is irrelevant for lower bounds. Report it next to the certified best (0.20476). It does not change the verdict.

**Why "decay" must be read as lower-bound-limited only:**
1. **The optimizer is not saturated.** At `n = 331`, this run's best (0.3308) is **below the Cycle 15 certified witness (0.3471)**: best-of-8 underestimates `c₃₃₁` by at least 0.016 even at the smallest size.
2. **The effort check is weak.** `Δ₁₆ᵥₛ₈ = 0` tests only resampling from the same seed distribution with the same optimizer. All 54 runs stop on `r_min` after **≤ 288 iterations** (`max_iter` never binds), so effective effort is set by the trust-region collapse, not by the iteration schedule.
3. **The slope is steep and fragile.**
   - `β̂ = −0.34` is about twice the `−1/6` model, so `c_n·n^{1/6}` itself falls from 0.87 to 0.71.
   - The data are non-monotone (`c₅₀₆ = 0.241 < c₆₉₇ = 0.290`).
   - Leave-one-out `β̂ ∈ [−0.389, −0.229]`.
   - Substituting the Cycle 15 `c₃₃₁` gives `β̂ = −0.375`; using best-separated witnesses gives −0.314.
   - A decay faster than `n^{−1/6}` is more naturally explained by optimizer difficulty growing with `n`.

**Recommended framing:** "Across five uniform-depth A₂ cliffs, certified SLTP witnesses give `c_n ≥ 0.331 / 0.241 / 0.290 / 0.218` (non-KKT witness) `/ 0.221`. These sit +0.10 to +0.23 above pure A₂. The pre-registered verdict is `decay_consistent_lower_bound_limited`. These are lower bounds from a demonstrably unsaturated optimizer, so they **do not** show `c_n → 0`. The fitted slope (−0.34; leave-one-out −0.23 to −0.39) is steeper than `n^{−1/6}`, consistent with growing optimizer difficulty. The rigorous content is the `[V]` witnesses `c_n ≥` the values above; `H3`/`H5_flat` remain `[U]`."

## Remediations

1. **Lean docstrings and names:**
   - remove or replace `cyclicPoly_width_decomp`;
   - rename or document `polyArea_le_reinhardt_even`;
   - add the astronomical-threshold caveat to `not_lattice_minimiser_of_secondOrderDefect_ge`;
   - optionally add Challenge/Solution entries.
2. **H5 reporting:**
   - report the best strictly-separated witness alongside the KKT-certified best (`902`: 0.21783);
   - report the leave-one-out range of `β̂`;
   - state the non-saturation evidence (`331`: 0.3308 against the Cycle 15 value of 0.3471) and the fact that `max_iter` never binds.
3. **Probe engineering (future cycles):** log IPM-fallback triggers per run, and prefer iteration-based limits over wall-clock limits for reproducibility.
