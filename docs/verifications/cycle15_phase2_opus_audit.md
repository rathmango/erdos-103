# Cycle 15 Phase 2: Independent Audit (PlateauElimination.lean and SLTP Pilot)

**Role:** Verifier. Read-only: no tracked file was modified.

**Scripts:** `<local-audit-dir>/c15_phase2_audit/`:
- `v1_audit.py`: exact oracle, KKT, rattlers, finite moves.
- `v2_followup.py`: robust LP, rattler retries, H3 seed-order sensitivity, distinctness from r3.
- `rerun/`: a sandboxed bit-exact re-run of the probe.

**as_of:** 2026-12-01 UTC.

**Independence:** L2. I wrote my own code. I had seen the proposer's spec and probe.

## Verdict

| Part | Verdict |
|---|---|
| **A. Lean** (`PlateauElimination.lean`) | **PASS WITH NOTES** (one docstring overstatement) |
| **B. SLTP pilot** | **PASS WITH NOTES**: numbers fully reproduced and independently confirmed; three methodological caveats on the gates; a sealing gap for the implementation |

---

## Part A: Lean

1. **Build — PASS.**
   - `lake build Erdos103.PlateauElimination` and `lake build Erdos103 Solution` both succeed with **0 warnings**.
   - A fresh `lake env lean Erdos103/PlateauElimination.lean` compiles in 16.7 s with **no output**.
2. **Forbidden keywords — PASS.** I grepped for `sorry`, `admit`, `axiom`, `native_decide`, `maxHeartbeats`, `unsafe`, `implemented_by`, `dbg_trace`, `ofReduceBool`, `trustCompiler`, `extern`, `opaque` and `maxRecDepth`. The only hit is the word "`sorry`-free" in the docstring.
3. **Axioms — PASS.** These are all 6 non-private declarations:

   | Declaration | Axioms |
   |---|---|
   | `cycAdd` | none |
   | `middle_unitNeighbor_in_cable_cone_of_plateau` | `[propext, Classical.choice, Quot.sound]` |
   | `hull_edge_dist_eq_one_of_plateau` | same |
   | `not_plateau_of_h_lt_top` | same |
   | `h_eq_top_of_minDiam_eq_succ` | same |
   | `minDiam_lt_succ_of_h_lt_top` | same |

4. **Frozen files — PASS.** `git diff research/cycle14` touches only the new `Erdos103/PlateauElimination.lean` and one `public import` line in `Erdos103.lean`. `Challenge.lean`, `Solution.lean`, `comparator.json`, the lakefile, the toolchain, the manifest, and every v1.0–v1.2 and Cycle 13–14 module are untouched.
5. **Statements — PASS.**
   - `h_eq_top_of_minDiam_eq_succ (hn : 3 ≤ n) (hplat : minDiam n = minDiam (n+1)) : h n = ⊤` and `minDiam_lt_succ_of_h_lt_top (hn : 3 ≤ n) (hh : h n < ⊤) : minDiam n < minDiam (n+1)` use the frozen `Defs` notions directly. They have no extra hypotheses.
   - **`n = 3`:** discharged by `minDiam_three = 1` and `minDiam_four = √2` (`SmallN`).
   - **`n ≥ 4`:** handled by `not_plateau_of_h_lt_top`, which obtains `Y` from `exists_isMinimiser`, so nothing is vacuous.
   - **Sharpness at `n = 2`** is backed by the formalized `SmallN.minDiam_two = 1`, `minDiam_three = 1` and `h_two = 1`. It is not restated as a theorem in this file (optional).
   - The contrapositive uses `minDiam_mono`. ✔
6. **Docstrings — PASS WITH NOTE.**
   - Every backticked name cited exists in the codebase.
   - The novelty wording "to our knowledge new" is honest. ✔
   - **Overstatement:** the docstring says the result "completely refutes the realizability of the Cycle 14 PlateauCollapse constraints by **any planar unit-separated set**". The formal content is narrower: no plateau `(n+1)`-minimiser exists when `h n < ⊤`.
     - L1 uses deletion sub-minimisers and the release theorem, so the Lean result is not a stand-alone statement about arbitrary sets.
     - Mathematically the abstract claim does follow if the middle-ray condition is counted among the constraints, but that is not what the file proves.
     - **Remediation:** reword to "rules out every plateau `(n+1)`-minimiser with `h n < ⊤`; hence the PlateauCollapse constraint system is never realised by a minimiser".

**Optional.**
- Add the two headline theorems to `Challenge`/`Solution` for multi-kernel replay.
- Add a one-line `minDiam 2 = minDiam 3 ∧ h 2 = 1` sharpness lemma.

---

## Part B: SLTP pilot

### B1. Sealing and compliance — PASS WITH NOTES

**Timeline.**
- The spec `docs/specs/cycle15_sltp_pilot_spec.md` is committed in `ec2796c` (09:38:05 +0900).
- The JSON was written at 09:42:43, with `meta.elapsed_sec = 10.75`, so that run started about 09:42:32. **That is after the seal** ✔, and after the last probe edit (09:42:26).

**Sealing gap.** The probe script (the implementation, its rng seed `2026120115`, the seed order and the gate code) was **not** committed with the seal. It was edited after an earlier run (the `res3` fix).

**Reproducibility.** My sandboxed re-run of the current probe reproduces the repo JSON **bit-exactly**: all 28 `pts`, every `kkt` field, every `exact_oracle` field, and both gate verdicts. That is all 28/28 runs logged. ✔ So no optimisation or selection effect is possible from the re-run.

**Effect of the `res3` fix.**
- `res3` runs after optimisation, so it **cannot** affect `pts`, `res1`, `res2` or the rattlers.
- The H5 "pervasive" branch and the H3 branch do not use `res3`. ✔
- **Caveat:** the H5 *jammed-alert* branch does use `res3` outputs (`n_unstressed_vertices == 0`, `core_rank == 2n − 3`). Before the fix, a failing `res3` gave `n_unstressed = n`, which silently disabled that branch. The fix restored it. No alert fires either way, because the rattler-free `curved_hex_0` runs fail the floor.

**Phase 1 notes, as implemented:**

| Note | Status |
|---|---|
| 2×2 control (Arm R, same budget) | ✔ |
| Band 0.08, `r_cap = 0.025`, all-pair acceptance | ✔ (acceptance uses float ratios; the exact oracle is applied at the end) |
| Exact oracle (`enforce_exact_unit_sep`) | ✔ |
| Floors | ✔ |
| 4-part KKT | ✔ |
| All runs logged | ✔ |
| Effort scaling | **Nominal only.** All 28 runs stopped at `r < r_min` or zero predicted decrease after 48–162 iterations, far below the caps of 300–400. The seed count stays at 6 for every `n`. |

### B2. Independent re-verification — PASS

**(a) Exact oracle, all 28 runs.** I recomputed exact `Fraction` `min d²`, `max d²`, `ratio_sq`, `D` (40-digit `Decimal`) and `c_n`.
- **0 disagreements** with the JSON oracle (`D` agrees to 10⁻¹⁸).
- **All 28 are strictly unit-separated**, with `min d² − 1` between +3·10⁻³⁰ and +1.8·10⁻¹⁵.

**(b) KKT on all 14 key runs** (own LPs at tolerance 10⁻⁹).
- **First-order KKT confirmed for all 14:**
  - an equality-constrained normalised stress is feasible (residual ≤ 1.1·10⁻¹²);
  - the Motzkin descent LP (struts ≥ 0, cables ≤ −1) is **infeasible**.
- Contact counts match the JSON exactly.
- **Tolerance ladder.** Stable in 10 of 14 runs. These vary:

  | Run | Struts across the 1e−12…1e−7 ladder |
  |---|---|
  | 127 `a2_reul3_1` | 248 → 249 → 251 |
  | 129 `r3_ctrl_1` | 263 → 265 at 1e−8 |
  | 331 `a2_reul3_0` | 769 → 770 |
  | 331 `a2_reul3_1` | 727 → 729 |

**(c) Rattlers.** My strict-escape rattler counts **equal the JSON counts on all key runs**.

**(d) Finite-move test.** For each claimed rattler, I moved it by a finite `ε` along its escape direction (or away from its nearest neighbour for zero-contact vertices) and re-checked exactly that `min d² ≥ 1` and `max d² ≤ D²`.
- **n = 127 `a2_disk_1`:** 8/8 mobile (ε = 1e−5 … 1e−2).
- **n = 129 `a2_disk_1`:** 8/8 mobile (ε ≥ 1e−6).
- **n = 129 `a2_reul3_1`:** 6/6 mobile (ε = 1e−2).
- **n = 217 `a2_reul3_1`:** 8/8 mobile (ε ≥ 1e−3).
- **n = 331 `a2_disk_1`:** 10/10 mobile (ε ≥ 1e−3).
- **Tolerance artifacts:** 127 `a2_reul3_1`, vertex 106, moves only at ε = 1e−8 (a pocket of about 10⁻⁸). 129 `r3_ctrl_1`, vertex 45 (counted as zero-contact) cannot move at any ε ≥ 1e−8: it has near-contacts between 1e−9 and 1e−8.

**(e) Distinct from r3.** The n = 127 Arm F winners `a2_reul3_1` (`D = 11.467371`) and `a2_disk_1` (`D = 11.473874`) are distinct local optima from r3 (`D = 11.436149`). Their sorted distance spectra differ from r3's by up to 0.13. `r3_ctrl_1` reconverged to r3 itself (spectra differ by 3·10⁻¹³).

**(f) Claimed headline runs — confirmed:**
- **n = 129 `a2_disk_1`:** `D = 11.5069216027`, `c = +0.41964`, 8 genuinely mobile rattlers. It is the new best-known `n = 129` witness, beating both A₂ (`√133`) and the r3 control (11.52212).
- **n = 217 `a2_reul3_1`:** `D = 15.0993772718`, `c = +0.36920`, 8 rattlers.
- **n = 331 `a2_disk_1`:** `D = 18.7573811318`, `c = +0.34706`, 10 rattlers.

All three are **strictly separated, first-order KKT points with genuinely mobile rattlers**.

**(g) Core rank depends on the definition.**
- The JSON computes core rank using *all* contacts among stressed vertices. Using only stressed edges, I find deficits of 1–3 at:

  | Run | Rank (stressed edges only) |
  |---|---|
  | 129 `r3_ctrl_1` | 236/237 |
  | 217 `a2_disk_1` | 417/419 |
  | 217 `a2_reul3_1` | 411/413 |
  | 331 `a2_disk_1` | 638/639 |
  | 331 `a2_reul3_1` | 626/629 |

- The JSON also reports `n = 331 a2_disk_0` at 636/637.
- So "infinitesimally rigid stressed core" partly relies on unstressed (unilateral) contacts. This does not affect the gates.

### B3. Gate verdicts, read critically

**H5 = `artifact_falsified_pervasive_rattlers` — numerically CONFIRMED** (4 hits; each has ≥ 6 genuinely mobile rattlers).

*Caveats:*
1. At `n = 127`, no Arm F run reaches the r3 floor; the best is 11.467 against 11.436. The hits only beat the weak `D_A₂` bar. So H5 shows that rattlers are generic in **r3-independent KKT optima**, not that the *best-known* `n = 127` basin is r3-independent. The strongest evidence is `n = 129 a2_disk_1`: best-known, r3-independent, with 8 rattlers.
2. These are local KKT points. Rattlers say nothing about `h(n)` unless the configuration is a **global** minimiser.
3. "KKT-certified" means first-order only: no second-order or Krawczyk check was done.
4. Rattler counts are sensitive at the 10⁻⁸ level (B2 d).

**H3 = `bounded_away_signal` — the number is right; the plateau rule is order-dependent.**
- Best `c₃₃₁ = 0.347062` (`a2_disk_1`). As a valid witness this rigorously gives **`c₃₃₁ ≥ 0.347`**, independent of any rule. It exceeds the `2n^{−1/3} = 0.286` decay prediction and the Cycle 14 value of 0.154.
- **However,** the "last 25% of seeds" plateau rule, applied to six heterogeneous seed families in the fixed code order `[disk0, disk1, reul0, reul1, curved_hex, rand]`, is met in only **480/720 = 2/3** of seed orders. In the other third the verdict would be "inconclusive".
- The last two families (`curved_hex_0`, `rand_relax_0`) are the two weakest, so the plateau is met trivially (gain 0).
- The order was set in the **unsealed** code, not in the spec.
- In any case one `n` cannot establish asymptotic boundedness.

---

## Remediations

1. **Commit the implementation.** Commit `experiments/probe_c15_sltp_pilot.py` together with the JSON, and add a dated **deviation note** recording the post-seal `res3` fix. That fix also re-enabled the jammed-alert branch, which matters if the branch fires in future runs.
2. **Report H3 robustly.** Report H3 as "`c₃₃₁ ≥ 0.347` certified witness; plateau rule order-dependent (met in 2/3 of orders)", not as a convergence-backed asymptotic signal. Future specs should seal the seed order or use exchangeable random seeds, and scale the seed *count* with `n`.
3. **State H5's scope.** Rattlers in r3-independent KKT optima are established; the best-known `n = 127` basin was not reached. Use `n = 129 a2_disk_1` as the headline.
4. **Rattler counts.** Report rattlers with a finite-move test, and list tolerance-sensitive vertices (127 `a2_reul3_1` v106; 129 `r3_ctrl_1` v45).
5. **Lean docstring.** Reword the "any planar unit-separated set" claim (Part A6). Optionally add Challenge/Solution entries and a sharpness lemma.
