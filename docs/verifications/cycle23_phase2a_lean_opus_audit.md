# Cycle 23 Phase 2A: Independent Lean 4 Audit, Tracks 1A, 1B and 1C (Opus `xhigh`)

- **Target:** `research/cycle23` @ `1996de1`. The Lean content was committed at `d06f333` and is unchanged in `2424ba5` and `1996de1`.
- **Modules audited:**
  - `Erdos103/CutVerticesAndBridges.lean` (507 lines)
  - `Erdos103/InteriorSparsityAndDegreeLaws.lean` (537 lines)
  - `Erdos103/ApproximateHexagonStability.lean` (958 lines)
  - `Erdos103.lean`
- **References:**
  - converged blueprint (`docs/debates/cycle23_abduction_debate.md` §4 and the Stage-2 signatures);
  - `docs/verifications/cycle23_phase1_opus_audit.md` (pins A-P1–A-P5, note A-N4).
- **Role:** independent, read-only.
  - `git status --short` was empty before and after.
  - Scratch Lean scripts live only in `<local-audit-dir>/c23_phase2a_scripts/`. The only repo-side writes were `lake build`'s gitignored `.lake/` caches.
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` was never opened or probed.
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib.

## Verdict: **PASS**

All four mandatory checks pass with zero findings. Pins A-P1 to A-P5 are implemented exactly. The notes below are informational and change nothing in the verdict.

---

## 1. Frozen boundary and diff integrity (`d444082..1996de1`)

| Check | Result |
|---|---|
| Files changed `d444082..1996de1` | 11 files. The Lean files are the 3 new modules plus `Erdos103.lean`; the other 7 are docs, the spec, the Track 2 script and results. |
| Edits to the 40 frozen pre-Cycle-23 Lean modules | **0** |
| Changes to `lakefile` / `lean-toolchain` / `lake-manifest` | **0** |
| Changes to Paper 1 or Paper 2 files | **0** |
| Lean changes after `d06f333` (`d06f333..1996de1`) | **0**. Only `experiments/audit_c23_converged_kkt_arch.py` and the two Cycle 23 results files changed. |
| `Erdos103.lean` | Exactly **+3 lines**: `public import Erdos103.CutVerticesAndBridges`, `…InteriorSparsityAndDegreeLaws`, `…ApproximateHexagonStability`. No other edits. |
| Protected branches | `main` (`86b1e4d`, 2026-11-30), `release/paper2-c18` (`7ffafa0`, 2026-12-02 09:04) and `release/paper2-c20` (`e293d70`, 2026-12-02 17:43) all predate `d444082` (2026-12-02 20:43). None contains `d444082`, so none has moved this cycle. |

## 2. Fresh build, zero warnings

- **`lake build Erdos103 Solution`:** `Build completed successfully (7585 jobs)`, exit 0. The log has 0 lines matching `warning`, `error` or `sorry`. The build directory holds 43 `Erdos103/*.olean` files (40 + 3).
- **`lake env lean Erdos103/<module>.lean`** (fresh re-elaboration from source): exit 0 with **empty output** (0 warnings, 0 errors) for each module:
  - 1A: 8.0 s wall
  - 1B: 2.2 s
  - 1C: 3.9 s
- **Negative control:** for each module I elaborated a scratch copy with `#print axioms` appended for all 24 public declarations, plus a deliberately false `example : (1:ℕ) = 2 := by norm_num`.
  - Each copy reported **only** the injected error (`unsolved goals ⊢ False` at the control line).
  - It printed axioms for every freshly elaborated declaration.
  - This confirms the files are genuinely re-elaborated: a broken proof would surface.

## 3. Forbidden constructs and axioms

**Comment-stripped scan.** I stripped nested `/- … -/`, line `--` comments and string literals, then matched whole tokens. The scan covered `sorry`, `admit`, `axiom`, `native_decide`, `decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `maxHeartbeats`, `set_option`, `trustCompiler`, `debug.skipKernelTC`, `ofReduceBool`, `reduceBool`, `@[csimp]`, `elab`, `macro`, `syntax`, `run_cmd` and `#eval`. Result: **0 hits** in all 3 modules.
- No local `notation`, `attribute`, `instance`, `variable` or `set_option` exists. The only `def`s are the 5 public ones.

**Axioms over every constant in each module, private ones included.** I ran a scratch `AxiomAudit.lean`, which imports `Erdos103` and iterates the environment by module index, calling `Lean.collectAxioms` on every constant.

| Module | Non-private constants | Private constants | Axiom union | Offending |
|---|---|---|---|---|
| CutVerticesAndBridges | 9: 1 def, 7 theorems, `crossDiamEdges.eq_1` | 17 | `[propext, Classical.choice, Quot.sound]` | **0** |
| InteriorSparsityAndDegreeLaws | 10: 2 defs, 7 theorems, 1 aux `_proof_2` | 58 | `[propext, Classical.choice, Quot.sound]` | **0** |
| ApproximateHexagonStability | 8: 2 defs, 5 theorems, 1 aux `_proof_2` | 59 | `[propext, Classical.choice, Quot.sound]` | **0** |

- That is 161 constants in total, all within the standard 3 axioms. The fresh-copy `#print axioms` on all 24 public declarations agrees.
- The two `_proof_2` constants are the `by omega` index proofs inside the `Fin` terms of the 1B cycle statement and the 1C orbit statement.

**Referenced constants.** The 24 public statements and definitions use exactly these `Erdos103.*` constants:
- `IsMinimiser`, `IsSeparated'`, `Plane`, `h`, `minDiam`, `secondOrderDefect`;
- `unitNeighbors`, `diamPartners`, `incidentUnitEdges`, `unitTriangles`, `rot60Vec`;
- `BezdekFodor8.det2`, `BezdekFodor8.extremePts`;
- the 5 new definitions.

There are no shadow re-definitions, and every one of these is the corpus constant audited in Phase 1 §A.0.

## 4. Statement fidelity, pins and non-vacuity

**Signatures.**
- I extracted all 24 public declarations (19 theorems + 5 definitions) from the source and the converged blueprint, and compared them after whitespace normalisation.
- **24/24 match verbatim**. The one textual difference is the binder name `_hn : 3 ≤ n`, instead of `hn`, in `card_nearDegSix_le_of_isMinimiser`.
  - The type is identical; the underscore only marks the hypothesis as unused.
  - This mirrors C21's `card_degSix_le_of_isMinimiser`.
- Nothing is weakened: every hypothesis, quantifier, strict/non-strict sign and constant matches. This includes:
  - `0 < lam ∨ 2 ≤ A₂.card`;
  - `det2 (q - c) (p - c)` orientation;
  - `inner ℝ (p - c) (q - c)`;
  - `2 * S.card` and `+ 1`;
  - the `12 * η`, `1 + 13 * η` and `10 * η` constants;
  - `(10 * Real.pi / Real.sqrt 3) * η`;
  - `+ 1` / `- 1`.
- The mathematical soundness of all 19 statements was established in Phase 1 §A.1–A.3. The kernel has now checked them.

**Docstrings.** I checked the module docstrings and every public docstring against the statements, and found no overclaims. Two docstring claims are informal (notes 1 and 2).

### Phase 1 pins

| Pin | Status | Evidence |
|---|---|---|
| **A-P1** exact constant | ✅ | `ApproximateHexagonStability.lean:311`: `have hgt : 8 * t ^ 3 + 4 * t ^ 2 - 4 * t - 1 = -16849 / 262144` with `t = 79/128`, proved inside `div_79_128_lt_cos_two_pi_div_seven`. The module docstring (l.24) and lemma docstring (l.273) state −16849/262144. The wrong value −6917 appears nowhere. |
| **A-P2** local private copies | ✅ | 1C contains private `_ah` re-proofs: `exists_radialOrder_ah` (l.153), `dist_sq_polar_ah` (l.92), `rot60Vec_uVec_ah`, `rot60Vec_smul_ah` and `rot60Vec_iterate_smul_uVec` (l.131–142), `nat_eq_thue_expand_ah` (l.861), plus local `plane_ext_ah`, `inner_plane_ah`, `norm_sq_plane_ah` and `norm_uVec_ah`. There are zero frozen edits (§1). |
| **A-P3** naming | ✅ | The Lean name is `h_eq_top_of_unitCut_without_pos_diamTorque` throughout, matching the debate §4 table and the module docstring. `without_opposite_diamTorques` appears only in the Phase 1 audit's description of the finding, and in no Lean file. |
| **A-P4** empty `nearDegSix` branch | ✅ | `card_nearDegSix_le_of_isMinimiser` splits on `s ≤ D`, where `s = √3 − 10η`. The **`s ≤ D` branch** applies `card_le_sharp_oler_of_diam_le (sub_nonneg.2 hD)` with the exact residual `(π/(2√3))(c² + s(√3 − s)) ≥ 0`. The **`D < s` branch** gets `A6 = ∅` from the p₁ = p₂ diameter bound. It then uses the completing-the-square identity `RHS = (π/(2√3))(D − √3/2)² + (1 − π√3/8) + (π/(2√3))c² + (10π/√3)ηD`, with `1 − π√3/8 > 0` from `π < 3.15` and `√3 < 1.74`. |
| **A-P5** n = 3 split and `hncol` | ✅ (implemented in a stronger form) | The `…sum_ext…` law splits on whether `I = A \ ext(A)` is nonempty. If `I` is nonempty, `not_collinear_of_isMinimiser_three` + `three_le_card_extremePts_of_not_collinear` give `|ext| ≥ 3`, hence `4 ≤ n`, so the interior-degree bounds [3, 6] apply. If `I = ∅`, a degree-sum `omega` closes it; this covers n = 3 and every convex-position minimiser. The `3·|ext|` form supplies `hncol` to `card_unitNeighbors_le_three_of_mem_extremePts` for all n ≥ 3. |

### Non-vacuity (A-N4)

- **Unconditional statements** (no `h n < ⊤`):
  - `card_nearNeighbors_le_six`, `…approx_rot60_orbit` and `dist_nearDegSix_le_sub_sqrt_three_add` hold for any 1-separated finite set.
  - The two card theorems apply to every minimiser, and the corpus supplies one for every n (`Minimiser.exists_isMinimiser`).
  - `h_eq_top_of_unitCut_without_pos_diamTorque` needs only a cut configuration.
- **`h n < ⊤` hypotheses:** satisfiable at n ∈ {2, 3, 4}, via `SmallN.h_two`, `h_three`, `h_four` = 1.
  - At n = 2, `ray_torque_obstruction_of_unitBridge_of_h_lt_top` has a genuine instance (`A₁ = {c₁}`, `A₂ = {c₂}`, `lam > 0`). Its conclusion holds via the `inner > 0` branch.
  - The remaining cut, bridge and leaf theorems (1A) and the n ≥ 4 subset laws (1B) are **obstruction results**. No currently known `h < ⊤` minimiser has a unit cut vertex, bridge, leaf or nonempty `I_{≤4}`. This is the intended contrapositive use, not a defect.
  - The 1B global laws are instantiable at n ∈ {3, 4}. For example, the n = 4 square gives `0 + 2 ≤ 8`.

---

## Informational notes (non-blocking)

1. The 1A module docstring's claim that `h_eq_top_of_unitCut_without_pos_diamTorque` is "non-vacuously inhabited at n = 8 … reproving `h 8 = ⊤`" is **informal**. It is not formalised as an `example`.
   - It is mathematically correct: Phase 1 verified it at 50 digits, with diameter = `minDiam_eight` and no diametral pair touching the pendant point.
   - It is consistent with the corpus theorem `BezdekFodor8.h_eight`.
   - Formalising it would be optional (Phase 1 A-N3).
2. `card_nearDegSix_le_of_isMinimiser` "reduces verbatim to `card_degSix_le_of_isMinimiser` at η = 0". This is true for 1-separated minimisers, where `nearNeighbors A 0 p = unitNeighbors A p`, but no Lean lemma states it.
3. The `_hn : 3 ≤ n` hypothesis of `card_nearDegSix_le_of_isMinimiser` is unused, so the bound holds for all n. It is kept for interface parity with C21.
4. Fresh elaboration is fast (2–8 s per module). The negative-control run shows this reflects genuine re-elaboration, not caching.

## Reproduction

The scratch files are in `<local-audit-dir>/c23_phase2a_scripts/`:
- `AxiomAudit.lean`: `collectAxioms` over all 161 module constants.
- `ConstUse.lean`: the corpus constants referenced by the 24 public declarations.
- `Copy_<module>.lean`: fresh-elaboration copies with `#print axioms` and the negative control.

Commands, run from the repo root:
- `lake build Erdos103 Solution`
- `lake env lean Erdos103/<module>.lean`
- `lake env lean <local-audit-dir>/c23_phase2a_scripts/<script>.lean`

**Final verdict: PASS.**
