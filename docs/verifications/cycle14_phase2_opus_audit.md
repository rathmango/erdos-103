# Cycle 14 Phase 2: Independent Audit (Lean `Tensegrity` / `PlateauCollapse` and Gate 1A)

**Role:** Verifier. Read-only: no repository file was modified.

**Scripts:** under `<local-audit-dir>/c14_phase2_audit/`:
- `g1_validity.py`
- `g2_stress.py`
- `g3_descent.py`
- `g4_a2.py`
- `g5_core_rank.py`

The Lean axiom file was kept in a temporary directory outside the repo.

**as_of:** 2026-11-30 UTC.

**Branch:** `research/cycle14`, at the same commit as `research/cycle13` (`763cbbf`). The new Lean files are untracked.

**Independence:** L2. I wrote my own code. I had seen the proposer's statements and probe, and I had proved the P1/P5 mathematics myself in the Phase 1 audit.

## Verdict

| Part | Verdict |
|---|---|
| A1 Build and frozen-file guard | **PASS** |
| A2 `#print axioms` on all 34 non-private declarations | **PASS** |
| A3 Statement integrity, vacuity, honesty | **PASS WITH NOTES** (cosmetic) |
| B1 Validity of the stored point sets | **PASS WITH NOTES**: 4 of 12 stored sets violate unit separation in exact arithmetic by ≤ 5.4·10⁻¹⁶ in `d²` |
| B2 Stress, rattlers, `continuum_cert` | **PASS WITH NOTES** |
| B3 Large-`n` `c_n` and the A₂ benchmark | **PASS WITH NOTES**: the stored `n = 129` "best" is beaten by pure A₂ |

---

## Part A: Lean

### A1 Build and frozen-file guard — PASS

**Build.**
- `lake build Erdos103.Tensegrity Erdos103.PlateauCollapse Erdos103 Solution` completed successfully (7,321 jobs) with no warnings.
- Fresh recompiles from source with `lake env lean` produced **no output** (zero errors, zero warnings): `Tensegrity` in 6.2 s, `PlateauCollapse` in 15.4 s.

**Forbidden constructs.** I grepped both modules for:
- `sorry`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`
- `axiom`, `implemented_by`, `extern`, `unsafe`, `opaque`
- `maxHeartbeats`, `maxRecDepth`

The only hits are the word "`sorry`-free" in docstrings.

**Frozen files.** `git diff --stat research/cycle13` shows only `Erdos103.lean` (+2 `public import` lines) and `docs/RESEARCH_PROTOCOL.md`. No frozen module, `Challenge.lean`, `Solution.lean`, `comparator.json`, lakefile, toolchain or manifest changed.

### A2 Axioms — PASS

`#print axioms` was run on **all 34** non-private declarations:
- **`Tensegrity`:** 8 theorems, 1 lemma, and `incidentUnitEdges`.
- **`PlateauCollapse`:** 13 theorems, 8 lemmas, and `rot2`, `rotAroundEquiv`, `HasRotationalSym`.

**All 34 print exactly `[propext, Classical.choice, Quot.sound]`.** There is no `sorryAx` and no `Lean.ofReduceBool`.

### A3 Statement integrity — PASS WITH NOTES

**Tensegrity.**
- **`collective_linear_release_h_eq_top`.** No `n` bound is needed, because the non-constant hypothesis forces two distinct points. Struts carry `≥ 0`; cables carry `< 0 ∨ v p = v q`. It is faithful to P1.1. ✔
- **`stress_virial_sq_eq` and `stress_virial_tensor_eq`.** These are pure algebra on symmetric `s`, `c`. Diagonal terms vanish through the support hypotheses (`dist p p = 0 ≠ 1`). ✔
- **`exists_equilibrium_stress_of_isMinimiser`.**
  - Hypotheses are only `2 ≤ n` and `IsMinimiser`; there is **no `h < ⊤`**.
  - Supports are restricted to `A`, `p ≠ q`, and `dist = 1` or `= diam`.
  - It gives `Σ_{A×A} c = 2`, equilibrium at every `p ∈ A`, `Σ s = 2D²`, and the 2×2 tensor identity. ✔
- **`incidentUnitEdges`.** The image of ordered pairs under `s(·,·)` is a `Finset (Sym2 Plane)`, so it is deduplicated and unordered, with no double counting. ✔
- **`pinned_interior_no_nonneg_mode` / `ker_eq_bot` / `maxwell_bound` / `exists_pos_pinned_interior_stress`.**
  - The hypotheses are `4 ≤ n`, `h n < ⊤`, `S ⊆ A \ extremePts A` (and `S` non-empty for the bound and the stress).
  - `λ` is symmetric and `0 < λ p q` on every incident unit strut, with equilibrium over `unitNeighbors A p` for `p ∈ S`. ✔
- **Docstring honesty.** It explicitly says the result "formalizes the classical KKT / Roth–Whiteley–Connelly tensegrity equilibrium and stress–virial tensor law". ✔ There is no novelty overclaim.

**PlateauCollapse.**
- `isMinimiser_erase_of_plateau` needs no `n` bound. ✔
- **(a)** `frontier_eq_extremePts_of_plateau`. ✔
- **(b)** `cyclicPoly_diam_star_cycle_of_plateau` gives `m = 2s + 1` and partners exactly `v_{i+s}, v_{i+s+1}`. This is stronger than a single odd cycle and is the Reuleaux star. ✔
- **(b)** `diamPartner_card_eq_two_and_odd_of_plateau`. ✔
- **(c)** `unitNeighbor_card_eq_three_of_plateau_extreme` (includes `5 ≤ m`) and `seven_le_card_extremePts_of_plateau`. ✔
- **(d)** `interior_nonempty`, and `robust_positive_span_of_plateau_interior`, which states both that `z ∈ interior conv(Y.erase q)` for every `q ≠ z` and that strict positive span holds after removing `q`. This is exactly the robust form. ✔
- **(d)** `five_le…` (5 ≤ u ≤ 6) and `odd_card_deg_five…`. ✔
- **`not_rotational_sym_of_plateau`.** `HasRotationalSym Y c m := ∀ p ∈ Y, c + rot2(2π/m)(p − c) ∈ Y`, applied with `m = |E| ≥ 7`. It is a faithful formalization of my Phase 1 proposition. ✔
- **`pinned_interior_maxwell_erase_of_plateau`.** ✔

**On vacuity.** All plateau theorems are conditional on `minDiam n = minDiam (n+1) ∧ h n < ⊤`. The pair may well be jointly unsatisfiable; that is the research goal. No theorem claims existence. This is not a defect.

**Notes (cosmetic; no soundness impact):**
1. The `PlateauCollapse` module docstring cites **non-existent names** `diamPartner_card_eq_two_of_plateau` and `odd_card_extremePts_of_plateau`. The actual name is `diamPartner_card_eq_two_and_odd_of_plateau`.
2. `pinned_interior_ker_eq_bot` is stated pointwise ("`∀ p ∈ S, v p = 0`"), not as `LinearMap.ker = ⊥`. The content is correct; the name is a slight misnomer.
3. `three_le_card_extremePts_of_plateau` uses no plateau hypothesis; it holds for any minimiser with `n ≥ 4`.
4. `HasRotationalSym Y c 0` and `… 1` hold trivially (rotation by 0 and by 2π). This is harmless here because `m ≥ 7`, but worth noting if the definition is reused.
5. **Comparator coverage.** `Challenge`/`Solution` are unchanged, so the new theorems are checked by the standard kernel only, not by the multi-kernel comparator.

---

## Part B: Gate 1A (`cycle14_gate1a_postcrossover.json`)

### B1 Validity — PASS WITH NOTES

**Exact check.** Every stored float coordinate is an exact dyadic rational, so I computed exact `min d²` and `max d²` with `Fraction`.

**Four sets fail unit separation exactly:**

| `n` | Exact `min d² − 1` |
|---|---|
| 129 | −6.5e−17 |
| 130 | −5.4e−16 |
| 132 | −3.5e−16 |
| 217 | −3.7e−16 |

In each case exactly one pair has `d < 1`. Strictly, these stored sets are therefore **not** in `separatedSets n` as written.

**Correction.** The valid upper bound is the scale-invariant ratio `max_d/min_d`. It agrees with the JSON `D` to within 10⁻¹² for all 12 sets, for example:
- `n = 217`: 15.128201373581;
- `n = 331`: 18.950765872461.

**Other values.** `c_n` and `2R_enc − D` (my own Welzl implementation) match the JSON to 6 and 5 decimals for all 12 sets.

**Action:** store `max_d/min_d` (or rescaled coordinates), and do not cite the raw `D` with `min_d = 0.9999999999999998`.

### B2 Stress, rattlers, continuum certificates — PASS WITH NOTES

**Method.** Max-support self-stress LP (struts `ω ≥ 0`, cables `ω ≤ 0`, `Rᵀω = 0`) at contact tolerance 10⁻⁹:

| `n` | Contacts (struts / cables) | Stressed struts / cables | Stressed vertices | Unstressed | Stressed-core rigidity rank |
|---|---|---|---|---|---|
| 126 | 237 / 23 | 235 / 20 | 117 | 9 | 231 / 231 ✔ |
| 127 | 253 / 15 | 249 / 15 | 118 | 9 | 233 / 233 ✔ |
| 128 | 248 / 20 | 248 / 20 | 122 | 6 | 241 / 241 ✔ |
| 132 | 245 / 23 | 244 / 22 | 125 | 7 | 247 / 247 ✔ |

**Cores.** All four stressed cores are infinitesimally rigid, with redundancy +24 / +31 / +27 / +19.

**Rattlers.** Every unstressed vertex is **genuinely mobile**:
- either it has no contacts (a free pocket),
- or its strut directions leave a gap of at least 180°,
- or it has an LP escape cone with `t* > 0`.

None is a numerical artifact.

**Tolerance.** The JSON counts (for example 242 struts and rank 240 at `n = 126`) correspond to a looser contact tolerance (≈ 10⁻⁶). Report the tolerance explicitly.

**`n = 127` is the Cycle 10 r3 configuration** (`best_seed` `from_r3`, `D` identical to 10⁻¹²). It is not a new result.

**`continuum_cert`, recomputed exactly on the float coordinates.** For all nine single-vertex certificates (`n = 125–133`), the moved vertex keeps `min d² − 1 > 0` (between +4.6e−5 and +1.1e−4) and `max d²` below `D²` by at least 29.

- **`n = 132` (`delta_D = +3.55e−15`).** The moved vertex 67 is free (no contacts); its farthest distance is far below `D`. The `+3.55e−15` is float noise from recomputing `D` over unchanged pairs. **The move is valid.**
- **Caveat.** The base `n = 129, 130, 132` sets carry the B1 separation defect (about −5e−16), so their certificates are valid only after rescaling.

**The other 6 sets (`n = 125, 129, 130, 131, 133, 134`) are unconverged, not jammed:**
- At tolerance 10⁻⁹ they have just **1 strut and 1 cable**: no self-stress, rank 2.
- The JSON's 175–205 "struts" are near-contacts at about 10⁻⁴.
- For each, an LP first-order direction plus a tiny step **strictly decreases the exact `max/min` ratio**:

  | `n` | Before | After |
  |---|---|---|
  | 125 | 11.3901545261 | 11.3901544383 |
  | 133 | 11.7540196609 | 11.7540175583 |

  The same holds for 129, 130, 131 and 134. So none of them is a local optimum, and they are not "jammed singletons". ✔ This confirms the coordinator's reading: SLSQP stopped early.
- The `n = 134` certificate is a "collective_flex" with `delta_D = −8.3e−13`. That is a descent, consistent with non-convergence.

### B3 Large `n` and the A₂ benchmark — PASS WITH NOTES

**`n = 217` and `n = 331`.**
- Both are **valid upper-bound witnesses** after the B1 rescaling (217 needs it; 331 is valid as stored): `minDiam 217 ≤ 15.128201373581` and `minDiam 331 ≤ 18.950765872461`.
- **Both are provably non-optimal:**
  - `n = 217`: explicit descent 15.1282013736 → 15.1282013670;
  - `n = 331`: explicit descent 18.9507658725 → 18.9507658672.
- **What this means for the gate.**
  - The stored `c₂₁₇ = 0.3404` and `c₃₃₁ = 0.1537` are only **lower bounds** on the true `c_n` (`[E]`).
  - The low `c₃₃₁` (against `c₁₂₇ = 0.398`, and against the `2n^{−1/3}` prediction of 0.286) reflects an under-converged run.
  - It is **not evidence that `c_n` decays**, so the Gate 1A "decay toward 0" branch cannot be triggered by these data.

**Pure-A₂ benchmark — accurate.** My independent search covered:
- disk cuts plus greedy diameter-endpoint peeling;
- 625 shifts over the fundamental cell, at two peel depths.

It found exactly the stored values: `√133` for `n = 125–129`, `√139` for `n = 130–134`, `√229 = 15.132746` for 217, and `√361 = 19` for 331. These are lattice norms, and I could not beat the benchmark. My search is heuristic, not exhaustive.

**Flag — `n = 129`.** The stored optimised set has `D = 11.533326`, which is **worse** than the pure A₂ cut `√133 = 11.532563`. So:
- the best known witness for `n = 129` is the A₂ cut, not the stored set;
- `c₁₂₉ ≥ 0.39400` (A₂), not 0.39323.

The JSON should record `min(D_opt, D_A₂)` as the census value.

---

## Action items

1. **Store certified ratios.** Store `max_d/min_d` (or rescaled coordinates) for `n = 129, 130, 132, 217`; their exact `min d²` is below 1 by about 10⁻¹⁶.
2. **Record tolerances.** State the contact tolerance used for strut, cable and rank counts. My 10⁻⁹ counts differ from the JSON's.
3. **Relabel unconverged runs.** Mark the 6 census runs plus `n = 217, 331` as **unconverged upper-bound witnesses** (with my explicit descent certificates). Do not draw conclusions about jammed singletons or `c_n` decay from them.
4. **Fix `n = 129`.** Use the pure A₂ value as the census entry.
5. **Lean docstring.** Fix the two stale theorem names in the `PlateauCollapse` module docstring. Optionally rename `pinned_interior_ker_eq_bot` and `three_le_card_extremePts_of_plateau`.
6. **Comparator.** If the multi-kernel standard applies, add the new Lean theorems to `Challenge`/`Solution`.
