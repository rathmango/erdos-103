# Cycle 17 — Phase 2 Part A Independent Audit (Lean 4 Formalization) — Opus

- **Role:** Independent Verifier (assay I2). Read-only on tracked files. `git status` was clean before and after; `experiments/` was not read or touched.
- **Target:** `research/cycle17` @ `cf11a385ee82de47e92e3c36fa7b1660cd63323c`. Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.
- **as_of:** 2026-12-02 (UTC)
- **Independence:** L3 per brief. I am the same verifier as in Phase 1 and the v2 re-audit, so I am anchored on my own earlier findings.
- **Scratch artifacts (Tier 3):** `AxiomsC17.lean` and the build/lean/axiom logs, kept in my session scratchpad (outside the repo).

## Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Clean builds, zero warnings | **PASS** |
| 2 | Forbidden keywords and axioms | **PASS** |
| 3 | Frozen-file preservation | **PASS WITH NOTES** |
| 4 | `SecondOrderBounds.lean`: faithfulness, non-vacuity, Phase 1 fixes | **PASS WITH NOTES** (docstring nits only) |
| 5 | `Tensegrity2.lean`: faithfulness, non-vacuity, Phase 1 fixes | **PASS WITH NOTES** (attribution nit only) |
| 6 | Sanitization and spec v3 sanity | **PASS WITH NOTES** (one new interpretive Stage-3 note; leaks only in `RESEARCH_PROTOCOL.md`) |

---

## 1. Clean builds and zero warnings — PASS [V]

- `lake build Erdos103 Solution`: "Build completed successfully (7331 jobs)". The build was fully cached, and no warnings were replayed.
- Fresh standalone elaboration, both with exit 0 and **zero diagnostic output** (no errors, no warnings):
  - `lake env lean Erdos103/SecondOrderBounds.lean` (13.8 s wall)
  - `lake env lean Erdos103/Tensegrity2.lean` (10.0 s wall)

## 2. Forbidden keywords and axiom audit — PASS [V]

- **Keyword grep** (`sorry|admit|axiom|unsafe|implemented_by|native_decide|partial`) on both modules: the only hits are the docstring phrases "`sorry`-free".
- **Other checks:** no `set_option` (no `maxHeartbeats`), no `opaque`, no `@[extern]`, no `instance`, no global attribute changes.
- **Declarations:** 68 private declarations in `SecondOrderBounds`, 8 in `Tensegrity2`. Public declarations: 8 + 3 = 11 theorems; there are no public `def`s.
- **`#print axioms` on all 11 public theorems:** each depends only on `[propext, Classical.choice, Quot.sound]`.
  - `exists_armchair_pack_gt_thue`
  - `eventually_secondOrderDefect_ge`
  - `exists_pos_eventually_secondOrderDefect_ge`
  - `eventually_not_isLatticeSubset_of_isMinimiser`
  - `eventually_not_isTriangularLatticeSubset_of_isMinimiser`
  - `secondOrderDefect_le_one_add_inv`
  - `secondOrderDefect_le_eleven_tenths`
  - `eventually_secondOrderDefect_lt_one_add`
  - `collective_quadratic_release_h_eq_top`
  - `exists_second_order_blocking_stress_of_isMinimiser`
  - `isUnitSaturated_of_isMinimiser_of_h_lt_top`

## 3. Frozen-file preservation — PASS WITH NOTES [V]

`git diff --name-status research/cycle16..cf11a38` (`research/cycle16` = `c23655a`) shows 8 changed files:

| Status | Path | Note |
|---|---|---|
| M | `Erdos103.lean` | exactly 2 added lines: `public import Erdos103.SecondOrderBounds`, `public import Erdos103.Tensegrity2` |
| A | `Erdos103/SecondOrderBounds.lean` | 2178 lines |
| A | `Erdos103/Tensegrity2.lean` | 1474 lines |
| A | `docs/debates/cycle17_abduction_debate.md` | |
| A | `docs/specs/cycle17_h4a_jamming_spec.md` | |
| A | `docs/verifications/cycle17_phase1_opus_audit.md` | |
| A | `experiments/audit_c17_multibody_jamming.py` | |
| M | `docs/RESEARCH_PROTOCOL.md` | 4 lines (agent roster) |

There are **zero changes** to `Challenge.lean`, `Solution.lean`, `VoronoiPacking.lean`, `PlateauElimination.lean`, `Tensegrity.lean`, `HullDefectScaling.lean`, `LatticeSecondOrder.lean`, or any other existing `Erdos103/*.lean` file.

- **Note 3.1.** `docs/RESEARCH_PROTOCOL.md` is outside the brief's expected list. It is not a frozen Lean file, but see the sanitization finding in §6.

## 4. `SecondOrderBounds.lean` — PASS WITH NOTES [V]

**Faithfulness.**
- Every public statement is phrased only in shared definitions: `IsSeparated'`, `separatedSets` via `minDiam`, `IsMinimiser`, `minDiam`, `secondOrderDefect` (from `HullDefectScaling`, not redefined locally), `planarLattice`, `IsLatticeSubset`, `IsTriangularLatticeSubset`, `covolume`.
- Private names (`armchairPack`, `colDelta`, …) never appear in a public signature. Kernel acceptance of the public statements is therefore the oracle; the private construction only has to compile.

**Checked statements** (`#check` output in the log):

| Theorem | Statement / check |
|---|---|
| `exists_armchair_pack_gt_thue` | `25000 ≤ R → ∃ S, IsSeparated' 1 ↑S ∧ (∀ p ∈ S, ‖p‖ ≤ R) ∧ 2π/√3·R² + 16/(100000√3)·R ≤ S.card` |
| `eventually_secondOrderDefect_ge` | `∀ᶠ n, 1/100000 ≤ secondOrderDefect n`. Threshold n ≥ 3·10⁹. Uses R = T/2 − 1/200000, which is exactly the Phase 1 recipe (ε = 5e-6). I re-derived its algebraic identity independently. |
| `eventually_not_isLatticeSubset_of_isMinimiser` | `∀ᶠ n, ∀ A, IsMinimiser n A → ∀ v₁ v₂, IsSeparated' 1 (planarLattice v₁ v₂) → ¬ IsLatticeSubset v₁ v₂ A`. **No `h n < ⊤`.** |
| `eventually_not_isTriangularLatticeSubset_of_isMinimiser` | Specialisation via `planarLattice (1,0) (½, √3/2) = a2Lattice` and `one_le_dist_a2Vec`. |
| `secondOrderDefect_le_one_add_inv` (n ≥ 3), `secondOrderDefect_le_eleven_tenths` (all n), `eventually_secondOrderDefect_lt_one_add` | As specified in Phase 1. |

**Phase 1 Audit-2 degenerate-lattice fix: VERIFIED.** The proof splits on `covolume v₁ v₂ = 0`.
- **Degenerate branch:** `collinear_planarLattice_of_covolume_eq_zero` handles both v₁ = 0 and v₂ = c·v₁. So `f '' A` is collinear, which contradicts `not_collinear_of_isMinimiser_three` applied to `isMinimiser_image_isometry`. The threshold N₁ ≥ 3 is built into the filter.
- **Nondegenerate branch:** a nonzero lattice vector a·v₁ + b·v₂ is derived via the determinant (Cramer), giving `hsep` from `IsSeparated'` by comparing with `0 ∈ planarLattice`. It then applies `not_lattice_minimiser_of_secondOrderDefect_ge` with δ = 10⁻⁵ and converts with `Finset.coe_image`.
- The threshold does not depend on (v₁, v₂), so the exclusion is uniform over lattices, as the docstring claims.

**Non-vacuity.**
- Minimisers exist for every n (`exists_isMinimiser`), and A₂ satisfies the `IsSeparated'` hypothesis, so the lattice-exclusion statement is non-vacuous.
- The ∀ᶠ defect bounds are unconditional statements about `minDiam`.

**Constants** match Phase 1 exactly:

| Constant | Value |
|---|---|
| `dArm` | √3/2 |
| `hCut` | 505/1000 |
| `tLo` | 509/1000 |
| `tDbl` | 938/1000 |
| `dxDbl` | 501/1000 |
| R | ≥ 25000 |
| δ₀ | 1/100000 |
| upper bounds | 11/10 and 1 + 1/(16·minDiam n) |

- The private construction matches the audited construction:
  - **carve rule:** |x_k| ≤ R/200 ∧ y > f − H;
  - **double rule:** t ≥ tDbl ∧ k % 4 ∈ {0, 1}, with `%` = `Int.emod`;
  - **single rule:** t ≥ tLo on |x_k| ≤ R/200 − 1.
- `colDelta`'s four-column block sums to 17/250 = 4 × 0.017.
- **No hidden tautology and no shadowed definitions** (no local `secondOrderDefect`, `minDiam`, `IsMinimiser`, or lattice definitions).

**Phase 1 Audit-3/5 attribution: VERIFIED honest.**
- The module docstring credits Schürmann (DCG 28 (2002) 389–403, answering an Erdős question; Doc. Math. 11 (2006) 393–406) for the non-lattice theorem, and frames the Lean result as a self-contained formal proof. The theorem itself is titled "Schürmann (2002) … (Formalized in Lean 4)". There is no novelty claim on Claim 2.
- Claim 1 is hedged "To our knowledge", with Thue / Fejes Tóth and Borodachov–Hardin–Saff (2014, 0 ≤ defect ≤ 2) cited.
- The upper bounds are framed as a "formal, weaker-constant (limsup ≤ 1) instance" of Oler 1961 / Groemer 1960 / Folkman–Graham 1969 (√3/2), with the sharp constant deferred.

**Notes (non-blocking docstring nits)**
- **N4.1.** The phrase "classical Oler / Groemer / Folkman–Graham … bound (`limsup ≤ √3/2`)" conflates two steps. Those papers give the packing inequality N ≤ (2/√3)A + P/2 + 1; the √3/2 defect bound follows only after combining it with the isodiametric and Barbier inequalities. Suggest: "…area–perimeter packing inequality, which together with the isodiametric and Barbier inequalities yields limsup ≤ √3/2."
- **N4.2.** "(4 × 1) armchair boundary modification" (module docstring, item 1) is undefined jargon. Suggest "period-4 (mod-4 doubling) armchair boundary modification".
- **N4.3.** Borodachov–Hardin–Saff (2014) is cited in item 1 but not in §5, where the upper bounds live. Optionally add "(cf. BHS 2014: defect ≤ 2)" there.

## 5. `Tensegrity2.lean` — PASS WITH NOTES [V]

**`collective_quadratic_release_h_eq_top`** (no `n` hypothesis; arc γ_p(t) = p + t·v p + (½t²)·a p).
- **Strut hypothesis:** `0 < ⟨Δp,Δv⟩ ∨ (⟨Δp,Δv⟩ = 0 ∧ (0 < ‖Δv‖² + ⟨Δp,Δa⟩ ∨ (‖Δv‖² + ⟨Δp,Δa⟩ = 0 ∧ 0 ≤ ⟨Δv,Δa⟩)))`.
- **Cable hypothesis:** `⟨Δp,Δv⟩ < 0 ∨ (⟨Δp,Δv⟩ = 0 ∧ ‖Δv‖² + ⟨Δp,Δa⟩ < 0) ∨ (v p = v q ∧ a p = a q)`.
- **Nontriviality:** `∃ p q, v p ≠ v q ∨ a p ≠ a q`. This is the simplified form recommended in Phase 1.
- **Coefficients.** The ½t² convention makes the second-order coefficient ‖Δv‖² + ⟨Δp,Δa⟩, the third-order coefficient ⟨Δv,Δa⟩, and the fourth-order coefficient ‖Δa‖²/4. The new third strut disjunct gives dist² − 1 = t³⟨Δv,Δa⟩ + t⁴‖Δa‖²/4 ≥ 0, so it is sound. It also subsumes the old "Δv = Δa = 0" strut case, so the hypothesis is weaker than in Phase 1 and the theorem is **stronger**.
- **Edge case D = 1 (n = 2, 3):** every pair is both a strut and a cable, and the disjuncts force Δv = Δa = 0 on all pairs. The hypotheses are then unsatisfiable, consistent with h 2 = 1 (`plateau_sharp_at_two`).
- **Non-vacuity, relative:** setting a ≡ 0 recovers *exactly* the hypotheses of `Tensegrity.collective_linear_release_h_eq_top`. The strut condition collapses to ⟨Δp,Δv⟩ ≥ 0; the cable condition collapses to < 0 ∨ Δv = 0, since ‖Δv‖² < 0 is impossible. So the theorem is a strict generalisation of the existing, non-vacuous release theorem. It also covers any minimiser with a strictly free point (v supported on that point, a = 0).
- **Docstring claim** "c₄ > 0 if a is non-constant, else c₂ > 0" is correct: c₄ = Σ‖Δa‖²/4; when a is constant, c₂ = Σ‖Δv‖².

**`exists_second_order_blocking_stress_of_isMinimiser`** (n ≥ 2, **no `h n < ⊤`**).
- **Hypothesis:** a unilateral first-order flex. Bilateral flexes are the special case.
- **Conclusion:**
  - symmetric s, c ≥ 0;
  - s supported on v-tight unit struts, c on v-tight diametral cables;
  - Σ_{A×A} c = 2;
  - per-vertex equilibrium;
  - **virial Σ s = 2·diam²** (a bonus over the Phase 1 statement, consistent with equilibrium);
  - Σ s‖Δv‖² ≤ Σ c‖Δv‖².
- **Edge case n = 2, D = 1:** satisfiable with s = c = 1 on the pair (Σ s = 2 = 2D²).
- Setting v ≡ 0 recovers `Tensegrity.exists_equilibrium_stress_of_isMinimiser` (scalar virial only), so the theorem is non-vacuous.
- **Attribution: VERIFIED.** The docstring states the stress (s, c) depends on v: "second-order duality, NOT universal prestress stability".

**`isUnitSaturated_of_isMinimiser_of_h_lt_top`** (n ≥ 3, `h n < ⊤`).
- The proof is literally `(minDiam_lt_succ_iff (by omega)).1 (minDiam_lt_succ_of_h_lt_top hn hh) A hA`.
- The docstring says "Immediate 2-line corollary of `minDiam_lt_succ_iff` and `minDiam_lt_succ_of_h_lt_top`". **VERIFIED.**

**Note (non-blocking)**
- **N5.1.** "Formalizes the v-dependent second-order duality of Connelly & Whiteley (1996)" slightly overstates. Connelly–Whiteley characterise second-order rigidity of tensegrities with fixed member lengths; this theorem is the analogous non-improvability certificate for the diameter-minimisation problem. Suggest "a v-dependent analogue of Connelly–Whiteley (1996, SIAM J. Discrete Math. 9) second-order duality". Also add the full title: "Second-order rigidity and prestress stability for tensegrity frameworks".

## 6. Sanitization and spec v3 sanity — PASS WITH NOTES [V]

**Spec v3 versus my v2 re-audit.**

| Item | Status | What v3 now specifies |
|---|---|---|
| B1 | Resolved | Box B = 10; HiGHS default tolerances; iterated σ-capped completion with σ restricted to undecided edges and cone constraints on all edges; τ_σ = 1e-6 primary; (B, τ_σ) stability grid; `n_fractional_sigma` replaces `v_bound_active`; ds → ipm → ds(presolve off) → `solver_unknown`. |
| B2 | Resolved | One rule. Anchor = longest tight cable, lexicographic tie-break, pin only its 2 endpoints. Minimum-L1 LP with (Gv)_e ≥ 1 on E⁺. `kkt_anomaly` branch. `|M_canon|` labelled convention-dependent. The pinned LP is feasible, because a tight cable's relative velocity is perpendicular to it, so pinning is a pure gauge fix. |
| B3 | Resolved | nullity = max(0, 2\|S₁\| − rank − 3) via full SVD, including m_tight = 0. Deterministic test set: basis plus 1000 directions from `default_rng(20261201)`, labelled `[E]` incomplete. Two-stage LP with explicit tight supports, L∞ equilibrium ≤ 1e-9, maximise μ*(w). |
| m1 | Resolved | Exact `Fraction(1, 10**k)` ladder. |
| m2 | Resolved | `[V]` certificate requires a single ε satisfying both conditions. |
| m3 | Resolved | Orientation u_ij = (p_i − p_j)/‖p_i − p_j‖. |
| m4 | Resolved | Exposure disclosure present. |

**New notes on v3 (non-blocking; the spec is already sealed, so record these as reporting caveats in Part B).**
- **N6.1 (interpretive).** Stage 3 builds `W_test` from `ker(R_norm(G_tight)) ∩ se(2)^⊥` on all of S₁, even when |E⁺| > 0. Such a direction w can have (Gw)_e < 0 on some e ∈ E⁺, i.e. it closes an openable strut or lengthens a cable. That w is then **not an admissible unilateral flex**, so the Tensegrity2 hypotheses do not apply to it. Part B should report μ* < 0 counts **split by admissibility**: test whether (Gw)_{E⁺} ≥ 0 for w or for −w, noting that μ*(w) = μ*(−w). It should not read every μ* < 0 as a release candidate.
- **N6.2 (normalisation).** The spec uses Σ_{unordered e} c_e = 2, while the theorem uses Σ_{ordered} c = 2, i.e. Σ_{unordered} = 1. This is a factor of 2 on μ*: the sign is unaffected, but magnitudes are not directly comparable.

**Leak scan** (local paths, emails, dispatch/task/session/terminal IDs, tokens, usernames).

| File | Result |
|---|---|
| `docs/debates/cycle17_abduction_debate.md` | **clean** |
| `docs/specs/cycle17_h4a_jamming_spec.md` | **clean** |
| `docs/verifications/cycle17_phase1_opus_audit.md` | **clean** (only a relative `<local-audit-dir>/c17_phase1_opus/` reference, no home path) |
| `Erdos103/SecondOrderBounds.lean`, `Erdos103/Tensegrity2.lean` | **clean** |
| `docs/RESEARCH_PROTOCOL.md` (modified in this commit) | **leaks**, see S6.1 |

- **S6.1 (outside the three named docs, but in this commit's diff).** I7.d leaks in `docs/RESEARCH_PROTOCOL.md`:
  - **Added by `cf11a38`:** dispatch IDs (`[redacted per I7.d]`) and terminal IDs (`[redacted per I7.d]`).
  - **Already present before this commit:** a local home path plus Orchestrator project ID (line 18), an arXiv endorsement code (line 41), and a third-party personal email address (line 43).
  - Recommend redacting before any public push or release, and running `assay lint --git-history --strict-repo`.
- **S6.2 (authorship, I7.b).** `docs/verifications/cycle17_phase1_opus_audit.md` reproduces my Phase 1 report verbatim in lines 1–289; the diff confirms only an append. However, an appended addendum headed "Addendum — Focused Re-Audit of v2 & Final Pre-Seal v3 Resolution (Opus, `xhigh`)" contains a Lead-authored "Exact Resolution Applied in v3" column. Its content is accurate and matches what I verified above. But the "(Opus, xhigh)" heading attributes the v3-resolution claims to the verifier before I had verified them. Relabel it as "Lead summary", and archive my v2 re-audit and this Phase 2 report as separate files.

## Open items
- None for Part A. Part B (H4a census) is pending; apply notes N6.1 and N6.2 when interpreting Stage-3 output.
