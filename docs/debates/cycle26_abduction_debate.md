# Cycle 26 Abduction Debate — Hurwitz–Blaschke Support Harmonics, Polycrystalline Quotient Bounds, Catch-22-Free Stiemke/Connelly Cores & Micro-Odd Packing

**Branch:** `research/cycle26` (base `e7c36b6105aa24f94154033eb0f5fb4ac41b06e4`)  
**Protocol:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` Rule 1) with Carbon High (`gemini-4-carbon-high`, fresh uncontaminated session).  
**Holdout Accounting:** `confirm_peeks = 1` unchanged; `experiments/results/cycle19_witnesses_and_coords.json.gz` never opened or stat-probed; `N_CONFIRM` untouched.

---

## 1. Stage 1 — Raw Verified Facts Sent (Zero Anchoring)

Only raw verified facts through Cycle 25 (`e7c36b6`) were supplied to Carbon High:
- `49` `sorry`-free Lean 4 modules in `Erdos103/` (`7,597`-job clean build, standard axioms only), including Cycle 25's 3 audited modules (`BulkCrystallinityAndDefectScaling`, `AntipodalReleaseAndArchObstructions`, `ChiralWidthAndSymmetryObstruction`).
- Cycle 25 Track 2 independently verified outputs (Codex `PASS WITH CAVEATS`):
  - **Arm 25A-1:** `Gate 25A-Diag = Branch 4`; `any_norm_lp_failure == False` on all 7 baselines; `217_c0` certified (`Branch Ib`, `n_v_rigid = 208`, `rank = 413`, `9` mobile); `506_freshwin` passed `probe_norm_pre` (`4` passes, `492` vertices), failed `gn0`, peeled `[127, 371]` in `peel_pre` then hit `eplus_failed_eplus_cap` (`14/16` Step-7 mobile); 4 large baselines (`697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win`) hit `max_passes = 20` (`failed_eplus_cap`) with `256`–`1,146` surviving vertices (`1261_uncon_win` converged `gn0` and still hit `20`-pass cap with `1,057` vertices).
  - **Arm 25B:** `Gate 25B = Branch 4` (`CLIFF_NARROWED_1573_0230_to_0250`); new best `n = 697` (`c_40 = 0.30590082`, `G1 × D0`) and `n = 1573` (`c_40 = 0.23577492`, `G1 × D0`; `0.23535659`, `G1 × D1`); large-amplitude constant-width Reuleaux seeds `s6/s7/s8` (`α_3 ∈ {0.030, 0.040, 0.045}`) scored `c_40 ∈ [-0.408, +0.070]`; all 10 unconstrained packings had normal-arc support `odd_fraction ∈ [0.98836, 0.99996]` (`|h_3|, |h_5| ~ 10^{-3}–10^{-1}`, `|h_2|, |h_4|, |h_6| ~ 10^{-4}–10^{-3}`), whereas `$D_6$` `1483_d6_c22win` had `odd_fraction = 0`.
  - **Arm 25C:** `Gate 25C = Branch 2` (`VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]`); exact big-int `IsPocketSwitchFamily` + `|Aut_int(E)| = 1` realizations at `217_c0` (`k = 3`, `8/8` pairwise non-congruent) and `506_freshwin` (`k = 6`, `64/64` independently enumerated and proved pairwise non-congruent by exact full distance multisets).

---

## 2. Stage 1 — Carbon High Unanchored Discoveries & Competing Hypotheses

Inspecting the repository read-only, Carbon High uncovered **7 first-hand mathematical and code mechanisms (`F26-1`–`F26-7`)**:

1. **`F26-1` (Strong LP Duality Catch-22):** `linprog_highs` uses `primal_feasibility_tolerance = 1e-9` while `_iterative_eplus_strip_norm` dropped edges at `z_drop = 1e-10` ($10\times$ below solver tolerance). By exact LP duality between `res1` (`t_sum = min ||Mw||_1`) and primal stripping, any unpolished float64 input with `t_sum > 2e-10` mathematically forces `E_+ = E_init` on Pass 1, shattering valid cores.
2. **`F26-2` (Pre-Strip `gn0` Bystander Stall):** Running 100-digit `gn0` before stripping on unfiltered `gap <= 1e-8` injected $29$–$100+$ zero-stress accidental near-contacts into an overdetermined nonlinear system with `max_drops = 12`.
3. **`F26-3` (`2e-7` Pool Truncation + `O(D)` Wavefront Depth):** Dropping `(2e-7, 1e-6]` edges created hypostatic retry graphs (`-294` edges on `1483_uncon_c24win`), while equalized unit row norms caused box-bounded cascades to peel $O(1)$ lattice hop per pass across diameter $D \in [23, 40]$, exhausting `max_passes = 20`.
4. **`F26-4` (`506_freshwin` `[127, 371]` Anatomy):** Vertex `127` has `5` active struts in `E_act(1e-6)` (`rho = 0`, geometrically caged — degree `<= 2` only in LP-selected `E_stress_0`), while vertex `371` (`antipodal_pi_perp`, `rho_lo = 0.01293`) is an unstressed/weakly-stressed `180°` midpoint arch.
5. **`F26-5` (Exact Blaschke–Fourier–Oler Law):** Combining `SharpOler` with the support-function isoperimetric Fourier identity yields
   $$c_n + \delta_B + \frac{4}{D}\sum_{k \ge 2}(k^2 - 1)\|\hat{h}(k)\|^2 \le \frac{\sqrt{3}}{2} + O(D^{-1}).$$
   Even modes enter *linearly* in directional width $w(\theta) \le D$ (`2‖h_hat(2k)‖ ≤ δ_B`), suppressing them to $O(10^{-4})$, while odd modes cancel in width and pay only quadratic area loss. Scaling proportional Reuleaux perturbations $|\hat{h}(3)| = (\beta_3/2)D$ incurs a linearly diverging defect penalty $-8\beta_3^2 D$ (`-0.45, -0.58, -0.67` for `s6` at `n = 697, 1165, 1573`, matching observed `c_40` to two decimals).
6. **`F26-6` (`2×2` SLTP Factorial Code Causes):** Unpinned `G0` saturates $\mathfrak{se}(2)$ nullspace rotations inside $[-r, r]^{2n}$; `D1` halves $r$ even on *accepted* improving steps whenever $0 < \rho < 0.25$; all `4/4` `D0` disqualifications actually reached `r < 10^{-9}` and failed solely from missing `presolve=False` fallback; smooth LSE polish (`beta = 200`) improved only `1/60` runs.
7. **`F26-7` (Arm 25C Scope & Quotient Gap):** Exact `8/8` (`217`) and `64/64` (`506`) near-minimiser families do not prove global minimality $D_0 = D(n)$, and `2^3 = 8 < 2*37 = 74`, `2^6 = 64 < 2*61 = 122` make the worst-case `2|E|` quotient vacuous unless sharpened via `|Aut(E)|` or crystallographic `A_2`-grain pigeonhole (`≤ 12`).

**Competing Hypotheses Generated:**
- Cluster A: `H26-A0` (sub-tolerance LP duality Catch-22), `H26-A1` (pre-strip bystander overdetermination), `H26-A2` (`O(D)` wavefront depth), `H26-A3` (`2e-7` pool truncation), `H26-A4` (unstressed bracing vs `180°` midpoint bridges), `H26-A5` (intrinsic collective hypostaticity & second-order Connelly prestress stability).
- Cluster B: `H26-B0` (passive lattice aliasing + cable width-pinning), `H26-B1` (Blaschke–Fourier–Oler quadratic penalty), `H26-B2` (active unit-scale micro-odd boundary accommodation), `H26-B3` ($\mathfrak{se}(2)$ gauge saturation), `H26-B4` (`D0`/`D1` trust-radius defect), `H26-B5a/b` (unbowed planar trapping vs genuine arithmetic shell trough at `1573`).
- Cluster C: `H26-C0` (kinetic vacancy trapping / sparse commensurate uniqueness), `H26-C1a/b` (persistent continuous/discrete interior pockets), `H26-C2` (hull-varying boundary terraces), `H26-C3` (detached-`371` suboptimality on `506_freshwin`).

---

## 3. Stage 2 — Lead Cross-Challenges, Adversarial Catches & Converged Resolution

1. **Challenge 1 (`Track 26-1A` — Direct Single-Partition Hurwitz–Blaschke Without Private `WidthPartition`):**
   - *Resolution (`S2-Catch-2`, `S2-Catch-3`):* Confirmed `sum_widthPartition_odd_deficit_le` is private in frozen `CircularityAndWidthStability.lean`, while `cyclicPoly_edge_angles_public`, `supportFun`, `two_mul_polyArea_eq_shoelace`, and `integral_inner_uVec_sq_sub_tVec_sq` are all public in `HullDefectScaling.lean`. Proving Hurwitz–Blaschke directly on the single edge-angle partition $\alpha$ is ~150 lines shorter, covers ALL `k ≥ 2` (even and odd simultaneously), requires **zero Steiner-centroid centering** (since $(±1)^2 - 1 = 0$), and yields the exact Fejér–Barbier constant `2 * ‖supportFourierCoeff P (2 * k)‖ ≤ D - polyPerim P / π` via a `Complex.arg`-free unit-complex kernel.
2. **Challenge 2 (`Track 26-1B` — Generalizing `12`-Fold Quotient to `12 * g`-Fold Polycrystalline Quotient):**
   - *Resolution (`S2-Catch-4`–`S2-Catch-6`):* Proved `(unitTriangles D).card + 3 ≤ 2 * D.card` unconditionally for all unit-separated `D` (`3 ≤ D.card`), weakening the pigeonhole threshold to `2 * n - 2 ≤ |T_1(K_0)| + |⋃_j T_1(K_j)|` (`g = 1` recovers `12 * h n` at `n - 1 ≤ |T_1(K_0)|`) via an elementary injection into `Fin g × Fin 12` using the 12 ordered `a2Lattice` unit-triangle basis pairs and centroid invariance (`zero c_E ∈ L` assumption). `hullIsoCard E` uses `Fintype (Equiv.Perm E)` cleanly; Lead pre-seal audit fixed the signature to reuse `Defs.IsTriangularLatticeSubset`, exact `IsPocketSwitchFamily A B sz F`, and `ℕ∞` return type matching `PocketSwitchMultiplicity.lean`.
3. **Challenge 3 (`Track 26-1C` — `Trap 1` Dichotomy & Virtual Length-2 Midpoint Contraction):**
   - *Resolution (`S2-Catch-7`):* Exact dichotomy (collinear `deg ≤ 2` ⇒ `4 ≤ finrank subBilateralFlex` vs non-collinear `deg = 2` ⇒ zero incident equilibrium stress) and 3-part virtual length-2 midpoint contraction equivalence (strict positive equilibrium stress bijection with `s_virt = s / 2`, exact `finrank` drop by `+1`, and exact `E_+ = ∅` unilateral equivalence via midpoint velocity lift `v(p) = (v'(q₁) + v'(q₂)) / 2`).
4. **Challenge 4 (`Track 26-2` — Zero-Warning HiGHS Fix, Connelly Hessian Sign & Scale Alignment):**
   - *Resolution (`S2-Catch-1`, `S2-Catch-8`):* Live SciPy 1.18.1 probe revealed `"threads": 1` caused ~19,880 of Cycle 25's 19,892 warnings plus a stateful HiGHS abort risk; deleted `"threads"` everywhere, pinned `"run_crossover": "off"` solely to `highs-ipm` with a surgical single-message regex filter so `warnings.simplefilter("error")` passes with `co_nit == 0`. Verified exact reduced Connelly quadratic form $Q_\omega(v) = \sum_{c\in C}\frac{\omega_c}{D}\|v_i - v_j\|^2 - \sum_{s\in S}\omega_s\|v_i - v_j\|^2$ against `Tensegrity2.lean` L35 and Virial rotational zero-mode identity $Q_\omega(v_{\mathrm{rot}}) = 0$. Lead pre-seal audit also aligned the exact 9-target roster (`217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win`, `c25_winner_697`, `c25_winner_1573`), exact bowing `κ ∈ {0.004, 0.005, 0.007}`, unit-scale micro-odd amplitudes `target_h3 ∈ {0.025, 0.050}`, and true `c_n`-scale `Gate 26C` thresholds (`0.295` control on `697`; `0.250` cliff threshold on `{1165, 1395, 1573}`).

---

## 4. Converged Cycle 26 Execution Decision

- **Track 26-1 (Lean 4 Formalization):** Implement all 3 self-contained `sorry`-free modules (`6` defs + `14` theorems, `0`-line diff on all `49` frozen modules) locked in [cycle26_lean_blueprint.md](../specs/cycle26_lean_blueprint.md).
- **Track 26-2 (Sealed Computational Audit):** Implement and execute `experiments/audit_c26_stiemke_connelly_pockets.py` strictly per [cycle26_stiemke_connelly_pockets_spec.md](../specs/cycle26_stiemke_connelly_pockets_spec.md) after independent Codex `gpt-6.2-sol xhigh` Phase 1 specification sign-off.
