# Cycle 21 Track 2 — Pre-Registered Specification (`v1`): 120-Digit & Weyl/Farkas-Certified Exact Stage-2 Closure of `[U]` #8 on `C16 n=697 a2_disk_02` (`c2`) & `H3` Micro-Gap Symmetry Audit

- **Spec ID:** `cycle21-u8-697-exact-stage2-v1`
- **Branch:** `research/cycle21`
- **Co-Sealed Authoritative Script:** `experiments/audit_c21_u8_697_exact_stage2.py` — committed in the **same pre-execution git seal commit (`assay I4.a`)** alongside this audited specification prior to first execution on `697 c2` or writing `experiments/results/cycle21_u8_697_exact_stage2*`. The co-sealed script is authoritative for internal search plumbing (barrier schedule, step damping), while **every certification inequality, decision threshold, and classification rule is pinned verbatim in this spec**.
- **Companion Lean 4 Tracks:**
  - Track 1A: `Erdos103/UnitContactAndDegreeBounds.lean`
  - Track 1B: `Erdos103/UnconditionalCablesAndHullConstants.lean`
  - Track 1C: `Erdos103/WeylEquidistributionAndCavities.lean`

---

## 0. Strict Exposure Isolation, Pre-Seal Ban & Hygiene Upgrades (`assay I4.a`, `I5.c`, Fixes `C1, C3, C4, C5`)

1. **File-Level Zero `N_confirm` Isolation (`C5` upgrade):**
   - The script reads **ONLY** `experiments/results/cycle20_u8_highprec.json` and `experiments/results/cycle20_u8_highprec_coords.json.gz`.
   - `experiments/results/cycle19_witnesses_and_coords.json.gz` (which contains `N_confirm` coordinates) is **never opened**!
   - `confirm_peeks` remains **`1`**.
2. **Pre-Seal Execution Ban on Target (`697 c2`):**
   - ZERO pilot, tuning, or smoke-test runs of `audit_c21_u8_697_exact_stage2.py` are permitted on `C16_n697_a2_disk_02` (`c2`) prior to the pre-execution git seal commit (`assay I4.a`).
   - All pre-seal script development and `--smoke-test` verification use strictly **`C15_n217_a2_reul3_1` (`c0`)** from `cycle20_u8_highprec_coords.json.gz` (already closed in Cycle 20 as Outcome 3 with `E+ = ∅`, `rank = 413`, `|S₁| = 208`, `m = 478`).
3. **Run Accounting & Metadata (`C4` upgrade):**
   - Record `timestamp_utc_start`, `timestamp_utc_end`, `elapsed_sec`, `run_counter = 1`, and SHA-256 hashes of the spec, script, both Cycle 20 input files, and the Cycle 21 certificate archive.
4. **Disclosed Input Context (`assay I4.a`):**
   - Persisted `697 c2` in `cycle20_u8_highprec_coords.json.gz` already passed all 6 Cycle 20 qualification gates (independently verified by Opus Phase 2B at `Q = 10^85`): `|S₁| = 684`, `13` strictly interior rattlers (`clearance ≥ 5.009e-6`), `1671` active struts + `53` active cables (`m = 1724`), `max_active_err = 1.0000e-75`, exact equilibrium stress `ω₀ ≥ 0` (`1206` positive, `518` zero, `min ω₀_supp = 2.52e-9`, residual `7.286e-85`), and float64 SVD `rank = 1365 = 2*684 - 3` (`σ_{1365} = 3.47e-3`, gap `1.35e12`).
   - Cycle 20 Stage 2 returned `solver_unknown` across all float64 HiGHS variants because `δ* ≈ 1.7e-10` fell below float64 LP tolerances.

---

## 1. Exact Mathematical Formulation & Dual Operators on Persisted `697 c2`

Load `s1_verts` (`k = 684`), `core_active_struts` (`ns = 1671`), `core_active_cables` (`nc = 53`, `m = ns + nc = 1724`), `pts_hp_str` (`P_hp`, promoted at `mp.dps = 120`), and exact Gate-6 integers `xs_int_str, ys_int_str` at `Q = 10^85` (`P_rat := (xs / Q, ys / Q)`).

Define the **exact unit-normalized core equilibrium operator** $M_{\text{unit}}(P) \in \mathbb{R}^{2k \times m}$ (`1368 × 1724`) and its transpose $G_{\text{unit}}(P) = M_{\text{unit}}(P)^T \in \mathbb{R}^{m \times 2k}$ using the **exact C19/C20 sign convention**:
- For strut $e = (i, j)$ ($s_e = +1$, $u_e = (p_i - p_j) / \|p_i - p_j\|_2$):
  - Column $e$ of $M_{\text{unit}}$ has $-u_e$ at $i$ and $+u_e$ at $j$ (equivalently row $e$ of $-G_{\text{unit}}$ has $-u_e$ at $i$ and $+u_e$ at $j$, so $(G_{\text{unit}} v)_e = \langle u_e, v_i - v_j \rangle \ge 0$ means strut $e$ is non-shortening!).
- For cable $e = (i, j)$ ($s_e = -1$, $u_e = (p_i - p_j) / \|p_i - p_j\|_2$):
  - Column $e$ of $M_{\text{unit}}$ has $+u_e$ at $i$ and $-u_e$ at $j$ (so $(G_{\text{unit}} v)_e = -\langle u_e, v_i - v_j \rangle \ge 0$ means cable $e$ is non-lengthening!).

Also define the **exact raw-difference operator** $M_{\text{raw}}(P_{\text{rat}}) \in \mathbb{Q}^{2k \times m}$ (`-dx` on struts, `+dx` on cables, with $G_{\text{raw}}(P_{\text{rat}}) = M_{\text{raw}}(P_{\text{rat}})^T$); since every edge length $d_e > 0$ (`d_e = 1 + O(1e-75)` on struts, `d_e = D + O(1e-75)` on cables), $\omega_{\text{unit}, e} = d_e \omega_{\text{raw}, e}$ is a **strictly positive diagonal rescaling** preserving $\ker M$, nonnegativity, strict support, and $E^+ := \{e : \exists v \in \mathbb{R}^{2k},\ G_{\text{unit}} v \ge 0 \land (G_{\text{unit}} v)_e > 0\}$ identically!

### 1.1 Exact Cokernel Identity (`se(2) ⊆ ker(M_unit(P)^T)`)
For every edge $e = (i, j)$, its column in $M_{\text{unit}}(P)$ has equal and opposite forces $\pm u_e$ parallel to $p_i - p_j$, so:
- Net force $\sum_i f_{i,x} = 0$, $\sum_i f_{i,y} = 0$;
- Net torque $\sum_i (p_{i,x} f_{i,y} - p_{i,y} f_{i,x}) = \pm (p_i - p_j) \times u_e = 0$ identically in $\mathbb{R}$!
Hence the 3-dimensional rigid-motion space $\mathfrak{se}(2) = \operatorname{span}\{\tau_x, \tau_y, \rho_P\}$ (verified $\dim = 3$ via 3 non-collinear core vertices with exact `Fraction` non-zero `det2`) satisfies $\mathfrak{se}(2) \subseteq \ker(M_{\text{unit}}(P)^T)$, forcing $\operatorname{rank}(M_{\text{unit}}(P)) \le 2k - 3 = 1365$.

---

## 2. Solver-Independent Certification Rules (Zero Unverified Float64 Decisions)

### 2.1 Bit-Exact Integer + `mpmath.iv` Weyl Certification of `rank = 2k - 3` and `σ_{2k-3}(M_unit) ≥ σ_low > 0`
Let $r_{\max} = 2k - 3$ (`1365` for `697 c2`; `413` for `217 c0` smoke test).
1. Compute float64 reduced SVD of `M_f64`: $U \in \mathbb{R}^{2k \times r_{\max}}$, $V \in \mathbb{R}^{m \times r_{\max}}$.
2. Quantize at fixed power-of-two scale $Q_0 = 2^{26}$: $\hat{U} = \operatorname{round}(Q_0 U)$, $\hat{V} = \operatorname{round}(Q_0 V)$, $\hat{M} = \operatorname{round}(Q_0 M_{\text{f64}})$ (exact integers!).
3. Compute the exact integer matrices $\hat{G}_U = \hat{U}^T \hat{U}$, $\hat{G}_V = \hat{V}^T \hat{V}$, and $\hat{A} = (\hat{U}^T \hat{M}) \hat{V}$ **bit-exactly** (using 13-bit limb-split integer products so every float64 intermediate sum is exact integer `< 2^52`, verified on random probe rows against pure Python big-`int`!).
4. Compute rigorous upper bounds via Gershgorin / Frobenius norms in `mpmath.iv` (`dps = 120`):
   - $\epsilon_U := \|Q_0^{-2} \hat{G}_U - I_{r_{\max}}\|_F$ $\implies$ $u_{\max} := \sqrt{1 + \epsilon_U} \ge \|Q_0^{-1} \hat{U}\|_2$;
   - $\epsilon_V := \|Q_0^{-2} \hat{G}_V - I_{r_{\max}}\|_F$ $\implies$ $v_{\max} := \sqrt{1 + \epsilon_V} \ge \|Q_0^{-1} \hat{V}\|_2$;
   - $\eta_M := \|M_{\text{unit}}(P) - Q_0^{-1} \hat{M}\|_F$ summed directly in `mpmath.iv` across ONLY the $4m$ nonzero entries (evaluated on **both** $P_{\text{hp}}$ and $P_{\text{rat}}$!).
   - Lower-bound $\sigma_{\min}(Q_0^{-3} \hat{A})$ rigorously via the **Gershgorin / Ostrowski lower bound** on $A := Q_0^{-3} \hat{A}$:
     $$\sigma_{\min}(A) \ge \min_{1 \le j \le r_{\max}} \left( |A_{jj}| - \frac{1}{2}\sum_{i \ne j}(|A_{ij}| + |A_{ji}|) \right) =: \alpha_{\text{Gersh}}$$
     (by Fan–Hoffman / Johnson's symmetric-part bound $\sigma_{\min}(A) \ge \lambda_{\min}(\frac{1}{2}(A + A^T))$ when $A_{jj} > 0$, plus Gershgorin on $\frac{1}{2}(A + A^T)$: $\lambda_{\min}(\frac{1}{2}(A + A^T)) \ge \min_j (A_{jj} - \frac{1}{2}\sum_{i \ne j}|A_{ij} + A_{ji}|)$!).
5. By Weyl's singular-value inequality and submultiplicativity $\sigma_{\min}(U_0^T M V_0) \le \|U_0\|_2 \sigma_{r_{\max}}(M) \|V_0\|_2$:
   $$\sigma_{\text{low}} := \frac{\alpha_{\text{Gersh}} - u_{\max} \eta_M v_{\max}}{u_{\max} v_{\max}} \le \sigma_{r_{\max}}(M_{\text{unit}}(P))!$$
   Require $\sigma_{\text{low}} > 0$ strictly (expected $\approx 3.4 \times 10^{-3}$ on `697 c2`).
6. **Consequence (Exact Orthogonal Projection Bound):** Once $\sigma_{\text{low}} > 0$ is certified, $\operatorname{rank}(M_{\text{unit}}(P)) = 2k - 3$ **exactly**, $\operatorname{range}(M_{\text{unit}}(P)) = \mathfrak{se}(2)^\perp$, and for **every** $\omega^* \in \mathbb{R}^m$, $M_{\text{unit}}(P)\,\omega^* \in \operatorname{range}(M_{\text{unit}}(P))$ identically, so the exact orthogonal projection $\omega_{\text{true}} := \omega^* - M_{\text{unit}}(P)^+ M_{\text{unit}}(P)\,\omega^* \in \ker(M_{\text{unit}}(P))$ satisfies:
   $$\|\omega_{\text{true}} - \omega^*\|_\infty \le \|\omega_{\text{true}} - \omega^*\|_2 \le \frac{\|M_{\text{unit}}(P)\,\omega^*\|_2}{\sigma_{\text{low}}}.$$

### 2.2 Two-Precision Stage-2 Search & Exact Complementary Farkas Certification (`H3a` vs `H3b`)
- **Search Phase (`dps = 50`):**
  1. Construct a `dps = 50` orthonormal nullspace basis $Z \in \mathbb{R}^{m \times d_{\ker}}$ ($d_{\ker} = m - (2k - 3) = 359$ for `697 c2`; $65$ for `217 c0`) by 4 steps of scaled iterative refinement $Z \leftarrow Z - M_{\text{f64}}^+ (M_{\text{unit}} Z)$ from the float64 SVD right-nullspace basis $V_{\ker}$, achieving $\|M_{\text{unit}} Z\|_\infty < 10^{-45}$.
  2. Solve the **maximum-minimum strictly positive stress problem** on the affine nullspace $\omega(y) = \omega_0 + Z y$ (`dps = 50`):
     $$\max_{y \in \mathbb{R}^{d_{\ker}},\ \delta \in \mathbb{R}} \delta \quad\text{s.t.}\quad \omega_e(y) \ge \delta\ (\forall e),\quad \sum_{e \in A_c} \omega_e(y) = 1$$
     via a self-contained damped primal-dual log-barrier / Newton solver (with exact line search keeping $\omega_e - \delta > 0$, pushing barrier $\mu \to 10^{-30}$).
  3. **Branch Detection:**
     - **If $\delta^* > 10^{-25}$ (candidate `H3a`, $E^+ = \emptyset$):** Promote $\omega^*$ to `dps = 120`, run 10 steps of 1-vector scaled iterative refinement $\omega^* \leftarrow \omega^* - M_{\text{f64}}^+ (M_{\text{unit}} \omega^*)$ (renormalizing $\sum_{c} \omega_c = 1$), compute rigorous interval upper bound $R_{\text{hi}} \ge \|M_{\text{unit}}(P) \omega^*\|_2$ in `mpmath.iv` (`dps = 120`) on **both** $P_{\text{hp}}$ and $P_{\text{rat}}$, and verify:
       $$\delta_{\text{cert}} := \min_{1 \le e \le m} \omega^*_e - \frac{R_{\text{hi}}}{\sigma_{\text{low}}} > 0 \quad\text{and}\quad R_{\text{hi}} < 10^{-90}!$$
       Also verify the exact `Fraction` equilibrium residual on $P_{\text{rat}}$ (`ω_raw_rat` rounded to `10^-100`) confirms $\min_e \omega_{\text{true}, e} > 0$ on $P_{\text{rat}}$!
     - **If $\delta^* \le 10^{-25}$ (candidate `H3b`, $E^+ \neq \emptyset$):** Extract the dual barrier multipliers $\lambda \ge 0$ (which satisfy $Z^T \lambda \approx 0 \implies \lambda \in \operatorname{range}(G_{\text{unit}})$!) to reconstruct a candidate aggregate unilateral flex velocity $v \in \mathbb{R}^{2k}$ (`G_unit v ≈ λ ≥ 0`, strictly positive on $E^+_{\text{cand}} = \{e : \lambda_e > 10^{-18}\}$). Refine $v$ in `dps = 120` onto $\{G_{\text{unit}, e} v = 0\ \forall e \notin E^+_{\text{cand}}\}$ and round to an **exact rational vector $v_{\mathbb{Q}} \in \mathbb{Q}^{2k}$** checking in pure `Fraction` arithmetic on $G_{\text{raw}}(P_{\text{rat}})$:
       - $(G_{\text{raw}}(P_{\text{rat}}) v_{\mathbb{Q}})_e \ge 0$ for ALL $1724$ active edges, AND
       - $(G_{\text{raw}}(P_{\text{rat}}) v_{\mathbb{Q}})_e > 0$ for every $e \in E^+_{\text{cert}}$ (`|E^+_cert| ≥ 1`)!
       Concurrently, run the `dps = 50 → 120` barrier solver restricted to the complementary subset $E \setminus E^+_{\text{cert}}$ to certify $\omega_{\text{sub}} > 0$ strictly on $E \setminus E^+_{\text{cert}}$ (`min ω_sub - R_sub / σ_low > 0`), yielding a **100% solver-independent exact complementary Farkas partition** $(E \setminus E^+_{\text{cert}},\ E^+_{\text{cert}})$!
       Then immediately run:
       1. Exact `Fraction` (`Q = 10^85`) all-pairs full-`n` linear release certification across $\varepsilon \in \{10^{-2}..10^{-30}\}$ (lifting rattlers by zero since all 13 rattlers have clearance $\ge 5.0 \times 10^{-6}$!), checking Outcome 2 (`converted_to_first_order_flex [V]`);
       2. If linear release does not certify (e.g., if `E+` fails to release at $O(\varepsilon)$ due to $O(\varepsilon^2)$ transverse curvature), run Stage-3 SVD on $E \setminus E^+_{\text{cert}}$ (spectral gap $\ge 10^6$, 100-digit nullspace `< 1e-55`) + Cycle 20's decoupled bounded-$a$ second-order LP (`a ∈ [-2, 2]`, `default_rng(20261202)`) + exact `Fraction` quadratic ladder across $t \in \{10^{-2}..10^{-15}\}$!

---

## 3. Pre-Registered Mutually Exclusive & Exhaustive Classification for `C16 n=697 a2_disk_02` (`c2`)

Evaluated in exact order on the persisted Cycle 20 `697 c2` configuration:

1. **`certified_first_order_rigid_core_H3a ([V]-cert-rank-stress / [E-hp] basin):**
   - Weyl certificate passes ($\sigma_{\text{low}} > 0$, certifying exact $\operatorname{rank}(M_{\text{unit}}) = 1365$, $\operatorname{nullity}_{\text{bilateral}} = 0$), AND
   - Strictly positive stress certificate passes on **both** $P_{\text{hp}}$ and $P_{\text{rat}}$ ($\delta_{\text{cert}} = \min_e \omega^*_e - R_{\text{hi}} / \sigma_{\text{low}} > 0$ with $R_{\text{hi}} < 10^{-90}$, mathematically proving $E^+ = \emptyset$ by Gordan/Farkas duality!).
   - **Closure of `[U]` #8:** Matches Cycle 20 Outcome 3 (`true_local_min_first_order_rigid_core`) and confirms **`H3a`** (ultra-thin prestress rigid core).
2. **`certified_first_order_flex_release_H3b ([V]):`**
   - Exact rational velocity $v_{\mathbb{Q}}$ certifies $E^+_{\text{cert}} \neq \emptyset$ on $G_{\text{raw}}(P_{\text{rat}})$, AND an exact `Fraction` (`Q = 10^85`) full-$n$ all-pairs non-congruent release certificate (`max_e * min0 <= max0 * min_e`, `sq_e * min0 != sq0 * min_e`) verifies at some $\varepsilon = 10^{-k}$ ($k \in \{2..30\}$).
   - **Closure of `[U]` #8:** Matches Cycle 20 Outcome 2 and confirms **`H3b`**.
3. **`certified_E_plus_second_order_rigid_H3b ([E-hp]):`**
   - Complementary Farkas partition certifies $E^+_{\text{cert}} \neq \emptyset$ without exact linear release, Stage-3 SVD on $E \setminus E^+_{\text{cert}}$ passes spectral gap $\ge 10^6$ and 100-digit nullspace `< 1e-55`, and bounded-$a$ LP yields $\kappa^* \le 10^{-12}$.
4. **`certified_E_plus_second_order_saddle_H3b ([V] ladder / [E-hp] κ*):`**
   - Same as (3) with $\kappa^* > 10^{-12}$ AND an exact `Fraction` all-pairs verified consecutive pair $(t_k, t_{k+1})$ ($k \in \{2..14\}$) with strict $\rho^2$ decrease and $q \in [0.5, 2.0]\,\kappa^*(1 + 1/D^2)$.
5. **`inconclusive_exact_stage2 ([U]):`**
   - Otherwise (e.g., Weyl certificate fails $\sigma_{\text{low}} \le 0$, barrier solver fails to certify either `H3a` or `H3b`, or `E+ ≠ ∅` without a certified Outcome 2/3/4 witness).

---

## 4. Pre-Registered `H3` Micro-Gap Symmetry & Rigid-Patch Diagnostic (Descriptive)

On persisted `697 c2` (`dps = 120`, core $S_1$ of `684` vertices), measure and persist:
1. **Exact Global Core Symmetry Group $G(S_1) \le E(2)$:**
   - Center $S_1$ at its exact 100-digit centroid; test all candidate `E(2)` isometries (rotations & reflections mapping the `53` cable endpoints onto themselves within `1e-60`) across all `684` core vertices, recording exact group order $|G(S_1)|$, generators (e.g., $C_2$, reflection axis, $D_2$, $C_1$), and max coordinate symmetry residual (`< 1e-60` vs `> 1e-6`).
   - Check the orbit decomposition of the first quartet `{(340,392), (361,411), (395,439), (432,470)}` (`4.43804940370649588339e-8`) and second quartet `{(359,436), (362,408), (396,441), (403,436)}` (`1.5894033887e-7`) under $G(S_1)$.
2. **Rigid Equilateral-Triangle Patch / Parallel-Translation Anatomy:**
   - Decompose the `1671` core struts into edge-sharing equilateral-triangle (`K_3`) components (rigid $A_2$ domains); check whether the four `4.438e-8` struts bridge a **single pair of rigid $A_2$ domains** (parallel shear/translation across a grain boundary — explaining exact 20-digit equality even without global $D_2$ symmetry!) and whether `(359,436), (362,408), (396,441), (403,436)` lie along a second rigid-domain boundary.
3. **True Core Inactive Gap Spectrum (`C3` fix):**
   - Report true minimum inactive core strut gap (excluding active cables!) and true minimum inactive core cable gap (excluding active struts!).

---

## 5. Self-Contained Persistence (`assay I2.b`)
Save summary JSON to `experiments/results/cycle21_u8_697_exact_stage2.json` and 120-digit certificate payloads (`omega_cert_unit_str`, `omega_cert_raw_str`, any `v_rat_cert`, Weyl matrix error bounds, `H3` symmetry/patch tables) to `experiments/results/cycle21_u8_697_exact_stage2_certs.json.gz` (recording its SHA-256 in `meta`).
