# Cycle 21 Track 2 — Pre-Registered Specification (`v2`): 120-Digit & Weyl/Farkas-Certified Exact Stage-2 Closure of `[U]` #8 on `C16 n=697 a2_disk_02` (`c2`) & `H3` Micro-Gap Symmetry Audit

- **Spec ID:** `cycle21-u8-697-exact-stage2-v2` (resolves all Cycle 21 Phase 1 Opus `xhigh` blockers `T2-B1`–`T2-B5` and pins `P1`–`P6`)
- **Branch:** `research/cycle21`
- **Co-Sealed Authoritative Script:** `experiments/audit_c21_u8_697_exact_stage2.py` — committed in the **same pre-execution git seal commit (`assay I4.a`)** alongside this audited `v2` specification prior to first execution on `697 c2` or writing `experiments/results/cycle21_u8_697_exact_stage2*`. The co-sealed script is authoritative for internal search plumbing (barrier schedule, step damping, routing cutoffs), while **every certification inequality, decision rule, and evidence tag is pinned verbatim in this spec**.
- **Companion Lean 4 Tracks:**
  - Track 1A: `Erdos103/UnitContactAndDegreeBounds.lean`
  - Track 1B: `Erdos103/UnconditionalCablesAndHullConstants.lean`
  - Track 1C: `Erdos103/WeylEquidistributionAndCavities.lean`

---

## 0. Strict Exposure Isolation, Pre-Seal Ban & Hygiene Upgrades (`assay I4.a`, `I5.c`, Fixes `C1, C3, C4, C5`)

1. **File-Level Zero `N_confirm` Isolation (`C5` upgrade):**
   - The script reads **ONLY** `experiments/results/cycle20_u8_highprec.json` and `experiments/results/cycle20_u8_highprec_coords.json.gz`.
   - `experiments/results/cycle19_witnesses_and_coords.json.gz` (which contains `N_confirm` coordinates) is **never opened**.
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

## 1. Canonical Exact Realization `P_rat` & Sign-Pinned Operators (`P1`, `T2-B1`, `P6`)

1. **Single Canonical Rational Realization (`P1`, `P6`):**
   - Load `s1_verts` (`k = 684`), `core_active_struts` (`ns = 1671`), `core_active_cables` (`nc = 53`, `m = ns + nc = 1724`), `pts_hp_str`, and exact Gate-6 integers `xs_int_str, ys_int_str` at $Q = 10^{85}$.
   - Define the single canonical exact rational realization $P_{\text{rat}} := (\text{xs\_int} / Q,\ \text{ys\_int} / Q) \in \mathbb{Q}^{2n}$.
   - Assert programmatically at load time that `pts_hp_str` equals `P_rat` identically (`Fraction(s) == Fraction(x_int, 10**85)` for all $2n$ coordinates, matching Cycle 20 Phase 2B `strings_consistent`). There is therefore NO separate `P_hp` realization; all `mpmath` (`dps = 120`), `mpmath.iv` (`dps = 120`), and exact `Fraction` evaluations operate on this single canonical $P_{\text{rat}}$.

2. **Exact Equilibrium & Rigidity Operators with C19/C20 Sign Convention (`T2-B1`):**
   - For each active edge $e = (i, j)$ ($0 \le i, j < k$ in core-local indexing) with sign $s_e = +1$ (strut) or $s_e = -1$ (cable), let $\Delta_e := p_i - p_j \in \mathbb{Q}^2$, $d_e := \|\Delta_e\|_2 \in \mathbb{R}_{>0}$, and $u_e := \Delta_e / d_e \in \mathbb{R}^2$.
   - Define the **unit-normalized equilibrium operator** $M_{\text{unit}}(P_{\text{rat}}) \in \mathbb{R}^{2k \times m}$ (`1368 × 1724`) column-by-column:
     - Strut $e = (i, j)$ ($s_e = +1$): column $e$ has **$-u_e$** at vertex $i$ and **$+u_e$** at vertex $j$;
     - Cable $e = (i, j)$ ($s_e = -1$): column $e$ has **$+u_e$** at vertex $i$ and **$-u_e$** at vertex $j$.
     - Equivalently, column $e$ has $-s_e u_e$ at $i$ and $+s_e u_e$ at $j$, so $M_{\text{unit}}(P_{\text{rat}})^T$ equals Cycle 19/20's `neg_G` (`s = -sign`).
   - Define the **unit-normalized rigidity/compatibility operator** with the **explicit minus sign** (`T2-B1`):
     $$G_{\text{unit}}(P_{\text{rat}}) := -M_{\text{unit}}(P_{\text{rat}})^T \in \mathbb{R}^{m \times 2k}$$
     (matching Cycle 19/20's $G = -\text{neg\_G}$). Then for any velocity $v \in \mathbb{R}^{2k}$:
     - On strut $e = (i, j)$ ($s_e = +1$): $(G_{\text{unit}} v)_e = +\langle u_e, v_i - v_j \rangle \ge 0$ means strut $e$ is non-shortening along **$+v$**;
     - On cable $e = (i, j)$ ($s_e = -1$): $(G_{\text{unit}} v)_e = -\langle u_e, v_i - v_j \rangle \ge 0$ means cable $e$ is non-lengthening along **$+v$**.
   - Define the **exact rational raw-difference operators** $M_{\text{raw}}(P_{\text{rat}}) \in \mathbb{Q}^{2k \times m}$ (column $e$ has $-s_e \Delta_e$ at $i$ and $+s_e \Delta_e$ at $j$) and $G_{\text{raw}}(P_{\text{rat}}) := -M_{\text{raw}}(P_{\text{rat}})^T \in \mathbb{Q}^{m \times 2k}$ (row $e$ gives $(G_{\text{raw}} v)_e = s_e \langle \Delta_e, v_i - v_j \rangle$).
   - Since $M_{\text{raw}}(P_{\text{rat}}) = M_{\text{unit}}(P_{\text{rat}}) \operatorname{diag}(d_e)$ with $d_e > 0$ for all $e$, the diagonal rescaling $\omega_{\text{unit}, e} = d_e \omega_{\text{raw}, e}$ preserves $\ker M$, strict positivity, support, and $E^+ := \{e : \exists v \in \mathbb{R}^{2k},\ G_{\text{unit}} v \ge 0 \land (G_{\text{unit}} v)_e > 0\}$ identically.
   - Any candidate release perturbation in Branch `H3b` is evaluated strictly along **`+v`** ($P_{\text{rat}} + \varepsilon v$).

3. **Exact Cokernel Identity ($\mathfrak{se}(2) \subseteq \ker(M_{\text{unit}}(P_{\text{rat}})^T)$):**
   - For every edge $e = (i, j)$, column $e$ of $M_{\text{unit}}(P_{\text{rat}})$ applies equal and opposite forces $\mp s_e u_e$ parallel to $p_i - p_j$, so net force vanishes identically and net torque $\mp s_e (p_i - p_j) \times u_e = 0$ identically in $\mathbb{R}$.
   - Verify $\dim \mathfrak{se}(2) = 3$ via three core vertices with exact `Fraction` nonzero `det2 != 0`. Hence $\mathfrak{se}(2) \subseteq \ker(M_{\text{unit}}(P_{\text{rat}})^T) = \ker(G_{\text{unit}}(P_{\text{rat}}))$, forcing $\operatorname{rank}(M_{\text{unit}}(P_{\text{rat}})) \le 2k - 3 = r_{\max}$ (`1365` for `697 c2`; `413` for `217 c0`).

---

## 2. Solver-Independent Certification Rules (Zero Unverified Float64 Decisions)

### 2.1 Bit-Exact Limb-Split Integer + `mpmath.iv` Weyl Certification of $\operatorname{rank}(M_{\text{unit}}) = 2k - 3$ and $\sigma_{2k-3}(M_{\text{unit}}) \ge \sigma_{\text{low}} > 0$ (`T2-B2`, `P3`)

Let $r_{\max} = 2k - 3$.
1. Compute float64 reduced SVD of $M_{\text{f64}}$: $U \in \mathbb{R}^{2k \times r_{\max}}$, $V \in \mathbb{R}^{m \times r_{\max}}$. Sign-normalize each column $j$ of $V$ if necessary so the float64 diagonal $(U^T M_{\text{f64}} V)_{jj} > 0$.
2. Quantize at fixed power-of-two scale $Q_0 = 2^{26}$: $\hat{U} = \operatorname{round}(Q_0 U)$, $\hat{V} = \operatorname{round}(Q_0 V)$, $\hat{M} = \operatorname{round}(Q_0 M_{\text{f64}})$ (exact integers).
3. **Static Limb-Split Bit-Exact Integer Products (`P3`):**
   - Decompose any signed integer matrix $X$ into $L$ base-$2^{13}$ limbs (`base = 8192`) satisfying exact algebraic reconstruction $X = \sum_{\ell=0}^{L-1} X^{(\ell)} 2^{13\ell}$ with strictly bounded limbs `max|X^(ℓ)| < 2^13`:
     - Use **$L_{UVM} = 3$ limbs** for $\hat{U}, \hat{V}, \hat{M}$ (covering $|x| < 2^{39}$, statically covering all $|\hat{X}_{ij}| \le 2^{26}$ with strict `max|limb| < 2^13`);
     - Compute $\hat{B} := \hat{U}^T \hat{M} \in \mathbb{Z}^{r_{\max} \times m}$ via exact float64 limb-pair BLAS products accumulated into exact Python `int` (or `int64` shifted sums);
     - Use **$L_B = 5$ limbs** for $\hat{B}$ (covering $|x| < 2^{65}$, statically covering all entries of $\hat{B} = \hat{U}^T \hat{M}$ up to $2k \cdot 2^{52} < 2^{63}$ with strict `max|limb| < 2^13`);
     - Compute $\hat{G}_U = \hat{U}^T \hat{U}$, $\hat{G}_V = \hat{V}^T \hat{V}$, and $\hat{A} = \hat{B} \hat{V} \in \mathbb{Z}^{r_{\max} \times r_{\max}}$ identically via limb-pair products.
   - **Mandatory Runtime Assertions (`P3`):** Before every float64 BLAS limb-pair product $X^{(\ell_1)} Y^{(\ell_2)}$ of inner dimension $d_{\text{in}}$, assert:
     - `max_abs(X^(ℓ_1)) < (1 << 13)` and `max_abs(Y^(ℓ_2)) < (1 << 13)`;
     - `d_in * (1 << 26) < (1 << 53)` (guarantees every dot-product partial sum is an exact IEEE-754 float64 integer with ZERO rounding error; for `697 c2`, max $d_{\text{in}} = 1724 \implies 1724 \cdot 2^{26} \approx 2^{36.75} \ll 2^{53}$, a $2^{16}$ margin!);
     - Exact integer identity check on every individual limb-pair matmul output (`np.all(P == np.trunc(P))` and `np.max(np.abs(P)) < (1 << 53)`).
4. **Rigorous Interval Bounds (`mpmath.iv`, `dps = 120`, `T2-B2`):**
   - $\epsilon_U := \|Q_0^{-2} \hat{G}_U - I_{r_{\max}}\|_F$ $\implies$ $u_{\max} := \sqrt{1 + \epsilon_U} \ge \|Q_0^{-1} \hat{U}\|_2$;
   - $\epsilon_V := \|Q_0^{-2} \hat{G}_V - I_{r_{\max}}\|_F$ $\implies$ $v_{\max} := \sqrt{1 + \epsilon_V} \ge \|Q_0^{-1} \hat{V}\|_2$;
   - $\eta_M := \|M_{\text{unit}}(P_{\text{rat}}) - Q_0^{-1} \hat{M}\|_F$ summed directly in `mpmath.iv` across ONLY the $4m$ nonzero entries of $M_{\text{unit}}(P_{\text{rat}})$;
   - Let $A := Q_0^{-3} \hat{A} \in \mathbb{Q}^{r_{\max} \times r_{\max}}$ (exact dyadic rationals). By Fan–Hoffman ($\sigma_{\min}(A) \ge \lambda_{\min}(\frac{1}{2}(A + A^T))$ for every real square matrix $A$) and Gershgorin's theorem on the symmetric matrix $\frac{1}{2}(A + A^T)$ using the **signed diagonal $A_{jj}$** (`T2-B2`):
     $$\sigma_{\min}(A) \ge \min_{1 \le j \le r_{\max}} \left( A_{jj} - \frac{1}{2} \sum_{i \ne j} |A_{ij} + A_{ji}| \right) =: \alpha_{\text{Gersh}}$$
     (evaluated rigorously in `mpmath.iv` with lower endpoint of $A_{jj}$ and upper endpoints of $|A_{ij} + A_{ji}|$). Require $\alpha_{\text{Gersh}} > 0$ strictly.
5. **Weyl / Horn Singular-Value Lower Bound:**
   $$\sigma_{\text{low}} := \frac{\alpha_{\text{Gersh}} - u_{\max} \eta_M v_{\max}}{u_{\max} v_{\max}} \le \sigma_{r_{\max}}(M_{\text{unit}}(P_{\text{rat}}))$$
   (taking the lower interval endpoint in `mpmath.iv`). Require $\sigma_{\text{low}} > 0$ strictly.
   - **Consequence:** $\operatorname{rank}(M_{\text{unit}}(P_{\text{rat}})) = 2k - 3$ **exactly**, $\operatorname{nullity}_{\text{bilateral}}(G_{\text{unit}}(P_{\text{rat}})) = 0$ **exactly**, $\|M_{\text{unit}}(P_{\text{rat}})^+\|_2 \le 1 / \sigma_{\text{low}}$, and for EVERY $\omega^* \in \mathbb{R}^m$, the exact orthogonal projection $\omega_{\text{true}} := \omega^* - M_{\text{unit}}(P_{\text{rat}})^+ M_{\text{unit}}(P_{\text{rat}})\,\omega^* \in \ker(M_{\text{unit}}(P_{\text{rat}}))$ satisfies:
     $$\|\omega_{\text{true}} - \omega^*\|_\infty \le \|\omega_{\text{true}} - \omega^*\|_2 \le \frac{\|M_{\text{unit}}(P_{\text{rat}})\,\omega^*\|_2}{\sigma_{\text{low}}}.$$
   - **Raw-Operator Corollary (`P2`):** Let $d_{\min} > 0$ be a rigorous `mpmath.iv` lower bound on $\min_{e \in A_s \cup A_c} \|p_i - p_j\|_2$ on $P_{\text{rat}}$. Since $M_{\text{raw}}(P_{\text{rat}}) = M_{\text{unit}}(P_{\text{rat}}) \operatorname{diag}(d_e)$, Horn's inequality gives $\sigma_{r_{\max}}(M_{\text{raw}}(P_{\text{rat}})) \ge \sigma_{\text{low}} \cdot d_{\min} =: \sigma_{\text{low,raw}} > 0$, so $\|M_{\text{raw}}(P_{\text{rat}})^+\|_2 \le 1 / \sigma_{\text{low,raw}}$.

### 2.2 Two-Precision Stage-2 Search & Branch Certification (`T2-B3`, `T2-B4`, `P2`, `P4`, `P5`)

If the Weyl certificate in §2.1 fails ($\sigma_{\text{low}} \le 0$), halt Stage 2 immediately and classify as **Outcome 5 (`inconclusive_exact_stage2 ([U])`)**.

Otherwise ($\sigma_{\text{low}} > 0$ certified):
- **Search Phase (`dps = 50`; internal plumbing cutoffs $\delta_{\text{branch}} = 10^{-25}$ and $\tau_\lambda = 10^{-18}$ are search-routing plumbing only and never serve as standalone certification rules — `P4`):**
  1. Construct a `dps = 50` nullspace basis $Z \in \mathbb{R}^{m \times d_{\ker}}$ ($d_{\ker} = m - (2k - 3) = 359$ for `697 c2`; $65$ for `217 c0`) by 4 steps of scaled iterative refinement $Z \leftarrow Z - M_{\text{f64}}^+ (M_{\text{unit}} Z)$ from the float64 SVD right-nullspace basis $V_{\ker}$, verifying $\|M_{\text{unit}} Z\|_\infty < 10^{-45}$.
  2. Solve the maximum-minimum strictly positive stress problem on the affine nullspace $\omega(y) = \omega_0 + Z y$ (`dps = 50`):
     $$\max_{y \in \mathbb{R}^{d_{\ker}},\ \delta \in \mathbb{R}} \delta \quad\text{s.t.}\quad \omega_e(y) \ge \delta\ (\forall e),\quad \sum_{e \in A_c} \omega_e(y) = 1$$
     via a self-contained damped primal-dual log-barrier / Newton solver (exact line search keeping $\omega_e - \delta > 0$, pushing barrier $\mu \to 10^{-30}$).
- **Branch A — Candidate `H3a` ($\delta^* > 10^{-25}$; `P2`, `P4`):**
  1. Promote $\omega^*$ to `dps = 120` and run 10 steps of 1-vector scaled iterative refinement $\omega^* \leftarrow \omega^* - M_{\text{f64}}^+ (M_{\text{unit}}(P_{\text{rat}}) \omega^*)$ (renormalizing $\sum_{e \in A_c} \omega^*_e = 1$).
  2. Compute rigorous `mpmath.iv` (`dps = 120`) upper bound $R_{\text{hi}} \ge \|M_{\text{unit}}(P_{\text{rat}}) \omega^*\|_2$ and lower bound $\omega_{\min,\text{lo}} \le \min_{1 \le e \le m} \omega^*_e$, and verify:
     $$\delta_{\text{cert}} := \omega_{\min,\text{lo}} - \frac{R_{\text{hi}}}{\sigma_{\text{low}}} > 0 \quad\text{and}\quad R_{\text{hi}} < 10^{-90}.$$
  3. **Exact `Fraction` Cross-Check on $M_{\text{raw}}(P_{\text{rat}})$ (`P2`):** Round $\omega^*_e / d_e$ to an exact positive rational vector $\omega_{\text{raw},\mathbb{Q}} \in \mathbb{Q}_{>0}^m$ at denominator $10^{100}$, compute $r_{\mathbb{Q}} := M_{\text{raw}}(P_{\text{rat}})\,\omega_{\text{raw},\mathbb{Q}} \in \mathbb{Q}^{2k}$ and $R_{\text{raw},\mathbb{Q}}^2 := \sum_{i=1}^{2k} r_{\mathbb{Q},i}^2 \in \mathbb{Q}_{\ge 0}$ in pure Python `fractions.Fraction`, compute the `mpmath.iv` upper bound $R_{\text{raw,hi}} \ge \sqrt{R_{\text{raw},\mathbb{Q}}^2}$, and verify:
     $$\delta_{\text{cert,raw}} := \min_{1 \le e \le m} \omega_{\text{raw},\mathbb{Q},e} - \frac{R_{\text{raw,hi}}}{\sigma_{\text{low,raw}}} > 0 \quad\text{and}\quad R_{\text{raw,hi}} < 10^{-88}.$$
  4. **Fallback (`P4`):** If both (2) and (3) pass $\implies$ **Outcome 1**. If either fails $\implies$ route directly to **Outcome 5 (`inconclusive_exact_stage2 ([U])`)** (no silent pivot to Branch B).
- **Branch B — Candidate `H3b` ($\delta^* \le 10^{-25}$; `T2-B3`, `T2-B4`, `P5`):**
  1. Extract the dual barrier multipliers $\lambda \ge 0$ (`Z^T \lambda \approx 0 \implies \lambda \in \operatorname{range}(G_{\text{unit}})`), solve $G_{\text{unit}}(P_{\text{rat}}) v_{\text{cand}} \approx \lambda$ (recall $G_{\text{unit}} = -M_{\text{unit}}^T$ so release is along **$+v_{\text{cand}}$**!), identify $E^+_{\text{cand}} := \{e : \lambda_e > 10^{-18}\}$ and $E_{\text{sub}} := E \setminus E^+_{\text{cand}}$, and refine $v_{\text{cand}}$ in `dps = 120` onto $\{G_{\text{unit}, e} v = 0\ \forall e \in E_{\text{sub}}\}$ (normalizing $\|v_{\text{cand}}\|_\infty = 1$).
  2. **Step B1 — Exact Nonlinear Full-$n$ Linear Release Test (`T2-B4`, Outcome 2 `[V]`):**
     - Round $v_{\text{cand}}$ to rational displacement steps $v_{\text{step}} \in \mathbb{Q}^{2k}$ (denominator $10^{30}$; rattlers lifted by $0$, valid since all 13 rattlers have clearance $\ge 5.0 \times 10^{-6}$). Note that Outcome 2 does **NOT** require exact linear inequalities $(G_{\text{raw}} v_{\text{step}})_e \ge 0$ (`T2-B4` explains why rounding breaks exact zero equality on stressed edges); instead it tests the **exact nonlinear full-$n$ all-pairs certificate** on $P_\varepsilon := P_{\text{rat}} + \varepsilon v_{\text{step}}$ across $\varepsilon = 10^{-k}$ ($k \in \{2..30\}$) in exact integer/`Fraction` arithmetic (`max_e * min0 <= max0 * min_e` and `sq_e * min0 != sq0 * min_e`).
     - If ANY $k \in \{2..30\}$ verifies $\implies$ **Outcome 2 (`certified_first_order_flex_release_H3b ([V])`)**.
  3. **Step B2 — Stage-3 Analysis on $E_{\text{sub}}$ (`T2-B3`, `P5`, Outcomes 3–5):**
     - If Step B1 fails to produce an exact release certificate:
       - First check the algebraic consistency gate (`T2-B3`, `P5`): run the Weyl rank certificate of §2.1 on $M_{\text{sub}} := M_{\text{unit}}(P_{\text{rat}})_{:, E_{\text{sub}}}$ at $r = 2k - 3$. If $\sigma_{\text{low,sub}}(2k - 3) > 0$, then $\operatorname{rank}(M_{\text{sub}}) = 2k - 3$ exactly ($\ker G_{\text{sub}} = \mathfrak{se}(2)$), which mathematically rules out any non-trivial (non-$\mathfrak{se}(2)$) unilateral flex vanishing on $E_{\text{sub}}$; route immediately to **Outcome 5 (`inconclusive_exact_stage2 ([U])`)** (NEVER to Outcome 3!).
       - Otherwise compute the float64 SVD of $M_{\text{sub}}$ and determine its numerical rank $r_{\text{sub}}$ via Cycle 20's spectral gap rule ($\sigma_{r_{\text{sub}}} / \sigma_{r_{\text{sub}}+1} \ge 10^6$), with bilateral nullity $d_{\text{null}} := (2k - 3) - r_{\text{sub}}$.
       - If $d_{\text{null}} = 0$ (no gap-confirmed rank drop below $2k - 3$), OR spectral gap $< 10^6$, OR $|E^+_{\text{cand}}| = 0$, route directly to **Outcome 5 (`inconclusive_exact_stage2 ([U])`)** (`P5`).
       - Otherwise ($d_{\text{null}} \ge 1$ with spectral gap $\ge 10^6$): refine a 100-digit bilateral nullspace basis $V_{\text{null}} \in \mathbb{R}^{2k \times d_{\text{null}}}$ verifying $\|G_{\text{sub}} V_{\text{null}}\|_\infty < 10^{-55}$ and compute a 120-digit complementary stress $\omega_{\text{sub}}$ on $E_{\text{sub}}$ (`[E-hp]` diagnostic only — explicitly NOT claimed as a `[V]` Weyl-projected certificate since $\operatorname{rank}(M_{\text{sub}}) \le 2k - 4$ has uncertified exact cokernel dimension!). Run Cycle 20's decoupled bounded-$a$ second-order LP (`a ∈ [-2, 2]`, `default_rng(20261202)`) on $E_{\text{sub}}$ and, if $\kappa^* > 10^{-12}$, the exact `Fraction` (`Q = 10^85`) all-pairs quadratic ladder across $t = 10^{-k}$ ($k \in \{2..15\}$) for Outcomes 3 or 4.

---

## 3. Pre-Registered Mutually Exclusive & Exhaustive Classification for `C16 n=697 a2_disk_02` (`c2`) (`T2-B5`, `P6`)

All five outcomes are evaluated in exact order on the **single canonical exact rational realization `P_rat`** (`P1`, `P6`), so Outcome 1's `[V]` positive self-stress on $M_{\text{unit}}(P_{\text{rat}})$ is mathematically mutually exclusive with any first-order flex $v$ ($G_{\text{unit}}(P_{\text{rat}}) v \ge 0, \neq 0$) by Gordan's lemma, and Outcome 5 provides exhaustiveness:

1. **`first_order_rigid_core_H3a ([E-hp]; frozen-tensegrity rank & positive stress [V] on P_rat):`**
   - §2.1 Weyl certificate passes on $M_{\text{unit}}(P_{\text{rat}})$ ($\sigma_{\text{low}} > 0 \implies \operatorname{rank} = 1365$, $\operatorname{nullity}_{\text{bilateral}} = 0$ `[V]`), AND
   - §2.2 Branch A strictly positive stress certificate passes on $M_{\text{unit}}(P_{\text{rat}})$ ($\delta_{\text{cert}} > 0$, $R_{\text{hi}} < 10^{-90}$) AND on $M_{\text{raw}}(P_{\text{rat}})$ via exact `Fraction` ($\delta_{\text{cert,raw}} > 0$, $R_{\text{raw,hi}} < 10^{-88}$), proving $E^+(P_{\text{rat}}, A_s \cup A_c) = \emptyset$ by Gordan's lemma (`[V]`).
   - **Evidence-Tag Scope (`T2-B5`):**
     - **`[V]`** covers strictly the exact linear-algebra properties of the frozen rational tensegrity $(P_{\text{rat}}, A_s \cup A_c)$: exact rank `1365`, exact strictly positive self-stress, and exact $E^+ = \emptyset$.
     - **`[E-hp]`** is the classification tag for local minimality and closure of `[U]` #8 (matching Cycle 20's `217` Outcome 3), because active edge lengths on $P_{\text{rat}}$ are tight to $10^{-75}$ rather than algebraically exact and no exact hyperstatic tight realization is certified. Downstream reports MUST NOT write "`[U]` #8 closed `[V]`".
2. **`certified_first_order_flex_release_H3b ([V] release on P_rat / [E-hp] KKT basin):`**
   - Branch B Step B1 produces an exact `Fraction` (`Q = 10^85`) full-$n$ all-pairs non-congruent release certificate (`max_e * min0 <= max0 * min_e`, `sq_e * min0 != sq0 * min_e`) along $P_{\text{rat}} + \varepsilon v_{\text{step}}$ at some $\varepsilon = 10^{-k}$ ($k \in \{2..30\}$).
   - **Closure of `[U]` #8:** Matches Cycle 20 Outcome 2 and confirms **`H3b`** (`[V]` covers strictly the exact non-congruent release on `P_rat`; the inference that the idealized hp KKT point is not a strict local minimum and the linear `E^+_cand` identification are `[E-hp]`).
3. **`hp_E_plus_second_order_rigid_H3b ([E-hp]):`**
   - Branch B Step B1 fails, Step B2 passes the rank-drop consistency gate ($\operatorname{rank}(M_{\text{sub}}) = r_{\text{sub}} \le 2k - 4$, $d_{\text{null}} \ge 1$, spectral gap $\ge 10^6$, 100-digit nullspace `< 1e-55`, 120-digit $\omega_{\text{sub}}$ residual `< 1e-90` with $\min \omega_{\text{sub}} > 10^{-25}$), and bounded-$a$ LP on $E_{\text{sub}}$ yields $\kappa^* \le 10^{-12}$.
4. **`hp_E_plus_second_order_saddle_H3b ([V] ladder / [E-hp] κ*):`**
   - Same as (3) with $\kappa^* > 10^{-12}$ AND an exact `Fraction` all-pairs verified consecutive pair $(t_k, t_{k+1})$ ($k \in \{2..14\}$) with strict $\rho^2$ decrease and $q \in [0.5, 2.0]\,\kappa^*(1 + 1/D^2)$.
5. **`inconclusive_exact_stage2 ([U]):`**
   - Otherwise (including: Weyl certificate fails $\sigma_{\text{low}} \le 0$; Branch A refinement fails $\delta_{\text{cert}} \le 0$ or $R_{\text{hi}} \ge 10^{-90}$; Branch B fails Outcome 2 AND either $d_{\text{null}} = 0$ / Weyl certifies $\operatorname{rank}(M_{\text{sub}}) = 2k - 3$, or Stage-3 gates fail).

---

## 4. Pre-Registered `H3` Micro-Gap Symmetry & Rigid-Patch Diagnostic (Descriptive, `[E-hp]`)

On canonical $P_{\text{rat}}$ (`dps = 120`, core $S_1$ of `684` vertices), measure and persist:
1. **Exact Global Core Symmetry Group $G(S_1) \le E(2)$:**
   - Center $S_1$ at its exact 120-digit centroid; test all candidate `E(2)` isometries (rotations & reflections mapping the `53` cable endpoints onto themselves within `1e-60`) across all `684` core vertices, recording exact group order $|G(S_1)|$, generators (e.g., $C_2$, reflection axis, $D_2$, $C_1$), and max coordinate symmetry residual (`< 1e-60` vs `> 1e-6`).
   - Check the orbit decomposition of the first quartet `{(340,392), (361,411), (395,439), (432,470)}` (`4.43804940370649588339e-8`) and second quartet `{(359,436), (362,408), (396,441), (403,436)}` (`1.5894033887e-7`) under $G(S_1)$.
2. **Rigid Equilateral-Triangle Patch / Parallel-Translation Anatomy:**
   - Decompose the `1671` core struts into edge-sharing equilateral-triangle (`K_3`) components (rigid $A_2$ domains); check whether the four `4.438e-8` struts bridge a single pair of rigid $A_2$ domains (parallel shear/translation across a grain boundary) and whether `(359,436), (362,408), (396,441), (403,436)` lie along a second rigid-domain boundary.
3. **True Core Inactive Gap Spectrum (`C3` fix):**
   - Report true minimum inactive core strut gap (excluding active cables) and true minimum inactive core cable gap (excluding active struts).

---

## 5. Self-Contained Persistence (`assay I2.b`)
Save summary JSON to `experiments/results/cycle21_u8_697_exact_stage2.json` and 120-digit certificate payloads (`omega_cert_unit_str`, `omega_cert_raw_str`, any `v_step_rat` / `E_plus_cand`, Weyl matrix error bounds & limb assertions, `H3` symmetry/patch tables) to `experiments/results/cycle21_u8_697_exact_stage2_certs.json.gz` (recording its SHA-256 in `meta`).
