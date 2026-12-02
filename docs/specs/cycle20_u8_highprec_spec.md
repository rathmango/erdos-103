# Cycle 20 Track 2 — Pre-Registered Specification (`v1`): Surgical 100-Digit High-Precision Active-Set Closure of `[U]` #8 (`C15 n=217 a2_reul3_1` & `C16 n=697 a2_disk_02`)

- **Spec ID:** `cycle20-u8-highprec-v1`
- **Branch:** `research/cycle20`
- **Co-Sealed Authoritative Script:** `experiments/audit_c20_u8_highprec.py` (to be committed in the pre-execution git seal commit alongside this spec after Opus `xhigh` Phase 1 audit, prior to generating `experiments/results/cycle20_u8_highprec.json`).
- **Companion Lean 4 Tracks:**
  - Track 1A: `Erdos103/CircularityAndWidthStability.lean`
  - Track 1B: `Erdos103/GlobalRigidityAndHullSharp.lean`
  - Track 1C: `Erdos103/CurvedHexComplete.lean`

---

## 0. Strict Exposure Isolation & Pre-Registration Disclosure (`assay I4.a`, `I5.c`)

1. **Zero `N_confirm` Exposure:** This audit touches **zero** integers in Cycle 19's holdout `N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`confirm_peeks` remains `1`).
2. **Disclosed Exposed Exploratory Archive Targets:** Both targets are the two pre-existing Cycle 15–16 archived configurations where Cycle 18/19 left open ledger item `[U]` #8 (`polish_failed_target` at `float64` precision):
   - **Target 1 (`C15 n=217 a2_reul3_1`):** Starting from Cycle 19 Step B2.2's archived `t = 0.005` post-collision coordinates (`cycle19_witnesses_and_coords.json.gz`, key `part_b_step_b2.b2_2_217_coords.t_0.005.pts_final`, where float64 had `stress = 1.11e-14`, 3 gaps in `(6.3e-7, 9.99e-7)`, and 208-vertex core `nullity = 0`), **plus** an independent second start directly from archived `C15 n=217 a2_reul3_1` shifted along Step B2.1's arc at `t = 0.001` (`b2_2_217_coords.t_0.001.pts_final`, where float64 had `0` gaps in `(1e-10, 1e-6)` and `stress = 4.89e-13`).
   - **Target 2 (`C16 n=697 a2_disk_02`):** Starting directly from archived `C16 n=697 a2_disk_02` (`cycle16_h5_scaling.json`, where float64 had 4 strut gaps at `4.44e-8` and `nullity = 2`), **plus** a second start from `b2_2_697_coords.t_1e-05.pts_final` (`t = 1e-5` post-collision).
3. **Prior Knowledge Disclosure (`assay I4.a`):** Pre-flight inspection in Cycle 20 Stage 2 revealed that both cores are hyperstatic (`499` active edges vs `2n - 3 = 431` on `217`; `1751`/`1755` active edges vs `1391` on `697`, with `697`'s four `4.44e-8` struts first-order linearly dependent on the `1726` tight struts). This specification is explicitly designed as a **deterministic high-precision numerical closure** (not a blinded statistical test) testing `H7-U8-Float64Horizon`.

---

## 1. Mathematical Problem & 100-Digit Precision Specification (`mpmath.mp.dps = 100`)

Given a starting float64 configuration $P^{(0)} \in \mathbb{R}^{n \times 2}$ (promoted exactly to 100-digit `mpmath.mpf` via exact `Fraction(float(x))` dyadic conversion), define the scale-invariant squared diameter ratio $\rho^2(P) := \max_{i<j}\|p_i - p_j\|^2 / \min_{i<j}\|p_i - p_j\|^2$.

### 1.1 Active-Set Identification & Hyperstatic Preconditioned Gauss–Newton / SQP Polish
Because both bulk $A_2$ cores are hyperstatic (more active contacts $m$ than $2|S_1| - 3$ degrees of freedom), we do **not** assume a square active Jacobian. Instead, at each outer active-set iteration `outer = 0, ..., 15`:

1. **Candidate Active Set (`tol_cand = 1e-6` on initial float64 start, then exact 100-digit gap classification):**
   - Identify the Stage-1 non-rattler core $S_1$ and its active struts $E_s(S_1)$ and cables $E_c(S_1)$ (using initial threshold `tol_init` = `1e-9` for `217_t0.001`, and **both** `1e-9` and `1e-6` candidate active sets for `217_t0.005` and `697_t0` to test whether the `6.3e-7..9.99e-7` and `4.44e-8` near-active struts are consistent with exact contact closure!).
   - Fix a canonical 3-DOF Euclidean gauge on two anchored cable endpoints $(a, b) \in E_c(S_1)$: $p_a = (0, 0)$, $p_{b, y} = 0$, $p_{b, x} = D$ (so `D` is a single scalar variable and `S_1` has $2|S_1| - 3$ coordinate variables).
2. **Exact Constraint-Manifold Projection (100-Digit Preconditioned Gauss–Newton on the Core $S_1$):**
   - Form the nonlinear residual vector $F(x, D) \in \mathbb{R}^m$ over all active edges of $S_1$:
     - Struts $e = (i, j) \in E_s(S_1)$: $F_e(x, D) := \|p_i - p_j\|^2 - 1 = 0$,
     - Cables $e = (i, j) \in E_c(S_1)$: $F_e(x, D) := \|p_i - p_j\|^2 - D^2 = 0$.
   - Compute the float64 Jacobian $J_0 = \partial F / \partial(x, D) \in \mathbb{R}^{m \times d}$ (`d = 2|S_1| - 2`) and its truncated SVD pseudoinverse $J_0^+$ (singular values $\ge 10^{-11}\sigma_{\max}$) once at the start of the inner loop (refreshing if residual reduction slows below `10×` per step).
   - Iterate 100-digit preconditioned Gauss–Newton / Richardson steps:
     - First check **compatibility** of $F(x^{(k)}, D^{(k)})$ with $\operatorname{range}(J_0)$: let $r_{\text{res}} := \|F(x^{(k)}, D^{(k)})\|_\infty$ and $r_{\text{norm}} := \|J_0^T F\|_\infty$.
     - Compute step $\Delta u = -J_0^+ F(x^{(k)}, D^{(k)})$ in 100-digit arithmetic (or damped step if $\|F\|$ does not decrease), up to `max_inner = 40` iterations, stopping when $\|F\|_\infty < 10^{-75}$ OR stagnation ($\|F_{\text{new}}\|_\infty > 0.99 \|F_{\text{old}}\|_\infty$ after a Jacobian refresh).
   - **Critical Hyperstatic Branching (Exact Contact Consistency Test):**
     - **Case 1 (Consistent Closed Active Set, $\|F\|_\infty < 10^{-65}$):** All candidate active contacts close simultaneously to `< 10^{-65}`!
       - If the linearized core Jacobian $J_{\text{core}}$ has nontrivial bilateral nullspace (`d_eff > 0`), take an explicit 100-digit projected steepest-descent / SQP step on $D$ along the tangent cone (`ker J_core` + active inequalities) until either `d_eff = 0`, a new contact collides (adding it to the active set and repeating the outer loop), or KKT optimality holds to `< 10^{-55}`.
     - **Case 2 (Inconsistent Hyperstatic Candidate Set, $\|F\|_\infty$ stalls $\gg 10^{-40}$):** The near-active struts (e.g. `697`'s four `4.44e-8` struts or `217`'s three `6e-7` struts) are **geometrically incompatible** with simultaneously closing all `1e-9`-active edges! Drop the incompatible struts (those with strictly positive residual $F_e > 0$ at the Gauss–Newton minimum, or test the clean `1e-9` subset) and re-project to `< 10^{-75}`, checking whether the dropped struts settle at a clean positive separation `> 1e-6` or whether a subset of them closes!
3. **Rattler Feasibility Preservation:**
   - Vertices $v \notin S_1$ remain fixed (or undergo a single 100-digit strict-margin centering step if any core vertex shifted by $> 10^{-5}$), then verify ALL $\binom{n}{2}$ pairwise distances in 100-digit `mpmath` arithmetic (full all-pairs check!):
     - Every inactive strut satisfies $d_{ij} - 1 \ge 10^{-6}$ (zero gaps in `(1e-45, 1e-6)`),
     - Every inactive cable satisfies $D - d_{ij} \ge 10^{-6}$ (zero gaps in `(1e-45, 1e-6)`),
     - Every active strut satisfies $|d_{ij} - 1| < 10^{-55}$,
     - Every active cable satisfies $|D - d_{ij}| < 10^{-55}$.

---

## 2. 100-Digit KKT Equilibrium, Stage-2 `E+`, & Second-Order Rigidity Certification

On every converged 100-digit configuration $P^*$ (with active graph built at `tol_hp = 1e-45`):

1. **100-Digit Non-Negative Equilibrium Self-Stress (`stress_inf_res_hp`):**
   - Solve the float64 minimum-residual nonnegative equilibrium LP (`∑_{cables} ω_c = 1, ω ≥ 0`) to identify the positive stress support $E_{\text{supp}} = \{e : \omega_e > 10^{-11}\}$.
   - Refine $\omega$ on $E_{\text{supp}}$ in 100-digit `mpmath` arithmetic via preconditioned Gauss–Newton / normal equations solving $M_{\text{supp}} \omega = 0$, $\sum_{c} \omega_c = 1$ (checking $\min_{e \in E_{\text{supp}}} \omega_e > 0$ strictly!).
   - Certify `stress_inf_res_hp := max_i |(M ω)_i| < 1e-50` and `min_omega_supp > 0`.
2. **Stage-1 Core, Stage-2 `E+_robust` (`box = 1.0` & `box = 10.0`), and Stage-3 SVD:**
   - Compute exact Stage-1 core $S_1$ and `n_rattlers` on the `1e-45`-active graph.
   - Compute `E+_robust` on $S_1$ (`box = 1.0`, plus cross-check at `box = 10.0`).
   - Compute Stage-3 bilateral SVD on `E(S_1) \ E+_robust` (checking singular value spectral gap cleanly — reporting `sigma_min_nonzero / sigma_max` and `nullity_bilateral`).
3. **Second-Order Descent Check (if `|E+_robust| == 0` and `nullity_bilateral > 0`):**
   - Run the all-$S_1$-edges bounded-$a$ (`[-2, 2]`) second-order LP and verify any candidate quadratic arc `(v_lift, a_lift)` in **100-digit `mpmath` full all-pairs arithmetic** across $t \in \{10^{-2}, 10^{-3}, \dots, 10^{-15}\}$.

---

## 3. Pre-Registered Mutually Exclusive & Exhaustive 6-Way Classification of `[U]` #8

For each target independently (**Target 1: `C15 n=217 a2_reul3_1`** and **Target 2: `C16 n=697 a2_disk_02`**), if both starting points qualify (`max_active_err < 1e-55`, `stress_inf_res_hp < 1e-50`, zero inactive gaps in `(1e-45, 1e-6)` across all $\binom{n}{2}$ pairs), select the qualifying start maximizing 100-digit $c_n$ (ties broken by start index `0 < 1`). Evaluate in exact order:

1. **`hp_polish_failed_target ([U]):`** Neither starting point for that target achieved `max_active_err < 1e-55`, `stress_inf_res_hp < 1e-50`, and **zero** inactive gaps in `(1e-45, 1e-6)` across all $\binom{n}{2}$ pairs.
2. **`converted_to_first_order_flex ([V]):`** Qualifying 100-digit configuration achieved with `|E+_robust| > 0` (and full-$n$ exact release certified in 100-digit arithmetic; if release cert fails, falls through to `6`).
3. **`true_local_min_first_order_rigid_core ([V]):`** Qualifying 100-digit configuration achieved, `|E+_robust| == 0`, AND `nullity_bilateral(S_1) == 0` (the entire non-rattler core is **first-order rigid** with strictly positive self-stress equilibrium; any remaining degrees of freedom are strictly isolated rattlers!).
4. **`true_local_min_second_order_rigid_core ([V]):`** Qualifying 100-digit configuration achieved, `|E+_robust| == 0`, `nullity_bilateral(S_1) > 0`, AND all-$S_1$-edges second-order LP yields $\kappa^* \le 10^{-12}$ (prestress / second-order rigid local minimum).
5. **`genuine_second_order_saddle_persists ([V]):`** Qualifying 100-digit configuration achieved with `|E+_robust| == 0`, `nullity_bilateral(S_1) > 0`, $\kappa^* > 10^{-12}$, AND a 100-digit all-pairs verified consecutive pair $(t_k, t_{k+1})$ showing strict $\rho^2$ decrease with $q(t_k), q(t_{k+1}) \in [0.5, 2.0]\,\kappa^*(1 + 1/D^2)$.
6. **`inconclusive_sub_threshold_or_higher_order ([U]):`** Otherwise (e.g., $\kappa^* > 10^{-12}$ without a qualifying consecutive pair, or `|E+_robust| > 0` without a certified full-$n$ release, or solver failure in Stage 2/3).

---

## 4. Persistence & Independent Reproducibility (`assay I2.b`)
Save full summary + 100-digit decimal coordinate strings (`pts_hp_str`), active edge lists, 100-digit equilibrium stresses (`omega_hp_str`), and singular-value spectra to `experiments/results/cycle20_u8_highprec.json` (plus gzipped high-precision coordinates/stresses `experiments/results/cycle20_u8_highprec_coords.json.gz` with its SHA-256 recorded in the main JSON) so Opus `xhigh` can independently verify every active residual, every inactive gap across all $\binom{n}{2}$ pairs, every stress residual, and every rank/nullity claim in independent 100-digit arithmetic.
