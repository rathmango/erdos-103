# Cycle 19 — Two-Stage Zero-Anchoring Abduction Debate & Portfolio Convergence

- **Branch:** `research/cycle19` (branched from `research/cycle18` @ `08ebd98`)
- **Date:** 2026-12-02
- **Abduction Partner:** Gemini 4 Carbon High (fresh, uncontaminated session; strictly English; read-only on repo)
- **Protocol Compliance:** Strict Two-Stage Zero-Anchoring (`AGENTS.md` Rule 1). Stage 1 contained **only** raw verified facts (primary-source compiled Lean 4 theorem inventory through Cycle 18, audited empirical numbers with `[V]`/`[E]`/`[U]` tags, and previously killed dead-ends) with **zero** Lead-proposed hypotheses, candidate lists, or proof hints.

---

## 1. Stage 1 — Raw-Facts-Only Unanchored Divergence (Partner-Originated)

### 1.1 Primary-Source Anomalies Uncovered Independently by Carbon High (`F1`–`F6`)
1. **`F1` (`E⁺(S₁) = ∅` blind spot in `audit_c18`):** `extract_full_n_lifted_witness` immediately returned `"empty_E_plus"` whenever Stage-2 $E^+(S_1) = \emptyset$, skipping Round-0 Stage-1 strict single-vertex rattlers even though any Round-0 rattler already gives an exact full-$n$ release (`Tensegrity2Local.no_single_vertex_unilateral_escape_of_h_lt_top`). Including Round-0 rattlers certifies exact-integer releases on **`17/17` (`100%`) of non-91 Part-3B winners** (`3–8` companions per $n$; `71` hull rattlers, `37` interior rattlers across the 18 winners), and on all 3 $E^+ = 0$ Tier-A winners (`n=127`: 8, `n=129`: 8, `C16 n=331`: 17). Furthermore, auditing the archived polished `C16 n=506 kick_2` coordinates (`c_506 = 0.24847078`) yields clean `highs-ds` zero-fallback `status = 'ok'`, `19` rattlers, `E⁺ = 10`, `nullity = 5`, and exact-integer brute-force full-$n$ release at $\varepsilon = 10^{-8}$ (`9/9` Tier-A winners).
2. **`F2` (Double confounder in empirical $c_n$ drop `0.519 → 0.205`):**
   - *Loeschian-cliff selection bias:* Cycle 16 targets (`331, 506, 697, 902, 1057`) conditioned 100% on Loeschian cliffs ($c_n(A_2) \approx 0.10$), whereas unoptimized pure $A_2$ disks at nearby Loeschian peaks already achieve $c_{499}(A_2) = 0.3918 \gg c_{506}(\text{SLTP}) = 0.2485$, $c_{745}(A_2) = 0.3066$, and $c_{913}(A_2) = 0.2965$.
   - *Single-$A_2$-grain topological freezing:* All `54/54` Cycle 16 runs initialized from single-grain `constant_width_cut_a2` and terminated in `140–214` steps (`r <= 0.025`), driving `a2_align_1deg` monotonically upward: `0.709` ($331$) $\to$ `0.792` ($506$) $\to$ `0.819` ($697$) $\to$ `0.831` ($902$) $\to$ **`0.853`** ($1057$).
3. **`F3` (`[U]` #8 splits into two distinct regimes):**
   - `C15 n=217 a2_reul3_1` (`stress_inf_res = 8.44e-15`, zero gaps in `(1e-9, 1e-3)`): `audit_c18` omitted $E^+$ struts with $|(Gw)_e| > 10^{-8}$ from the second-order LP while allowing `|a| ≤ 100`, crushing 2 omitted $E^+$ struts at $O(t^2)$. Including all $S_1$ active edges with `|a| ≤ 2` preserves $\kappa^* = 0.00252339$ and yields exact-integer strict $\rho^2$ decrease up to $t = 10^{-3}$: `rel_delta_rho2 = -2.5337e-9` (`300,000×` above KKT residual), hitting an inactive strut at gap `~4e-3` above $t \approx 1.5\times 10^{-3}$ (matching `kick_3`, $\Delta c = +1.109\times 10^{-7}$).
   - `C16 n=697 a2_disk_02`: four near-active struts at gap `4.438e-8` cause collision for $t \ge 10^{-5}$.
4. **`F4` (Non-monotone revival of empirical uniqueness up to $n = 56$):** Archival 90-digit census contains 19 unique jammed candidates post-$n=8$, culminating in the amorphous Maxwell-isostatic $n = 56$ state (`96` struts + `14` cables $= 110 = 2n - 2$, `overdetermined_by = 0`, `hull_size = 23`, `7` unit triangles, $C_1$ symmetry).
5. **`F5` (Immediate unharvested deductive bridge in Lean 4):** Combining the already-compiled unconditional `SecondOrderBounds.eventually_secondOrderDefect_ge` and `LatticeSecondOrder.card_lattice_subset_le_isodiametric_plus_two_thirds` yields an **unconditional, uniform, optimal-exponent $\Omega(\sqrt{n})$ off-lattice defect theorem** across all unit-separated planar lattices with zero `h n < ⊤` hypothesis (upgrading `HullDefectScaling.eventually_lattice_defect_gt_pow_five`'s `h n < ⊤` exponent $1/5$ to unconditional $1/2$).
6. **`F6` (Minor inventory correction):** `CurvedHex.lean` already proves `minDiam_curvedHex_lt_of_eight_le` (`∀ k ≥ 8`, $n \ge 217$).

### 1.2 Seven Orthogonal Stage-1 Hypotheses (Partner-Originated)
- **`H1` (Null / Skeptical):** Sporadic aperiodic Maxwell-isostatic jamming persists infinitely often ($\liminf h(n) < \infty$).
- **`H2` (Optimizer / Protocol Artifact):** Single-$A_2$-grain basin-trapping and Loeschian-cliff conditioning drive the observed large-$n$ $c_n$ decay and Stage-2/3 anomalies.
- **`H3` (Curvature–Crystallinity Frustration):** $\limsup c_n < \frac{\sqrt{3}}{2}$ strictly, while true asymptotic $c_n$ lies in a modest boundary-belt window $(c_*, \frac{\sqrt{3}}{2} - \eta_0)$ with $c_* \gg 10^{-5}$.
- **`H4` (Interface-Overconstraint Continuum Release):** $\forall^\infty n,\ h(n) = \top$ (noting `CurvedHex` is jammed for all $k$, so any proof must combine tensegrity with metric optimality).
- **`H5` (Combinatorial Polytype Dichotomy):** Jammed minimisers carry $M(n) \to \infty$ decoupled equal-diameter boundary flips.
- **`H6` (Deductive Structural-Scaling Bridge):** Unconditional sharp $\Omega(\sqrt{n})$ off-lattice defect (`F5`) + quantitative `SharpOler` stability.
- **`H7` (Small-$n$ Oscillation & `[U]` #8 Closure):** Formalizing `h(9) = 1` / `h(11) = ⊤` (`7a`) and closing `[U]` #8 on `217, 697` (`7b`).

---

## 2. Stage 2 — Lead Cross-Challenge & Adversarial Convergence

### 2.1 Four Lead Challenges & Verified Stress-Test Outcomes
1. **Challenge 1 (`H3` Upper vs Lower Bound):**
   - *Adversarial check on $\limsup c_n < \frac{\sqrt{3}}{2}$:* $M$-sector rotated-$A_2$ wedges ($M \in [6, 60]$, $R = 40, 80$) yield strictly negative $c_n \in [-8.90, -0.58]$ due to Read–Shockley / Burgers dislocation count $\Theta(R)$ independent of $M$; $K$ concentric circular rings around an $A_2$ core obey an exact cancellation law ($+2\pi r$ ring vs $-2\pi r + O(1)$ core removal, leaving $c_n \approx -0.26$); hard-sphere non-compression forbids area-preserving shear ($\det(J^T J - I) = -g_y^2 < 0$). Thus $\limsup c_n < \frac{\sqrt{3}}{2}$ is plausibly true, **but** a Lean proof requires ~4,000–7,000 lines of discrete FJM geometric rigidity or dual-graph Burgers holonomy not in Mathlib → **DEFER** to multi-cycle roadmap.
   - *Exact 1D boundary excess $\sigma(\theta)$ & 6-sector lower bound:* Computing $\sigma_h(\theta)$ across $[0^\circ, 30^\circ]$ ($R = 400$) shows zigzag/intermediate angles $[0^\circ, 20^\circ]$ have $\sigma \le 0$; 100% of positive 1-ring excess sits in the 6 armchair sectors ($\theta \in [20^\circ, 30^\circ]$, peaking at `+0.0337`, 1-ring ceiling `c_* ≈ 0.00888`). Replacing single-arc symmetric doubling (`SecondOrderBounds.lean`, $10^{-5}$) with **6-sector uphill-shifted multi-band armchair doubling + discrete $(\Z/N\Z)^2$ $C_6$-shift bijection** (zero 2D measure theory!) boosts the formally provable lower bound **400×** to **`1 / 250 = 0.004`** (and simultaneously boosts the explicit constant in the unconditional $\Omega(\sqrt{n})$ off-lattice defect theorem by 400× to $\ge \frac{1}{300}\sqrt{n}$ and shrinks the non-lattice threshold by $400^6 \approx 4.1\times 10^{15}$).
2. **Challenge 2 (`H1` vs `H4` vs `H5` via Archived Jammed States `n = 73, 97`):**
   - Direct audit of the sole post-91 jammed state `n = 97 a2_reul3_origin` ($c_{97} = 0.2379$, $C_1$ symmetry, `+10` overconstrained bridges) shows it loses `0.1897` in $c_n$ to `n = 97 a2_reul3_wyckoff` ($0.4276$, 8 rattlers) via **`+3.04` points of Oler Voronoi waste** plus **`+0.71` points of isodiametric hull flattening** (`3.75 / 18.3 ≈ 0.205` in $c_n$).
   - **Refutation of naive `H4`:** Because `n = 97 a2_reul3_origin` is KKT-certified, completely jammed, and has $c_{97} = 0.2379 \gg c_*$, no proof combining only `Tensegrity2Local + SharpOler + c_n ≥ c_*` can establish `H4`. Defer deductive `H4`; test `H1` vs `H4` empirically first.
   - **KILL `H5`:** Both `n = 56` and `n = 73, 97` have trivial symmetry $C_1$; generic local flips perturb the coupled equilibrium diameter $D$ by $\Delta D \neq 0$.
3. **Challenge 3 (`H6` Under Frozen Modules vs `H7a`):**
   - All required APIs in `HullDefectScaling`, `LatticeSecondOrder`, `SecondOrderBounds`, and `SharpOler` are already public — **zero frozen files need modification**.
   - `SharpOler` + `LatticeSecondOrder.polyArea_isodiametric_cubic_deficit` yield an unconditional **Master Deficit Identity**, **$O(D)$ Linear Isodiametric Area Stability**, and **Unconditional Sublinear Hull-Edge Bound** ($\sum \ell_i^3 = O(D^2) \implies \max_i \ell_i \le 5 D^{2/3}$, ruling out macroscopic flat facets without `h n < ⊤`).
   - **KILL `H7(a)`:** Primary-source records (`cycle13b`, `cycle14`) confirm `Eleven.lean` is frozen and `|I| ≥ 2` B&B explodes (`> 5,070` boxes at $m=5$), and `h(9)=1` has the same non-transferable single-$n$ blowup.
4. **Challenge 4 (Pre-Sealed Cycle 19 Empirical Design):**
   - Complete optimization exposure scan across Cycles 1–18 yields 5 strictly unexposed matched `(Loeschian Peak, Loeschian Cliff)` pairs `N_confirm = [(247, 264), (384, 364), (499, 517), (690, 704), (913, 928)]` (`confirm_peeks = 0`), paired with 4 distinct seed topologies at unchoked `max_iter = 1200`, plus Part B (`F1` Round-0 rattler certification, slack-floored $E^+$, `F3` all-$S_1$-edges bounded-$a$ LP, post-collision local-minimum closure of `[U]` #8 on `217` & `697`, `1057` status-4 check, full persisted exact witnesses) and Part C (`H1` vs `H4` jammed-ceiling audit).

---

## 3. Converged Cycle 19 Portfolio (Subject to Opus `xhigh` Phase 1 Audit)

1. **Track 1A — `Erdos103/SharpOffLatticeAndStability.lean` (~500–600 lines, zero edits to frozen files):**
   - Parameterized unconditional uniform $\Omega(\sqrt{n})$ off-lattice defect theorem across all unit-separated planar lattices (dropping `h n < ⊤`, optimal exponent $1/2$).
   - `SharpOler` Master Deficit Identity, $O(D)$ Linear Isodiametric Area Stability, and unconditional $\sum \ell_i^3 = O(D^2)$ / $\max_i \ell_i \le 5 D^{2/3}$ Sublinear Hull-Edge Theorem.
2. **Track 1B — `Erdos103/SixSectorBounds.lean` (~950–1,250 lines, zero edits to frozen files):**
   - Closed-form multi-band uphill-shifted 6-sector armchair packing + discrete $(\Z/N\Z)^2$ $C_6$-shift bijection proving $\forall^\infty n,\ \frac{1}{250} \le \operatorname{secondOrderDefect}(n)$ (`400×` boost over `10^{-5}`), automatically upgrading Track 1A's unconditional off-lattice defect to $\ge \frac{1}{300}\sqrt{n}$.
3. **Track 2 — Pre-Sealed Cycle 19 Empirical Audit (`docs/specs/cycle19_peak_cliff_jamming_and_u8_spec.md` + `experiments/audit_c19_peak_cliff_jamming_u8.py`):**
   - Part A (`H2` vs `H3` on 5 unexposed peak/cliff pairs × 4 topologies), Part B (`F1`+`F3`+`[U]` #8 post-collision closure + `1057` status-4 + persisted exact witnesses), Part C (`H1` vs `H4` jammed-ceiling stress-test).
4. **Killed / Deferred:** `H5` and `H7(a)` killed; Lean proofs of $\limsup c_n < \frac{\sqrt{3}}{2}$ and `H4` deferred beyond Cycle 19.

---

## Addendum (Phase 1 Opus `xhigh` Audit Note `N1-2` & `N2-1`)
- Per `docs/verifications/cycle19_phase1_opus_audit.md`:
  1. **Constant correction (`N1-2`):** Instantiating Track 1A's `(3/2) * δ * √n` off-lattice defect theorem with Track 1B's `δ = 1/250` yields the sharper constant **`(3 / 500) * √n`** (`0.006 √n`), superseding the looser "`1/300 √n`" estimate in §§2–3 above. "Optimal exponent `1/2`" is scoped strictly as *optimal for this method* (armchair packings achieve `O(√n)` off-lattice points, though they are not proved minimisers).
  2. **Radius floor (`N2-1`):** In Track 1B (`SixSectorBounds.lean`), guard-strip carving costs `37.5 / R` in `c_*`, so achieving `c_* ≥ 1/250` requires **`R₀ = 200,000`** (`c_* ≈ 0.004133 > 0.004`), rather than `R₀ = 50,000`.
  3. **Spec superseding note:** `docs/specs/cycle19_peak_cliff_jamming_and_u8_spec.md` (`v2`) supersedes the draft parameters in §2.1.4 above (fixing `B1–B3` and `C1–C9`, including equal-budget `16` runs across all `10` integers of `N_confirm` with zero extra runs on `247`, and `max_iter = 600`).
