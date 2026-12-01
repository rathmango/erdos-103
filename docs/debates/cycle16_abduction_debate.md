# Cycle 16 — Two-Stage Zero-Anchoring Abduction Debate & Decision Record

**Branch:** `research/cycle16` (branched from `research/cycle15` @ `c84cb85`)  
**Date:** 2026-12-01  
**Protocol Compliance:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` §1) — Stage 1 sent strictly raw verified facts, exact Lean theorem statements, Opus-audited measurements, and killed dead-ends ONLY, with zero Lead-proposed candidate directions or hints.  
**Abduction Partner:** `Gemini 4 Carbon (High)` (uncontaminated session `ctx_bcfbbc9f27f2` → `ctx_6aa4917decc0`)

---

## 1. Raw Facts Sent in Stage 1 (Zero Anchoring)

Sent verbatim to `ctx_bcfbbc9f27f2`:
- Open Erdős #103 status as of 2026-12-01 (`[U1]`–`[U4]`; `[U5]` settled for minimisers in Cycle 15).
- Complete primary-source verified inventory of all `sorry`-free Lean 4 theorems (`SmallN`, `BatemanErdos`, `BezdekFodor8`, `UnifiedCaging`, `Tensegrity`, `PlateauCollapse`, `PlateauElimination`, `BoxBM`, `Bridge`, `Lattice`, `DefectBridge`, `Twins48`, `Triplet61`, `DiskRelease`, `CurvedHex`, `VoronoiPacking`, `Eleven`).
- Opus-audited Cycle 15 28-run SLTP pilot facts (`n = 127, 129, 217, 331`, exact `Fraction` oracle, KKT, finite-move rattlers, stressed-edge-only rank deficits, `H3` seed-order caveat) and Cycle 2–13 empirical summary.
- Previously killed dead-ends (Cycles 10–15).

---

## 2. Carbon High Unanchored Stage 1 Output (`ctx_bcfbbc9f27f2`)

Carbon High independently audited the Lean modules and ran 7 scratch stress-test scripts, uncovering:
1. **Free `[V]` Bonus:** `Bridge.pi_div_four_mul_minDiam_sq_le` already proves `minDiam n ≤ √((2√3/π) n)` for every `n ≥ 1`, so **`c_n ≥ 0` unconditionally for all `n ≥ 1`** (sharpening the classical `-O(n^{-1/6}) ≤ c_n`).
2. **Exact Oler Point-Deficit Decomposition:** On Cycle 15 winners (`129, 217, 331`), 92–96% of `√3/2 - c_n` comes from internal Oler packing slack, while SLTP spontaneously activates an `m = 3` constant-width mode.
3. **Stressed-Edge Rank Deficit Audit:** On all top Cycle 15 runs (`129, 217, 331`), unstressed unilateral contacts completely lock the stressed-edge kernel at first order (`ker_cone = {0}`); only `331 a2_disk_0` (`636/637`) has a genuine 1D second-order core saddle.
4. **Closed-Form Necklace Obstruction & Heron Bond-Breaking Proof:** Exact necklace limit `c_n → √3/2 - π/3 = -0.181172...`, plus Heron area expansion proving no continuous bond-preserving deformation of $A_2$ can sustain `liminf c_n > 0` (topological dislocations are provably mandatory).

### Stage 1 Immediate Self-Kills
- **K1 (Exact $n = 9$ algebraic proof):** KILLED — 260-digit Newton + Sylvester resultant proves $D(9)^2$ is an irreducible degree-13 monic algebraic unit ($D(9)$ has degree **26** over $\mathbb{Q}$), making global hand-casework intractable.
- **K2 (Core-shrunk pocket necklaces for $\liminf c_n > 0$):** KILLED — decays as $O(n^{-1/6})$ up to $n = 36{,}301$ ($D = 200$).
- **K3 (Quantitative step-gap telescoping for $\limsup h(n) = \top$):** KILLED — even for $h(n) = 1$ ($n = 6 \to 7$, $15 \to 16$), gap is $O(n^{-1/2})$ below average.

### Five Orthogonal Surviving Paradigms (Partner-Originated)
- **H1:** Sharp unconditional $|\mathrm{extremePts}(A)| = \Omega(n^{1/4})$, conditional $|E_D(A)| = \Omega(n^{1/4})$, and upgraded `DefectBridge` off-lattice defect exponent from $m \ge 9$ to **$m \ge 5$** (`> n^{1/5}`).
- **H2:** Universal pure-lattice second-order collapse $c_n(\Lambda) \le C n^{-1/6} \to 0$ (settling $\lim_{n\to\infty} c_n(A_2) = 0$).
- **H3:** Unconditional upper bound sharpening $c_n \le \frac{\sqrt{3}}{2} - \delta_0$ via curvature–crystallinity frustration.
- **H4:** Second-order collective tensegrity (`Tensegrity2.lean`: Connelly prestress stability + quartic polynomial release).
- **H5 (Skeptical/Null Counterweight):** Cycle 15's Arm-F winners track $c_n \cdot n^{1/6} = 0.943, 0.905, 0.913$ ($\approx 0.92\, n^{-1/6}$) and `n = 129, 217` already got 90%+ of $c_n$ from pure $A_2$; test whether $c_n$ decays as $O(n^{-1/6}) \to 0$ or stays bounded away from $0$ on adversarial non-Loeschian $n \le 1050$.

---

## 3. Stage 2 Cross-Challenge & Proof Breakthroughs (`ctx_6aa4917decc0`)

### Lead Researcher Critiques & Proof Upgrades
1. **Zero-`BoxBM`, Zero-Measure H1 Upgrade:** Eliminated Stage 1's `polyArea`–`volume`–`BoxBM` bottleneck completely via 1D piecewise-cosine support function $h_P(\theta)$, `[ε, π - ε]` zero-Fourier Sturm/Wirtinger split (`2 polyArea P ≤ (1/4) ∫ (w^2 - w'^2)`), and exact arc sum (`polyArea P ≤ (m/4) sin(π/m) D^2 ≤ (π/4 - π^3/(32 m^2)) D^2`, 90× sharper than `supCos`).
2. **Zero-Zorn, Zero-Van-der-Corput H2 Architecture:** Replaced Pál/Zorn completion + Van der Corput with convex lattice Pick + cubic edge-length cap deficit + elementary per-edge maximization $\max_{b > 0}(\frac{1}{2}b - c \frac{g^3}{D} b^3) = c' D^{1/2}/g^{3/2}$ summed over distinct $A_2 \setminus \{0\}$ vectors.
3. **H3 Rebuttal:** Showed interior `1-1-√3` obtuse triangles are merely diagonal flips of fixed $60^\circ$ $A_2$ rhombi (not zero-slack rotation modes), while recommending deferral of mesoscopic $W \asymp \sqrt{D}$ rigidity to Cycle 17.

### Carbon High Stage 2 Verification, Gap-Catch & Closure
1. **H1 Confirmed 100% Watertight (~450 lines Lean 4):** Verified every sign, `[ε, π - ε]` limit, constant (`16(1 + √3/π)/π^2 = 2.51492 ≤ 3`), non-collinearity (`n ≥ 3`), and `m = 5` `DefectBridge` arithmetic (`D^250 ≤ C D^212`), plus found two repo API shortcuts (`BezdekFodor8.CyclicPoly.perim_le` gives `polyPerim P ≤ π D` in 5 lines; `Tensegrity.frontier_eq_extremePts_of_h_lt_top` + `Release.exists_diam_partner_of_frontier` give `|E_D| ≥ m/2` in 12 lines).
2. **H2 2D-Strip Gap Caught & Closed in 6 Lines (`w'^3` Jump-Telescoping Lemma!):**
   - Caught that Lead's 2D nearest-point strips required `polyArea Q ≤ volume Q` (opposite of `VoronoiPacking.volume_convexHull_le_polyArea`).
   - Replaced 2D strips completely with a **6-line pure-1D lemma** reusing H1's `w(θ)`:
     $$\frac{\pi}{4} D^2 - \mathrm{polyArea}(P) \ge \frac{1}{8}\int_0^{2\pi} w'^2\,d\theta,\qquad (w'^3)' = -3 w w'^2 \ge -3 D w'^2 \implies \frac{\pi}{4} D^2 - \mathrm{polyArea}(P) \ge \frac{1}{48 D}\sum_{i=0}^{m-1} \ell_i^3!$$
   - Streamlined Pick via right-triangle involution + 4-piece bounding box + `VoronoiPacking.convexHull_subset_fan_triangles` diagonal cancellation, and primitive sum via 45-line dyadic shells (`(√2)^k` + `R^{-5/2} g_i`).

---

## 4. Converged Cycle 16 Decision (Tiered `H1 + H2 + Sealed H5`)

1. **Phase 1 Opus `xhigh` Independent Audit (Mandatory Gate):** Audit all H1/H2 mathematical steps, constants, novelty, and the sealed H5 pre-registration spec + pure-$A_2$ Loeschian cliffs BEFORE Lean coding or running H5.
2. **Track 1 (Primary Lean Deliverable — `Erdos103/HullDefectScaling.lean`, ~450 lines):** Unconditional `c_n ≥ 0`, `polyPerim P ≤ π D`, sharp `polyArea P ≤ (m/4) sin(π/m) D^2 ≤ (π/4 - π^3/(32 m^2)) D^2`, unconditional `D ≤ 3 |extremePts A|^2` and `|extremePts A| = Ω(n^{1/4})` (`∀ n ≥ 3`), conditional `|E_D(A)| ≥ |extremePts A|/2` (`n ≥ 4, h n < ⊤`), and sharp `DefectBridge` upgrade `∀ m ≥ 5` (`s > n^{1/5}`).
3. **Track 2 (Co-Primary Lean Deliverable — `Erdos103/LatticeSecondOrder.lean`, ~500 lines, gated on Track 1 green):** Pure-1D `w'^3` jump-telescoping `(π/4) D^2 - polyArea P ≥ (1/(48 D)) ∑ ℓ_i^3`, fan-triangle lattice Pick upper bound, dyadic-shell bound `|S| ≤ (π/(2√3)) D^2 + C D^{2/3}` for all finite `S ⊂ A_2`, yielding `c_n(A_2) ≤ C' n^{-1/6} → 0` and universal `limsup c_n(Λ) ≤ 0` for all unit-separated planar lattices `Λ`.
4. **Track 3 (Fully Sealed H5 Adversarial Scaling Audit — `docs/specs/cycle16_h5_scaling_spec.md` + `experiments/probe_c16_h5_scaling.py` committed BEFORE running):** Order-invariant, exchangeable-seed sparse $O(n)$ SLTP across 5 adversarial Loeschian cliffs `n ∈ {331, 468, 662, 876, 1045}` (`c_n(A_2) ∈ [+0.078, +0.111]`), exact `Fraction` oracle, 4-part KKT + finite-move rattler verification (`ε ≥ 1e-6`).
5. **Deferred cleanly:** H3 (Cycle 17, informed by H5 outcome) and H4 (`Tensegrity2.lean`, lower priority than H1+H2).
