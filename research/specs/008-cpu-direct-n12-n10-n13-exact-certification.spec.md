# Spec 008 — Exact Global Optimality & Strict Uniqueness Certification for `n = 12`, `n = 10`, and `n = 13` (Erdős Problem #103)

- **Spec ID:** `008-cpu-direct-n12-n10-n13-exact-certification`
- **Date:** 2026-12-09
- **Branch:** `research/103-gpu`
- **Predecessor Evidence:** `C063`–`C066` (`[V]`, `research/audits/021-phase0-cpu-l3-closure-audit.md`), `research/debates/009-post-phase0-cpu-direct-n12-n10-abduction.md`, `research/decisions/015-cpu-direct-n12-n10-and-n13-gate0-decision.md`, and Gate 0 feasibility probe `gpu_certified/results/gate0_n12_n10_n13_feasibility.json` (`[L-PROBE]`).
- **Compute Envelope:** Local 18-core Apple M5 Pro CPU (`0` Colab GPU Compute Units).
- **Hard Immutability Boundary:** ZERO edits to frozen `n = 11` artifacts (`proofs/n11_exact/*`, `N11Gate2/*`, `Erdos103/*`, `Challenge.lean`, `Solution.lean`, `paper_n11/*`, `experiments/*`) or sealed Phase 0 files (`research/specs/007-*`, `research/seals/007-*`, `research/oracle.md`, `gpu_certified/colab/benchmark0_colab_probe.py`, `gpu_certified/colab/phase0_colab_starter.ipynb`, `gpu_certified/README.md`, `gpu_certified/docs/*`). Quarantined holdout `experiments/results/cycle19_witnesses_and_coords.json.gz` remains strictly unopened.

---

## 1. Target Mathematical Theorems

For each target size $n \in \{12, 10, 13\}$ (executed in strict order `n = 12` -> `n = 10` -> `n = 13`), produce an independently replayable, exact Layer-1 certificate proving:
1. **Exact Global Optimality (`D(n) = D_n^*`):** For every $n$-point configuration $A \subset \mathbb{R}^2$ with $\min_{i \neq j} \|a_i - a_j\| \ge 1$, $\operatorname{diam}(A) \ge D_n^*$, attained by the certified canonical packing $S_n^*$.
2. **Exact Strict Congruence Uniqueness (`h(n) = 1`):** Every $n$-point unit-separated configuration $A \subset \mathbb{R}^2$ with $\operatorname{diam}(A) \le D_n^*$ is strictly Euclidean-congruent (by rigid isometry in $E(2)$) to $S_n^*$.
3. **Exact Algebraic Characterization of $(D_n^*)^2$:**
   - **`n = 12`:** Exact radical closed form $(D_{12}^*)^2 = 5 + 2\sqrt{3}$ (monic irreducible minimal polynomial $P_{12}(z) = z^2 - 10z + 13$), with all normalized frame coordinates $q_{f,i}^* \in \mathbb{Q}(\sqrt{3})$.
   - **`n = 10`:** Exact rational Krawczyk contraction root $(q_0^*, u_{10}^*)$ on frame `0` (radius $\le 10^{-28}$), plus exact monic irreducible degree-22 minimal polynomial $P_{10}(z) \in \mathbb{Z}[z]$ verified via exact Sturm isolation (and rational/symbolic verification against the Krawczyk bracket).
   - **`n = 13`:** Exact rational Krawczyk contraction root $(q_0^*, u_{13}^*)$ on frame `0` (radius $\le 10^{-28}$), plus exact monic irreducible degree-18 minimal polynomial $P_{13}(z) \in \mathbb{Z}[z]$ verified via exact Sturm isolation (and symbolic resultant / rational verification against the Krawczyk bracket).

---

## 2. Mandatory Layer-1 Soundness & Completeness Contract (4 Debate 009 Locks)

Every certificate and both independent Layer-1 verifiers (zero-dependency pure-Python `stdlib`-only verifier AND streaming `< 50 MiB` RSS C++20 verifier) MUST enforce ALL four invariants with **zero floating-point proof trust**:

1. **Lock 1 — Normalization-by-$\operatorname{diam}(A)$ Reduction & Exact Integer Cutoff $L_n$:**
   - Any candidate $A$ with $\min_{i \ne j}\|a_i - a_j\| \ge 1$ and $d := \operatorname{diam}(A) \le D_n^*$ is rigidly normalized by $1/d$ on an attained diameter pair $(a_0, a_1) \mapsto ((0,0),(1,0))$, yielding free points $q_1, \dots, q_k \in [0,1] \times [-\sqrt{3}/2, \sqrt{3}/2] \subset [0,1] \times [-7/8, 7/8]$ ($k = n - 2$) satisfying $\|q_i - q_j\|^2 \le 1$ and $\|q_i - q_j\|^2 \ge 1/d^2 \ge 1/(D_n^*)^2 = u_n^* \ge L_n / U_n^2$.
   - Locked grids & exact integer cutoffs (verified by $L_n \cdot z_{\mathrm{hi,num}} \le U_n^2 \cdot z_{\mathrm{hi,den}}$):
     - **`n = 12`:** $4 \times 8$ dyadic Grid B, $U_{12} = 2^{25} = 33{,}554{,}432$, $L_{12} = 133{,}020{,}603{,}725{,}856$.
     - **`n = 10`:** $4 \times 8$ dyadic Grid B, $U_{10} = 2^{25} = 33{,}554{,}432$, $L_{10} = 145{,}965{,}703{,}161{,}741$.
     - **`n = 13`:** $4 \times 9$ Grid, $U_{13} = 9 \cdot 2^{25} = 301{,}989{,}888$, $L_{13} = 9{,}184{,}044{,}689{,}683{,}951$.
   - Cell exclusivity check verified strictly in exact integer arithmetic: squared cell diagonal $\Delta x^2 + \Delta y^2 < L_n$ (so no closed cell can hold two distinct free points even on shared edges/vertices).

2. **Lock 2 — Exact Full-Orbit $V_4$ Lexicographic-Minimum Root Canonicality:**
   - For all $n \in \{12, 10, 13\}$ (including even $k = 10, 8$ where `ucnt == k/2` ties occur), a compatible $k$-subset $S$ of the valid cell pool $\mathcal{G}$ is canonical **if and only if**:
     $$S = \min_{\mathrm{lex}} \bigl\{\mathrm{sort}(S),\; \mathrm{sort}(\sigma_x(S)),\; \mathrm{sort}(\sigma_y(S)),\; \mathrm{sort}(\sigma_x\sigma_y(S))\bigr\}.$$
   - Both verifiers regenerate $\mathcal{R}_n$ from scratch and verify exact bijection with the certificate's root stream (`75,114` for `n = 12`, `61,726` for `n = 10`, and exact `4x9` full-grid canonical cliques / post-2-sweep roots for `n = 13` — for `n = 13`, any root pruned by Pass 0 / 2-sweep FBBT is independently re-verified by the Layer-1 verifier during root enumeration, leaving zero unverified omissions!).

3. **Lock 3 — Single-Root Square-Root-Free Frame Congruence (`h(n) = 1`, NOT `h(n) <= |F|`):**
   - For `n = 12`: exact algebraic coordinates of $S_{12}^*$ in $\mathbb{Q}(\sqrt{3})$ (verified directly in exact `a + b*sqrt(3)` arithmetic: all 21 unit edges $= 1$, all 6 diameter edges $= 5 + 2\sqrt{3}$, all inactive pairs strictly in $(1, 5 + 2\sqrt{3})$), with all $6$ frames derived rigidly from frame `0` (in fact $D_3$-equivalent to frame `0` up to $V_4$!).
   - For `n = 10` and `n = 13`: certify **ONE** canonical root $(q_0^*, u_n^*)$ on frame `0` via exact rational Krawczyk contraction (`||I - Y J(Q_0)||_inf < 1` and `N(Q_0) subset int(Q_0)` verified purely in `Fraction` arithmetic, plus all inactive pairs strictly separated from `1` and `z` across the entire box $Q_0^*$). Propagate every other diameter frame $f$ from $Q_0^*$ via the **exact square-root-free quadratic rigid motion** using unit vector $\Delta_f = q_{0,b_f}^* - q_{0,a_f}^*$ (which satisfies $\|\Delta_f\|^2 = 1$ identically at $(q_0^*, u_n^*)$), ensuring every certified frame $Q_f^*$ represents the exact same Euclidean congruence class as $Q_0^*$.

4. **Lock 4 — Exact Interval-Tolerant Lemma 3.1 Local Uniqueness (`qf in {8, 2, 0}`) + Outward $Q_f^*$ Containment:**
   - For each certified frame $f$ and all $4k$ signed coordinate basis vectors $v = \pm e_m$, certificate stores exact rational nonnegative weights $w_{v,e} \ge 0$ (`e` ranging over active unit edges and non-anchor active diameter edges).
   - Verifiers compute $\mathbf{r}_v = v - \sum_e w_{v,e} \mathbf{A}_e(Q_f^*)$ in exact outward rational interval arithmetic over $Q_f^*$, compute $E_v = \sum_{m=1}^{2k} \max(|r_{v,m,\mathrm{lo}}|, |r_{v,m,\mathrm{hi}}|)$, and verify strictly in exact $\mathbb{Q}$:
     $$E_v + R_f \sum_{e} \mathrm{qf}_e w_{v,e} < 1, \quad \mathrm{qf}_e \in \{8\text{ (free-free unit)},\; 2\text{ (anchor-free unit)},\; 0\text{ (non-anchor diam)}\}.$$
   - Every local leaf carries explicit `(frame_id f, v4_op g, perm pi)` (bijection checked on `{0..k-1}`) and is verified strictly against the **outward endpoints** of the $V_4$-transformed interval box $\tilde{Q}_f^* = g(\pi(Q_f^*))$:
     $$\forall m \in \{1,\dots,2k\}: \quad \max\!\left(\frac{h_m}{U_n} - \tilde{q}_{m,\mathrm{lo}},\;\; \tilde{q}_{m,\mathrm{hi}} - \frac{\ell_m}{U_n}\right) \le R_f.$$
   - All non-local leaves (`interval`, `cone`, `farkas`) and interior binary `split` nodes use strictly exact integer/rational verification with `leaves == roots + splits`, zero float trust, and strict `int64_t` range checks prior to narrowing.

---

## 3. Deliverables & Acceptance Gates (PASS / KILL)

### Deliverables (Strictly Isolated Outside Frozen `n = 11`)
- Unified C++20 certificate generator & streaming `< 50 MiB` Layer-1 verifier: `gpu_certified/phase1/cert_engine.cpp` (compiled binaries strictly in gitignored `scratch/cert_n12_n10_n13/`).
- Independent zero-dependency pure-Python (`stdlib`-only) Layer-1 exact verifier: `gpu_certified/phase1/verify_exact_cert.py` (verifies Krawczyk / $\mathbb{Q}(\sqrt{3})$, quadratic frame propagation, interval Lemma 3.1, full-orbit $V_4$ `min_lex` root set, and every single B&B leaf in exact `int`/`Fraction` arithmetic!).
- Exact certificates & provenance receipts (or compact streaming binary/JSON.gz archives + receipts):
  - `proofs/n12_exact/` (`n12_certificate.json.gz`, `n12_verification_receipt.json`)
  - `proofs/n10_exact/` (`n10_certificate.json.gz`, `n10_verification_receipt.json`)
  - `proofs/n13_exact/` (`n13_certificate.json.gz`, `n13_verification_receipt.json` — included per Gate 0 `INCLUDE_N13`, gated on clean closure at `<= 5,000,000` leaves and `0` unresolved unit boxes; if `n = 13` exceeds `5,000,000` leaves or `15 min` wall time on 18 cores, `n = 13` is cleanly marked `DEFERRED [U]` while `n = 12` and `n = 10` proceed independently!).

### Exact Pre-Registered PASS / KILL Gates
- **Gate C1 (Certificate Closure & Exact Dual Replay — per size $n$):**
  - `n_capped_roots == 0`, `n_unresolved_unit_boxes == 0`, `leaves == roots + splits`.
  - **BOTH** independent verifiers (`verify_exact_cert.py` zero-dependency pure Python AND streaming C++20 verifier with standalone peak RSS `< 50.0 MiB` and `0` UBSan errors) exit `0` with identical leaf/split/type/depth counts (`tol = 0`).
- **Gate C2 (Adversarial Tamper & Non-Exclusion Suite — per size $n$):**
  - `0` false exclusions on all Huang $V_4$-reflected diameter-frame placements.
  - `100%` rejection on adversarial tamper mutations (deleted root, weakened `L_n`, invalid Farkas weight, corrupted split cover, out-of-ball local leaf, invalid `pi` non-bijection, `2^32`-wrapped slot label, tampered Krawczyk/Lemma 3.1 weight).
- **Gate C3 (Independent `L3 xhigh` Audit & Repo Integrity):**
  - Independent unexposed `L3 xhigh` audit (`Audit 022`) returns **`VERDICT: PASS [V]`** with `0` blockers.
  - `assay verify research/seals/007-gpu-certified-geometry-phase0-v11.seal.json` -> `8 checked, 0 failed`, `assay lint --strict-repo` -> `0` hits, `0` frozen `n = 11` edits, `0` binaries in `gpu_certified/` or `proofs/`.
