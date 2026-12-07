# Decision 010: Standalone `n = 11` Paper Architecture & Title Shortlist (Converged from Debate 005)

- Date (UTC): 2026-12-07T01:23Z
- Debate Log: `research/debates/005-cycle30-n11-paper-design-abduction.md`
- Verified Proof Base: `proofs/n11_exact/` (`7daa2ece...`, `d856fec6...`, Audit 007 `VERDICT: PASS [V]`, `C035`–`C037`)

## 1. Converged Manuscript Architecture

1. **Primary Target Venue & Positioning:**
   - **Preprint / Archive:** arXiv `math.MG` (primary), `math.CO` (secondary) + Zenodo archive holding the bit-frozen `22.95 MB` exact certificate and `695`-line zero-dependency stdlib verifier.
   - **Journal Target:** **Result-first discrete-geometry paper for *Discrete & Computational Geometry*** (combining `Card-1`'s crisp result-first structure with `Card-3`/`Card-4`'s visual & mathematical explanation of the `0.106748 rad` pocket-boundary arc and Anchor Active-Cone Pruning, while stripping all overclaims killed in Phase 2).
2. **Bit-Frozen Computational Artifacts (Zero Re-Audit Churn):**
   - Keep `proofs/n11_exact/n11_certificate.json.gz` (`7daa2ece...`) and `proofs/n11_exact/verify_n11_certificate.py` (`d856fec6...`) **100% unchanged** (`verify_n11_certificate.py` ALREADY certifies `P_11`, Sturm isolation, `L_11`, all `45` pairs of `B_10*`, the `B_{1/20}` open disk, all `6` pure-integer Lemma 3.1 frames, and all `75,790` roots / `877,040` leaves!).
   - Prove `|Sym(B_10*)| = 1` via the newly verified **3-line pure graph-theoretic proof** from the certified contact graph (`v_7` unique unit-deg 5; `v_8` vs `v_9` outer unit-neighbor diam-degree multisets `{2,2}` vs `{3,1}`; triangle `(7,8,9)` non-collinear -> `φ = id`).
   - Transparently disclose the Trusted Computing Base (CPython exact integer/`Fraction` arithmetic + short pen-and-paper reductions; not Lean end-to-end; literal JSON integer scan `0` bools/`0` floats addressing Audit 007 O2).
3. **Section & Figure Blueprint (7 concise sections + Appendix, 4 TikZ figures):**
   - `§1` Introduction, Main Theorem (`D(11) = √z_11*`, `h(11) = ∞`, `h(7)=1, h(8)=∞, h(9)=1, ..., h(11)=∞`), and relation to Bateman–Erdős, Bezdek–Fodor, and Huang (2026).
   - `§2` Exact $\mathbb{Q}(z_{11}^*)$ Core $B_{10}^*$, 3-Line Asymmetry Proof ($|\mathrm{Sym}(B_{10}^*)|=1$), and Injective Rattler Disk $B_{1/20}(p_{11}^{\mathrm{cert}})$ (`D(11) <= √z_11*` and conditional `h(11) = ∞`).
   - `§3` Zero-Loss Normalization, Grid B (`75,790` roots), and the Pocket-Boundary Diameter Arc (`0.106748 rad`, motivating why naive core-only branching stalled at depths `253–298` on `7` roots — strictly framed as an observation of our baseline, not a universal divergence theorem).
   - `§4` Extremal $m(A)$-Minimality Reduction and Scale-Free Anchor Active-Cone Pruning (explicit quantifier proof for unknown $D^* = D(11) \le \sqrt{z_{11}^*}$ via $U^2/(D^*)^2 \le S_{\max}(B)$ and collinear degree-2 counterexample showing why explicit $h \in \mathbb{Z}^2$ is required).
   - `§5` Exact Pure-Integer Lemma 3.1 Subcore Rigidity (`6 × 32` directions) and Global Proof Tree (`877,040` leaves, `52` local leaves hitting all `6` frames).
   - `§6` *(Optional `L3`-Gated Upgrade — Pending User Approval & Independent `L3` Audit 008)* Active-Degree-0 Monotonicity Theorem: **every** optimal 11-point set $A \in \Omega(D(11))$ is isometric to $B_{10}^* \cup \{p\}$ for some $p \in \overline{\mathcal{P}}(B_{10}^*)$ (without claiming unchecked `deg >= 3` boundary injectivity or unproved 2-disk topology!), yielding **Corollary (Erdős #99 at `n = 11`):** every optimal 11-point configuration contains a unit equilateral triangle `(7, 8, 9)` (sharp contrast with triangle-free `n = 9`).
   - `§7` Reproducibility, Dual Independent Verification (`PASS`, clean-room `0` failures, `138/138` non-exclusion, `39/39` tamper rejections), Trusted Computing Base, and Open Boundaries (`n = 10`, `n >= 12`).
   - **4 TikZ Figures:** (1) `B_10*` with 12 unit edges, 6 diameter edges, equilateral triangle `(7,8,9)`, and certified disk `B_{1/20}`; (2) Zoomed rattler pocket showing the `0.106748 rad` `m = 7` diameter arc and corner `p_H`; (3) Anchor Active-Cone geometry (`h ∈ Z^2` separating `Cand_U` from `Cand_D`) alongside the collinear degree-2 counterexample; (4) Normalized Grid B (`4 × 8`) + proof-architecture dependency flow.

## 2. Final Title Shortlist (Pending User Selection)

1. **Candidate A (Carbon High converged — explicit Erdős #103 + continuum, 14 words, zero symbols):**
   > *"Exact Minimum Diameter and Continuum Multiplicity of Eleven Unit-Separated Planar Points: Erdős Problem #103"*
2. **Candidate B (Astra High converged — ultra-crisp classical DCG style, 10 words, Erdős #103 in abstract):**
   > *"Minimum Diameter and Infinite Multiplicity for Eleven Unit-Separated Planar Points"*
3. **Candidate C (Closest to user's original phrasing with exact unit-separation fix, 15 words):**
   > *"The Minimum Diameter of Eleven Unit-Separated Planar Points and the Infinite Multiplicity of Optimal Configurations"*

## 3. Two User Confirmations Needed Before Drafting LaTeX

1. **Final Title Choice:** Candidate A, B, or C (or custom tweak).
2. **Include §6 Active-Degree-0 Universal Core & Equilateral-Triangle Corollary (Zero Certificate Changes)?**
   - **Recommended:** YES — run a fast independent `L3` deductive verification (`Audit 008`, ~5 minutes) on the 10-line Active-Degree-0 Monotonicity Lemma + 3-line `|Sym(B_10*)| = 1` proof first; include as Theorem 2 / Corollary 1.2 ONLY if `L3` issues `VERDICT: PASS [V]`, otherwise ship strictly with the already-`[V]` `m`-minimal scope!
