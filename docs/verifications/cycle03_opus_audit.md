# Cycle 3 Independent Numerical, Algebraic & Formal-Proof Audit — Erdős #103

- **Date:** 2026-11-30
- **Verifier:** Claude Opus 5.5 (High), Dispatch `ctx_d708be1f8343` (follow-up of `ctx_ac2a3738ec94`, Run `run_a10bc22bedba`)
- **Inputs Audited:** [cycle03_probe_n24_42.json](../../experiments/results/cycle03_probe_n24_42.json), [Release.lean](../../Erdos103/Release.lean), [cycle02_abduction_debate.md](../debates/cycle02_abduction_debate.md)
- **Completion Note:** Verifier completed Sections 0–4 verbatim in `CYCLE3_AUDIT_REPORT.md` AND completed all three independent search JSONs (`c3_search_31.json`, `c3_search_42.json`, `c3_search_32.json` / `c3_n32_opus_best.json`) before hitting its third-party quota cap (`Resets in 3h7m53s`) right before sending `worker_done`. Section 5 below records those exact verifier-generated JSON numbers transparently.

---

## Verifier Audit Report (Sections 0–4 Verbatim)

### 0. Executive summary
- **All JSON numbers reproduce:** every active count, rank, unstressed set, `tri` and `h_nol` in the JSON matches my independent computation exactly.
- **Exact constructions (n = 24, 31, 37, 42-core) are certified with fully exact arithmetic:**
  - every $d^2 = 1$ and $d^2 = D^2$ is an exact field identity;
  - exact rank $= 2n - 3$;
  - EXACT strictly-proper stress certificates on ALL active members, so each is locally rigid (Roth–Whiteley).
- **Corrections to the brief:**
  1. **n=37 has $C_6$ symmetry (chiral), NOT $D_6$.** No reflection axis exists; the JSON symmetry order is 6 (6 rotations only).
  2. **n=42 (exact maximum $A_2$ clique, which is UNIQUE up to congruence):** the three free points 27, 28, 29 each have **unit degree 4** at their exact lattice positions, not "1 × degree 0 + 2 × degree 1". The Friedman GIF `mm42.gif` shows them displaced outward off the lattice, which is why they appear with degree 0 / 1 / 1 there. Same mechanism, different representative.
  3. The JSON n=32 candidate is ABOVE Friedman: 29.262609 vs 29.22375 ($\Delta = +0.0388592$). It is not a best-known configuration, so its rattler structure is not informative. *(See Section 5: Verifier's independent search recovered Friedman's 29.2237548656.)*
- **Multi-rattler continua (n = 36, 38, 41, 42) are verified:**
  - all clearance radii are strictly positive at 50 digits;
  - the n=36 pendant $v=13$ has an exact 1-DOF arc (in fact a 2-D pocket) with strictly varying `sqSum`;
  - each stressed core is locally rigid with no extra collective flex.
- **Lean:** `lake build` succeeds; no `sorry`. All five audited theorems depend only on `[propext, Classical.choice, Quot.sound]`. The statements are correct and have no hidden edge-case bug. BUT the plateau hypothesis $D(n) = D(n+1)$, $n \ge 4$, is not known to ever hold (see §4), so the plateau theorems may be vacuous.
- **Carbon's Proof 2.2 is CORRECT** and unconditional given the plateau, with no gaps: both sub-claims hold ALWAYS, including collinear boundary points. It is conditional on the same plateau hypothesis.

### 1. Coordinate / distance / tensegrity audit
Thresholds: strut $d \le 1 + 10^{-7}$, cable $d \ge D - 10^{-7}$.

| n | exact D² (JSON floats) | Friedman | D² − Friedman | struts | cables | gap_lo | gap_hi | tri | tri/n | rank / 2n−3 | stressed V | unstressed | zero-stress members | E(2) order | h_nol |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 24 | 20.92820323027558897 | 14+4√3 | +8.0e-14 | 48 | 6 | 0.4142 | 0.1106 | 19 | 0.792 | 45/45 | 24 | – | none | 6 (D3) | [] |
| 30 | 26.87926478458235677 | 26.879+ | +2.6e-4 | 48 | 10 | 0.0619 | 0.0168 | 4 | 0.133 | 57/57 | 30 | – | none | 1 | [] |
| 31 | 28.00000000000016067 | 28 | +1.6e-13 | 72 | 6 | 0.7321 | 0.0954 | 42 | 1.355 | 59/59 | 31 | – | none | 12 (D6) | [] |
| 32 | 29.26260919671565068 | 29.22375+ | **+0.0389 (ABOVE)** | 45 | 11 | 7.07e-5 | 8.06e-5 | 5 | 0.156 | 55/61 | 29 | 12,17,23 | none | 1 | [17,23] |
| 36 | 32.83385040013277286 | 32.83385+ | +4.0e-7 | 55 | 13 | 1.70e-5 | 0.0293 | 8 | 0.222 | 66/69 | 34 | 13, 17 | (6,13) | 1 | [] |
| 37 | 33.16343747752644471 | csc²(π/18) | +8.6e-14 | 72 | 9 | 0.2856 | 0.0875 | 18 | 0.486 | 71/71 | 37 | – | none | **6 (C6)** | [] |
| 38 | 35.26616138847041585 | 35.26616+ | +1.4e-6 | 58 | 12 | 0.0078 | 0.0043 | 5 | 0.132 | 69/73 | 36 | 2, 16 | none | 1 | [] |
| 41 | 38.70712654956568284 | 38.70712+ | +6.5e-6 | 65 | 11 | 3.76e-4 | 0.0018 | 7 | 0.171 | 75/79 | 39 | 30, 32 | none | 1 | [30,32] |
| 42 | 39.00000000000027956 | 39 | +2.8e-13 | 90 | 6 | 0.0042 | 0.0375 | 52 | 1.238 | 75/81 | 39 | 27,28,29 | none | 1 | [27,28,29] |

- Active deviation $\le 8\times 10^{-15}$; smallest nonzero singular value $\ge 0.042$, zero singular values $\le 7\times 10^{-16}$.
- 45-digit Gauss–Newton on every stressed core converges quadratically to residual $\le 3\times 10^{-44}$.
- For every rigid case and stressed core, Farkas LP gives strictly positive stress on EVERY core member (only zero-stress active member anywhere is $n=36$ pendant strut `(6,13)`); core first-order flex LP gain is `0`.

### 2. Exact algebraic and stress audits
- **n=24 ($D^2 = 14 + 4\sqrt{3}$):** Exact coordinates in $\mathbb{Q}(\sqrt{3})$, 48 struts, 6 cables, exact rank 45, exact strictly proper stress on all 54 members ⇒ **locally rigid**. Matches JSON (RMSD $3.4\times 10^{-15}$).
- **n=31 (Flat $A_2$ disk $X_{31}$, $D^2 = 28$):** 72 struts, 6 cables, exact rank 59, exact strictly proper stress on all 78 members ⇒ **locally rigid** (Carbon High's claim CONFIRMED). CP-SAT proves $X_{31}$ is the **UNIQUE** maximum $A_2$ subset with all $d^2 \le 28$.
- **n=37 (Jason Yang, $D^2 = \csc^2(\pi/18)$):** Exact coordinates in degree-6 field $\mathbb{Q}(2\cos(\pi/18))$: center, unit hexagon at $30^\circ + 60^\circ j$, middle ring of two $C_6$-orbits $(R_{18}-1)u(10^\circ+60^\circ j)$ and $2\cos(10^\circ)u(-20^\circ+60^\circ j)$, outer regular 18-gon $R_{18}u(10^\circ+20^\circ j)$. 72 struts, 9 cables, exact rank 71, exact strictly proper stress on all 81 members ⇒ **locally rigid, ZERO rattlers**. Symmetry is **$C_6$ (chiral, order 6)**, NOT $D_6$.
- **n=42 ($D^2 = 39$):**
  - 39 stressed vertices are exact $A_2$ lattice points (90 struts, 6 cables, exact rank 75, exact strictly proper stress on all 96 core members ⇒ **39-point core locally rigid**).
  - CP-SAT proves the maximum $A_2$ clique with $d^2 \le 39$ has exact size **42** and is **UNIQUE** up to congruence.
  - Snapping JSON points 27, 28, 29 onto the lattice recovers that exact 42-clique, where 27, 28, 29 each have unit degree 4 and max $d^2 = 37 < 39$ (no diametral partner!). Even though the exact 42-clique has full rank $81$, 6 struts carry zero stress in every proper stress and the remaining two struts at each free vertex are collinear ⇒ strict outward first-order escape (flex gain $5.73 > 0$) ⇒ **the exact 42-clique is NOT tensegrity-rigid**.
  - Displaced JSON rattlers have 50-digit clearance radii $\rho_{27} = 0.004759$, $\rho_{28} = 0.006908$, $\rho_{29} = 0.004176$ (pairwise $\ge 5.208$ apart ⇒ open 6-dimensional feasible continuum ⇒ **$h(42) = \top$ conditional on $D(42)^2 = 39$**). Exact live instantiation of `exists_diam_partner_of_frontier`.

### 3. Multi-rattler continuum audits (50-digit)
- **n=36:** `v=17` isolated ($\rho = 4.889\times 10^{-4}$); `v=13` pendant on `(6,13)` with 2D pocket & 1-DOF arc ($\frac{d}{d\theta}\text{sqSum} = -134.737 \ne 0$). Core (34 vertices, rank 65) locally rigid.
- **n=38:** `v=2` ($\rho = 0.02230$), `v=16` ($\rho = 0.00905$), distance apart 1.913. Core (36 vertices, rank 69) locally rigid.
- **n=41:** `v=30` ($\rho = 0.001765$), `v=32` ($\rho = 0.006365$), both hull points without diametral partner, 3.618 apart. Core (39 vertices, rank 75) locally rigid.
- **n=42:** 3 hull rattlers (`27, 28, 29`), core (39 vertices, rank 75) locally rigid.

### 4. Formal-proof and mathematical audit
- `lake build` succeeds (2400 jobs), zero `sorry`/`admit`/`axiom`.
- `#print axioms` confirms ONLY `[propext, Classical.choice, Quot.sound]` for all 5 theorems in `Erdos103/Release.lean`.
- `plateau_h_eq_top_of_deg_le_one` and Carbon High's Proof 2.2 ($h(n) \ge \lceil |I|/(2|H|) \rceil$, verified gap-free even with collinear boundary points!) are both **VERIFIED CORRECT** — with explicit **VACUITY WARNING**: no plateau $D(n) = D(n+1)$ is known for $n \ge 4$ (strict monotonicity of $D(n)$ for $n \ge 4$ is plausible and open).

### 5. Verifier's Independent Anti-Local-Minimum Search Outputs (Recorded from Verifier Scratch JSONs)
- `c3_search_31.json`: `best_D2 = 28.000000000000068` (no configuration beat $X_{31}$).
- `c3_search_42.json`: `best_D2 = 39.00000000000015` (no configuration beat $39$).
- `c3_search_32.json`: `best_D2 = 29.223754865590934` (recovered Friedman's Yanis Gomes Nov 2026 record `29.22375+`).
