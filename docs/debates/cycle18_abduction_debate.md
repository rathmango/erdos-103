# Cycle 18 — Two-Stage Zero-Anchoring Abduction Debate & Decision Log

**Branch:** `research/cycle18` (branched cleanly from `research/cycle17` @ `0396912`)  
**Protocol:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` Rule 1, `assay` `I3`) with a **fresh, uncontaminated** Carbon High (`gemini-4-carbon-high`) session.

---

## 1. Stage 1 — Raw-Facts-Only Unanchored Divergence

### Raw Facts Provided to Partner (Zero Candidate Seeding)
- Complete Lean 4 theorem inventory through Cycle 17 (`0396912`, 7,331 build jobs, `0 sorry`, standard axioms only, including `SecondOrderBounds.lean` and `Tensegrity2.lean`).
- Opus-audited Cycle 17 `H4a v3.1` census numbers with all 10 mandatory Phase 2 Part B caveats (`3/71` jammed `curved_hex_0`, `0/9` winners jammed, `39` Stage-2-OK `|E⁺| > 0`, `22` exact-valid `[V]` certificates = `20` robust + `2` float-gap at `10⁻⁸`, `3` uncertified `|E⁺| > 0` winners blocked only by pinned Stage-1 rattlers `92/374/914`, Stage-3 model-level `κ > 0` at `217/697` with full-packing sub-optimality `[U]`, Tier B `18/56` jammed & `0/56` `|E⁺| > 0`).
- Verified primary-source literature status (Bateman–Erdős 1951, Bezdek–Fodor 1999, Groemer 1960 / Oler 1961 / Folkman–Graham 1969, Connelly–Whiteley 1996, Schürmann 2002/2006, Borodachov–Hardin–Saff 2014) and previously killed dead-ends from Cycles 1–17.

### Partner-Originated Stage 1 Findings, Self-Kills, & Competing Paradigms
- **Primary-Source Hygiene Catch (`[V]`):** Carbon High audited theorem signatures directly and caught 3 transcription slips in the brief (`h 5 = 1`, `h 8 = ⊤`, and `Eleven.lean` is unconditional reductions toward conjectured `h 11 = ⊤`).
- **Partner-Originated Breakthroughs (Scratch Probes):**
  1. **Zero-Triangulation `Q_{√3/4}(K)` Voronoi Rescue for Sharp Groemer–Oler (`H1`):** Dropping the `B(p, 1/√3)` cap on `W(p) = V(p) ∩ Q_{√3/4}(K)` tested with `0` violations across `41,500+` adversarial trials for `vol(W(p)) ≥ √3/2` (`p ∈ A \ E`) and `vol(W(v_i)) ≥ √3/2 - (√3/(4π) - 3/32) β_i` (`v_i ∈ E`), hitting exact analytic equality at all multiples of `60°` and implying `|A| ≤ (2/√3) polyArea P + (1/2) polyPerim P + 1` (`limsup secondOrderDefect n ≤ √3/2`).
  2. **Scratch Resolution of Opus Open `[U]` #8 & `6/6` Rattler-Lifted Winner Certification (`H5`):** Co-moving Stage-1 rattlers in an untruncated full-`n` LP certified all `6/6` `|E⁺| > 0` Tier-A winners in exact `Fraction` arithmetic; lifting Stage-3 quadratic arcs to all `n` points gave exact-`Fraction` strict diameter-ratio decrease on KKT winners `C15 217` (`-1.266 × 10⁻⁹` at `t = 10⁻³`) and `C16 697` (`-2.003 × 10⁻¹²` at `t = 10⁻⁴`), plus a `SLTP2` polish jump `c_506: 0.24072 → 0.24656`.
  3. **Consecutive Peak `n = 132` (`H4`):** Exploratory Wyckoff-barycenter SLTP over `n = 128..134` peaked at `c_132 = 0.43585`, still with `12` strict Stage-1 rattlers (`6..12` across `[128, 134]`).
- **Partner Stage 1 Self-Kills (`K1`–`K5`):**
  - `K1`: Conditional `h(n) → ∞` via toggling armchair doubled pockets (subsumed by `PlateauElimination`).
  - `K2`: Continuous second-order slider saddles as the cause of `0.436 → 0.221` large-`n` `c_n` decay (refuted: saddle escapes add `< 0.006`).
  - `K3`: Standalone 6-cap armchair constant optimization (`139×` larger `δ₀` but same qualitative theorem).
  - `K4`: Eliminating post-crossover rattlers by corner-pushing inside fixed pockets (generically activates `≤ 2` contacts, never cages).
  - `K5`: Naive signed normal-angle kite inequality for `Q_{√3/4}` (counterexample `diff = -25.05`).
- **Six Orthogonal Surviving Paradigms (`H1`–`H6`):**
  - `H1`: Zero-triangulation sharp Groemer–Oler (`limsup ≤ √3/2`).
  - `H2`: Support-localized second-order tensegrity under `h n < ⊤`.
  - `H3`: Strict sub-Oler upper bound (`limsup ≤ √3/2 - η₀`, high-risk mesoscopic frontier).
  - `H4`: Skeptical `[63, 136]` jamming-death crossover & magic-shell null test.
  - `H5`: Rattler-lifted full-`n` certification & `SLTP2` quadratic-arc audit closing Opus `[U]` #8.
  - `H6`: Large-`n` (`506, 902, 1057`) discrete T1 dislocation-dipole annealing.

---

## 2. Stage 2 — Lead Cross-Challenge, Counterexamples, New Theorems, & Synthesis

### Lead-Originated Critiques, Discoveries, & Counterexamples
1. **Challenge 1 (`H1` Sharp Groemer–Oler):**
   - Lead verified `1/(2√3) < √3/4` preserves `C_q ⊆ Q_{√3/4}(K)` identically via `VoronoiPacking`'s 3-line parallelogram law, verified exact `h = 0` surplus cancellation and `θ → 0⁺` slope `+0.125 θ > +0.04408 θ`, and challenged Carbon on `0 < h < 1/(4√3)` double-collar acute corners and `θ_i < 60°` coupling.
   - Carbon killed 4 naive `H1` shortcuts (fixed-`R` cap union, uncoupled outer strips, normal-angle vertex kites, untriangulated Folkman–Graham chord splits) and proposed a complete `thr = 1/2 - √3/4` proof using the 6-line `nlinarith` ear rectangle `R_ear(h_1)`, asymmetric sheared trapezoid (`I.3`), and coupled outer triangle `T_ext(φ_1)` (`(7/32) tan φ_1 ≥ (√3/(4π)) φ_1`).
   - **Lead Subcase `I.3` Subtlety Caught Before Phase 1:** Lead verified `T_ext(φ_1)` has a `+0.134` bisector margin against all `q_2`, converted `I.3` to the 4-corner convex quad `conv{BL, BR, TR, TL}` (minimum area `= √3/2` exactly), AND caught a critical subtlety to audit in Phase 1: a **third near-parallel hull edge `j_3`** (angle `< 10°` from `u_1`, `h_3 ≈ thr`) can clip `BL/BR` outside `Q_{√3/4}(K)` unless `Jmax` / polygon support bounds exclude it cleanly.
   - **Frozen-File Policy:** Keep `Erdos103/VoronoiPacking.lean` strictly untouched (copy needed elementary helpers locally into `SharpOler.lean` if `H1` passes Phase 1 Opus Audit-1/2).
2. **Challenge 2 (`H2` Counterexample + Virial Upgrade + New Theorems `2B` & `2C`):**
   - Lead constructed a counterexample to unconditional `∑ c > 0` on arbitrary `S ⊇ supp(v)` (a `v`-constant self-stressed sub-cluster inside `S`), proposing the dichotomy `2A` + two brand-new theorems: **`2B` (Complete Single-Vertex Zero-Slider & Universal Positive Local Stiemke Stress)** via 1D `v₀⊥` cable uniqueness (`dist(q_+, q_-) = 2 D > D ⇒ D ≤ ∑ s ≤ 1`, contradiction for `n ≥ 4`), and **`2C` (Non-Vacuous Hierarchical Rattler-Lifting on Arbitrary Unit-Separated Sets)**.
   - Carbon then discovered a **3-line virial proof that Case (ii) vanishes unconditionally when `S = supp(v)`** (`v p = v q` forces `p, q ∈ S`, zero boundary reactions, `0 = ½ ∑ s ‖p - q‖² = ½ ∑ s > 0`, giving **`∑ c = 2` unconditionally**!), sharpened `2B` down to **`n ≥ 3`** (handling equilateral `n = 3` in 10 lines, sharp at `n = 2`), and tightened `2C` into `2C.1` (quartic `c_4/c_2` sum-of-squares release lifting) and `2C.2` (strict diameter decrease lifting).

---

## 3. Converged Cycle 18 Decision & Sequenced Portfolio

1. **Gate 0 — Phase 1 Independent Opus `xhigh` Audit (6 Items):** Audit `H1` (`I.1–I.3` including Lead's third-edge `j_3` near-parallel check, and Step 2 `T_ext(φ_1)` vs all other hull edges), `Tensegrity2Local` (`2A` + `supp(v)` virial, `2B.1/2B.2` for `n ≥ 3`, `2C.1/2C.2`), and the pre-registration spec `docs/specs/cycle18_h5_h4_spec.md` BEFORE implementing or sealing.
2. **Track 1 (Co-Primary Lean — Execute FIRST): `Erdos103/Tensegrity2Local.lean` (`~500–650` lines, `0 sorry`):**
   - `exists_localized_second_order_obstruction_of_h_lt_top` (`2A`) & `exists_supp_cable_blocking_stress_of_h_lt_top` (`2A-Supp`, unconditional `∑ c = 2`),
   - `no_single_vertex_unilateral_escape_of_h_lt_top` (`2B.1`, `∀ n ≥ 3`) & `exists_pos_local_stress_every_vertex_of_h_lt_top` (`2B.2`, `∀ n ≥ 3`),
   - `lift_rattlers_quadratic_release` (`2C.1`) & `lift_rattlers_strict_diam_decrease` (`2C.2`).
3. **Track 2 (Flagship Geometric Lean — Execute SECOND iff Phase 1 Opus Audit-1/2 PASS): `Erdos103/SharpOler.lean` (`0 sorry`, zero edits to frozen `VoronoiPacking.lean`):**
   - `card_le_sharp_oler` (`|A| ≤ (2/√3) polyArea P + (1/2) polyPerim P + 1`),
   - `secondOrderDefect_le_sqrt3_div_two_add_inv` (`∀ n ≥ 3`) & `eventually_secondOrderDefect_lt_sqrt3_div_two_add` (`limsup ≤ √3/2`).
4. **Track 3 (Pre-Registered Empirical Audit — Sealed After Opus Audit-6): `docs/specs/cycle18_h5_h4_spec.md` + `experiments/audit_c18_rattler_lifted_and_crossover.py`:**
   - **Part 3A (`H5`):** Full-`n` untruncated rattler-lifted certification across all 71 Tier-A runs (`allow_status2_fallback = True`, exact-`Fraction` anchor, brute-force exact-integer all-pairs oracle + contact-monotonicity robustness flag) + exact-`Fraction` lifted quadratic-arc verification closing Opus Open `[U]` #8 + `SLTP2` nullspace-polish audit across all 9 Tier-A winners.
   - **Part 3B (`H4`):** Multi-seed exchangeable KKT-certified SLTP + rattler-lifted jamming audit across `14` strictly unexposed `n ∈ [63, 126]` + `4` post-crossover bridge values `n ∈ {128, 130, 132, 136}` (`18 × 6 = 108` runs) testing the recurring-rigidity null hypothesis for Erdős #103.
5. **Cleanly Deferred to Cycle 19:** `H3` (strict sub-Oler `limsup ≤ √3/2 - η_0`) and `H6` (large-`n` discrete T1 dislocation annealing at `n ∈ {506, 902, 1057}`).

---

### Post-Audit Superseding Note (`assay I7.b`, Opus Phase 1 Audit-6 & `v2` Re-Audit `C5`)
The Part 3B exposure framing and seed-portfolio terminology in item 4 above ("`14` strictly unexposed `n ∈ [63, 126]`" and "exchangeable") are **superseded before sealing** by [docs/specs/cycle18_h5_h4_spec.md](file:///Users/mingyu/erdos-103/docs/specs/cycle18_h5_h4_spec.md) (`cycle18-h5-h4-v2.1`) per [docs/verifications/cycle18_phase1_opus_audit.md](file:///Users/mingyu/erdos-103/docs/verifications/cycle18_phase1_opus_audit.md) (Audit-6 `B2`, `M7.e`) and [docs/verifications/cycle18_phase1_opus_v2_reaudit.md](file:///Users/mingyu/erdos-103/docs/verifications/cycle18_phase1_opus_v2_reaudit.md) (`NB1`, `NB2`, `C5`): the portfolio is a **Fixed 6-Seed Structural Portfolio** (not exchangeable), and the 18 integers are strictly stratified into `N_gate = {97, 103, 115, 121}` (100% unexposed), `N_desc = {63, 64, 67, 73, 79, 85}` (descriptive, `n = 85` seed-baseline disclosed), `N_exp = {91, 109, 125, 126, 128, 130, 132}` (disclosed prior exposure, never pooled into `N_gate`), and `N_bridge_unexp = {136}`.
