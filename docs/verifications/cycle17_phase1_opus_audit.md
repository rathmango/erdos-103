# Cycle 17 — Phase 1 Independent Audit (Opus, xhigh)

- **Role:** Independent Verifier (assay I2). Read-only on the repository (HEAD `c23655a`, `git status` unchanged: only the two pre-existing untracked docs).
- **as_of:** 2026-12-01T14:17Z
- **Independence (I2.c):** L3 per brief (different model family from the Lead and its debate partner, fresh context). **Exposure disclosure (I9.d):** I read `docs/debates/cycle17_abduction_debate.md`, which contains the proposer's reasoning and expected numbers (e.g. "−1.02", "11,138", cluster sizes 6/2/2/5). Every number below was re-derived from first principles or recomputed by my own scripts. I did **not** open any file in the Lead's scratch folder (I saw only its directory listing).
- **Input hashes (sha256, first 16 hex):** spec `49602b0b2f8cb829`, `cycle15_sltp_pilot.json` `8f75742f9990c721`, `cycle16_h5_scaling.json` `b659638867aee697`.
- **Scripts and outputs:** `<local-audit-dir>/c17_phase1_opus/` — `v1_armchair_separation.py` (+`v1_out.txt`), `v2_fubini.py` (+`v2_out.txt`), `v3_mutation_and_margins.py` (+`v3_out.txt`), `v4_spec_gauge_demo.py`, `v4c_strict.py` (+`v4c_out.txt`), `v4d_stage2.py`, `v4e_stage2.py` (+`v4e_out.txt`). These are Tier-3 local audit files (I7.a). Re-run them, or move them into Tier 1, before citing them as gate evidence.

## Verdict summary

| Item | Verdict | One-line reason |
|---|---|---|
| Audit-1 Armchair separation, diameter | **PASS** | Every case re-derived with exact margins > 0. 0 violations over 26,720 adversarial shifts at R ∈ {1000, 4000, 25000, 100003}. Mutation tests show each guard is necessary. |
| Audit-2 Fubini, R₀ = 25,000, corollaries | **PASS WITH NOTES** | The integral and constants are correct, and the claimed bound is valid but loose. The corollary needs a degenerate-lattice branch because `IsSeparated'` and `hsep` are not equivalent. |
| Audit-3 Literature novelty | **FAIL as framed** (Claim 2) / **PASS WITH NOTES** (Claim 1) | Claim 2 (no large-n minimiser is a lattice subset) was proved by **Schürmann 2002**, answering a question of Erdős. Claim 1 (liminf defect > 0) has no prior statement that I found [U]. |
| Audit-4 `Tensegrity2.lean` | **PASS WITH NOTES** | All three statements are true. Item 2 is the v-dependent second-order (Connelly–Whiteley) certificate, not "prestress stability". Item 3 is a two-line corollary of existing theorems. |
| Audit-5 H2.1 upper bounds | **PASS WITH NOTES** | The constants check out for all n (binding case n = 1: 1.050075 ≤ 1.1). The bound is weaker than the classical Oler-derived √3/2. Attribution needed. |
| Audit-6 H4a spec | **FAIL — revise before sealing** | On the archived data, Stage 1 as drafted **peels 4 of 9 Tier-A winners down to the empty set**. The Stage-2 cluster rule is gauge-dependent (491/491 vs 8/491 vertices). Stage 3 is ill-posed because the stress is not unique. There are also schema ambiguities. |

---

## Audit-1 — Separation and diameter of S(R, s) — **PASS**

Notation: d = √3/2. For a column k, y_k is the highest lattice value ≤ f(x_k) − H, and t_k = f(x_k) − H − y_k ∈ [0, 1).

**Key identity (no Lipschitz needed).** The lattice values in column k±1 are y_k + ½ + ℤ. Values with offset ≥ 1 are carved, because y_k + 3/2 ≥ f(x_k) − 0.005 > f(x_{k±1}) − H whenever |f(x_k) − f(x_{k±1})| < 0.5. So **the highest surviving core point of column k±1 is at height ≤ y_k + ½**. This gives exactly dy = f(x_k) − y_k − ½ = t_k + H − ½. Column k±1 is always carved, since |x_k| ≤ X_max − 1 implies |x_{k±1}| ≤ X_max − 1 + 0.866 < X_max. [V]

**Adjacent exclusion.** t_{k±1} ≡ t_k − ½ + δ (mod 1), with |δ| ≤ L·d ≤ 0.004352 and L = 1/199. If t_k ∈ [0.509, 1), then t_k − ½ + δ ∈ [0.004648, 0.504352). This interval lies inside [0, 1), so there is no wrap-around, and every value in it is < 0.509, so column k±1 places nothing. [V]

**`emod`.** (k+2) emod 4 = ((k emod 4) + 2) emod 4. So k emod 4 ∈ {0, 1} implies (k±2) emod 4 ∈ {2, 3}, for every k ∈ ℤ. In Lean 4, `%` on `ℤ` is `Int.emod`. [V]

**Lipschitz.** f(a) − f(b) = (b − a)(b + a)/(f(a) + f(b)). On |x| ≤ R/200, f ≥ (199/200)R, because (199/200)² = 0.990025 ≤ 1 − 1/40000. Hence |f(a) − f(b)| ≤ (R/100)/(2·(199/200)R)·|a − b| = |a − b|/199 **exactly**. This is the cleanest Lean route. [V]

**Exact margins** (`v3_out.txt`; rational √3 bracket; all must be > 0) [V]:

| Case | Margin |
|---|---|
| same-column single: H + t_lo − 1 | +0.014000 |
| single vs adjacent core: ¾ + (t_lo + H − ½)² − 1 | +0.014196 |
| adjacent exclusion: t_lo − ½ − L·d | +0.004648 |
| doubled vs same-column core: H + t_dbl − L·Δx − 1 | +0.440482 |
| doubled vs adjacent core: (d − Δx)² + (t_dbl + H − ½ − L·Δx)² − 1 | +0.017751 |
| doubled pair: (2Δx)² − 1 | +0.004004 (min distance **1.002**, binding) |
| doubled(k) vs single(k±2), or vs uncarved core (|j − k| ≥ 2 because d·|j − k| > 1): √3 − Δx − 1 | +0.231051 |
| doubled(k) vs doubled(k±3): 3d − 2Δx − 1 | +0.596076 |
| doubled(k) vs doubled(k±2), blocked by the mod-4 rule | −0.269949 (this is why the rule is needed) |

- **Bottom of the disk:** added points have y ≥ f(X_max) ≈ R, so they are trivially far from any core point with y < 0.
- **‖p‖ ≤ R:** core points satisfy it by definition; added points lie on the circle.
- **Core ∩ Added = ∅:** every core/added pair has distance ≥ 1 > 0.

**Numerics** (`v1_out.txt`, mpmath at 40 digits). Shifts were random, plus adversarial shifts that put t_k exactly at, or ±1e-30 / ±1e-9 from, 0.509, 0.938, 0.495, 0 and 0.5, and that put x_k exactly at ±(X_max − 1) and ±X_max.

| R | Shifts | Violations | Min added-pair distance |
|---|---|---|---|
| 1000 | 8,580 | 0 | 1.002 |
| 25,000 | 8,970 | 0 | 1.002 |
| 4000 | 8,970 | 0 | 1.002 |
| 100,003 | 200 | 0 | 1.002 |

[V]

**Mutation tests** (`v3_out.txt`): each change below produces violations, so the verifier is not vacuous. [V]

| Mutation | Violations | Min distance |
|---|---|---|
| drop the mod-4 rule | 2,025 | 0.730 |
| H = 0.490 | 1,255 | — |
| t_lo = 0.494 | 5,826 | — |
| t_lo = 0.502 (margin below the Lipschitz drift) | 187 | — |
| Δx = 0.499 | 1,753 | — |
| Δx = 0.40 with t_dbl = 0.60 | 2,379 | — |

**Notes**
- N1.1. Separation does not use R ≥ 1000; it depends only on the ratio X_max/R. The hypothesis is harmless.
- N1.2. The adjacency margin (0.004648) is the tightest structural margin. Any change to the cap ratio R/200 must re-check that t_lo − ½ > d·X/√(R² − X²).

---

## Audit-2 — Fubini integral, R₀, and corollaries — **PASS WITH NOTES**

**Per-column s_y-integrals** (t_k is uniform as s_y ranges over [0, 1); a point is removed iff t_k ≥ 1 − H) [V]:

| Column type | Integral |
|---|---|
| active, emod 4 ∈ {0, 1} | 2(1 − 0.938) + (0.938 − 0.509) − 0.505 = **6/125** |
| active, emod 4 ∈ {2, 3} | 0.491 − 0.505 = **−7/500** |
| edge | **−101/200** |

The mean over a period of 4 is **17/1000**.

**Exact formula** [V]:

I(R) = Σ_k g(k)·|[dk, dk + d) ∩ [−(X_max − 1), X_max − 1]| − 2H

since ∫ #edge ds_x = 2.

The base count satisfies ∫_{Q_arm} |B_base| = Σ_k∫ 2f(dk + s_x) ds_x = ∫_{−R}^{R} 2f = πR². Monte Carlo agrees: base means are within ±0.6 of (2π/√3)R² at R = 60, 200 and 333.3, and the construction's mean matches I/vol (−1.0164 vs −1.0092 at R = 1000; 3.679 vs 3.702 at R = 25,000). [V]

**Values** (`v2_out.txt`) [V]:

| R | I(R) |
|---|---|
| 1000 | −0.874 (E\[gain\] = **−1.009** points; R = 1000 fails) |
| 6000 | −0.024 |
| 6500 | +0.061 |
| 25,000 | 3.206 |
| 10⁶ | 168.956 |

- The exact zero crossing is at **R ≈ 6,145**. The debate's 11,138 is the zero crossing of the conservative bound, not of the expectation.
- My sharper bound: I(R) ≥ 0.00017R − 0.034 − 0.062·d − 1.01 = **0.00017R − 1.0977**.
- A crude pointwise bound (#edge ≤ 4, N_active ≥ L/d − 1, window error ≥ −0.062) gives 0.00017R − 1.8518.
- The claimed bound **0.00017R − 1.8934 is valid** for every tested R; I could not reproduce its exact provenance. It gives ≥ 8e-5·R iff R ≥ 21,038, so **R ≥ 25,000 is safe**.
- From this: ∃ s with |S| ≥ (2π/√3)R² + (16/(10⁵√3))R. [V]

**Conversion to n** [V]:
- Put R′ = √((√3/(2π))·n) − ε with ε = δ/2 = 5e-6. Then (2π/√3)R′² + c₁R′ ≥ n, because c₁ = 9.2376e-5 > (4π/√3)·ε = 3.628e-5. So minDiam n ≤ 2R′ = √((2√3/π)n) − δ.
- The limiting defect from this construction is β/4 = 8/(10⁵π) = **2.546e-5**, so **δ₀ = 1e-5 has a 2.5× margin**.
- R′ ≥ 25,000 needs n ≳ 2.27e9.

**Signature compatibility notes**
- **N2.1 (needed).** `not_lattice_minimiser_of_secondOrderDefect_ge` takes `hsep : ∀ a b, (a, b) ≠ 0 → 1 ≤ ‖a•v₁ + b•v₂‖`. The proposed corollary assumes `IsSeparated' 1 (planarLattice v₁ v₂)`. These are **not equivalent for degenerate bases**: v₁ = (1, 0), v₂ = (2, 0) gives a separated set (ℤ×{0}), but hsep fails at (2, −1). Fix:
  - covolume ≠ 0: IsSeparated' ⇒ hsep, since a•v₁ + b•v₂ and 0 are distinct lattice points;
  - covolume = 0: planarLattice ⊆ a line through 0, so f '' A is collinear, so A is collinear, contradicting `not_collinear_of_isMinimiser_three` for n ≥ 3.
  - Alternatively, state the theorem with `hsep`, as Lattice.lean does.
- N2.2. `IsLatticeSubset` gives f '' ↑A ⊆ Λ. The theorem needs ↑(A.image f) ⊆ Λ. Convert with `Finset.coe_image`.
- N2.3. The threshold max 2 (⌈(4500·10⁵)⁶⌉ + 1) ≈ 8.3e51 is fine inside ∀ᶠ.
- N2.4 (Lean route). Avoid 2-D measurability. Integrate s_y per column first (a finite sum of interval indicators), then integrate over s_x: G(s_x) = Σ_k 2f(dk + s_x) (continuous) plus step functions. Pick s_x, then s_y, by two 1-D "integral ≥ c·length ⇒ ∃ point" lemmas. Use the 1-D integral ∫_{−R}^{R} 2√(R² − x²) = πR².

---

## Audit-3 — Primary-source novelty — **FAIL as framed (Claim 2); PASS WITH NOTES (Claim 1)**

**Claim 2 — "for all large n no minimiser is congruent to a subset of any unit-separated lattice" — is KNOWN.**
- A. Schürmann, *On extremal finite packings*, Discrete Comput. Geom. **28** (2002) 389–403, zbMATH 1024.52008.
- The zbMATH review, which I fetched and read via the MaRDI portal, says: *"for a large class of finite packing problems, even in 2 dimensions, which includes … the minimum diameter problem, the extremum is not attained by a lattice packing, if the number of translates is sufficiently large (such answering a question of P. Erdős)."* [V that the review says this; as_of above]
- The full text is paywalled and I did not read it. A search snippet of the PDF says Erdős conjectured that large minimal-diameter sets do not embed in the triangular lattice, and that Schürmann proves it. [S] The exact quantifiers (all lattices vs. the hexagonal one; uniform n₀) are therefore **[U]**. Obtain the full text before writing docstrings.
- Supporting evidence: Schürmann, *On packing spheres into containers*, Doc. Math. **11** (2006) 393–406 (arXiv math/0506200). I read the full text. [V]
  - Theorem 1: for a smooth container in d ≥ 2, λ(C, n) is not attained by any lattice packing set for n ≥ n₀.
  - §4: "Similar phenomena occur … if we consider finite packing sets X with minimum diameter …"
  - It cites [Sch02] Thm 9 for the 2-D case and Lubachevsky–Graham 1997.
- Consequences:
  - The Cycle 17 corollary `eventually_not_isLatticeSubset_of_isMinimiser` is a **new formal proof, by a new quantitative route, of a known theorem**.
  - Existing docstrings should cite Schürmann 2002, for example Lattice.lean `eventually_h_eq_top_of_lattice_minimiser` ("antecedent not known to be satisfiable for large n") and the lattice-exclusion pillar of Challenge.lean.
  - erdosproblems.com/103 and /99 do not mention it. [V as_of]

**Claim 1 — liminf (√((2√3/π)n) − minDiam n) > 0 — no prior statement found [U].**
- Borodachov–Hardin–Saff, *Minimal N-point diameters and f-best-packing constants in ℝ^d*, Proc. AMS 142 (2014), arXiv 1204.4403. I read the abstract only. [V abstract] [S definitions] Their bound N^{1/d}Δ_d^{−1/d} − 2 ≤ D_d(N) ≤ N^{1/d}Δ_d^{−1/d} gives 0 ≤ defect ≤ 2. It gives no positive lower bound.
- Schürmann's rearrangement is qualitative. It shows lattice sets are beaten, not that Thue is beaten by a uniform constant.
- Oler 1961 / Groemer 1960 / Folkman–Graham 1969 give only upper bounds on the count, of the form N ≤ (2/√3)A + P/2 + 1. [S — standard statements from memory]
- So the quantitative claim (an explicit δ₀ = 1e-5 via an explicit non-lattice family) appears new, but absence of evidence is not evidence of absence (I6.b). The searches were not exhaustive: zbMATH full-text, Böröczky's *Finite Packing and Covering* (2004), and the physics literature on confined hard disks were not checked.

**Recommended docstring phrasing**
- *Claim 1:* "To our knowledge, an explicit uniform positive lower bound on the second-order defect √((2√3/π)n) − D(n) has not previously been stated. Thue/Fejes Tóth give the leading term, and Borodachov–Hardin–Saff (2014) give 0 ≤ defect ≤ 2. The construction is an explicit non-lattice boundary modification of A₂, in the spirit of Schürmann's rearrangements (2002, 2006)."
- *Claim 2:* "Non-lattice structure of minimal-diameter packings for large n was proved by Schürmann (2002), answering a question of Erdős. Here we give a self-contained formal proof via the quantitative defect floor and `LatticeSecondOrder`."
- *H2.1:* see Audit-5.

---

## Audit-4 — `Tensegrity2.lean` — **PASS WITH NOTES**

**4.1 `collective_quadratic_release_h_eq_top` — PASS** [V, paper proof]
- The squared distance is |Δp|² + 2t⟨Δp, Δv⟩ + t²(|Δv|² + 2⟨Δp, Δa⟩) + 2t³⟨Δv, Δa⟩ + t⁴|Δa|².
- Each disjunct gives the right sign for small t > 0. Non-active pairs (1 < d < D) stay inside (1, D) by continuity.
- **D = 1 (n = 2, 3):** every pair is both a strut and a cable. The disjuncts are mutually exclusive except the third, so Δv = Δa = 0 on all pairs. That contradicts nontriviality, so the hypotheses are unsatisfiable and the theorem is vacuously true. The proof must not assume that struts and cables are disjoint; handling the two bounds separately per pair suffices.
- **Injectivity** of p ↦ p(t) follows from dist ≥ 1.
- **Quartic.** P(t₂) − P(t₁) = (t₂ − t₁)·Q, where Q = c₁ + c₂(t₁ + t₂) + c₃(t₁² + t₁t₂ + t₂²) + c₄(t₁ + t₂)(t₁² + t₂²). The lowest nonzero c_m dominates on (0, δ′) for δ′ small. P is nonconstant: if a is nonconstant on A then c₄ = Σ|Δa|² > 0; otherwise c₂ = Σ|Δv|² > 0.
- **Note:** the nontriviality hypothesis is equivalent to the simpler `∃ p ∈ A, ∃ q ∈ A, v p ≠ v q ∨ a p ≠ a q`.

**4.2 `exists_second_order_blocking_stress_of_isMinimiser` — PASS WITH NOTES** [V, paper proof]
- **Primal.** Let S₀ and C₀ be the v-tight struts and cables. Suppose some a satisfies |Δv|² + 2⟨Δp, Δa⟩ > 0 on S₀ and < 0 on C₀. Then p + tv + t²a has all struts > 1 and all cables < D for small t, giving a smaller diameter. That contradicts minimality, so no such a exists.
- **Gordan.** Homogenise over (a, τ > 0). Gordan gives (λ₀, s, c) ≥ 0, not all zero, with:
  - equilibrium (the a-component), and
  - λ₀ + Σ s|Δv|² − Σ c|Δv|² = 0, hence Σ s|Δv|² ≤ Σ c|Δv|².
- **c ≢ 0.** If c ≡ 0 then λ₀ = 0 and s is a nonnegative strut-only self-stress. The max-‖p‖² argument rules this out: at p* of maximal norm among vertices with a stressed edge, ⟨Σ s(p*, q)(p* − q), p*⟩ > 0. Then normalise Σc = 2.
- **E_c⁰(v) = ∅** is impossible: the dilation a(p) = p makes all strut rows positive.
- **D = 1:** take s = c = 1 on a single unit pair.
- **Note (naming).** The stress depends on v. This is the dual certificate of **second-order** non-improvability (Connelly–Whiteley 1996, SIAM J. Discrete Math. 9). It is **not** "prestress stability", which requires one stress working for every v and would be a strictly stronger, unproven claim. For v = 0 it reduces to the existing `exists_equilibrium_stress_of_isMinimiser`, without the virial identities. Reword the docstring, and the spec's Stage 3, accordingly.

**4.3 `isUnitSaturated_of_isMinimiser_of_h_lt_top` (n ≥ 3) — PASS (trivial corollary)** [V]
- It is `(Plateau.minDiam_lt_succ_iff (by omega)).1 (PlateauElimination.minDiam_lt_succ_of_h_lt_top hn hh) A hA`.
- No mismatch arises: `diamHull` uses the closed condition ≤ diam A, so insert z A has diameter ≤ D. `IsUnitSaturated` uses the open condition < 1, so a non-saturating z has dist ≥ 1 to every point and z ∉ A.
- The statement is sharp at n = 2: the equilateral apex lies in diamHull at distance exactly 1.
- **Present it as a corollary, not a new result.** It arguably belongs next to `PlateauElimination`.

---

## Audit-5 — H2.1 upper-bound constants — **PASS WITH NOTES**

- **Main bound, n ≥ 3.** The minimiser is non-collinear (`not_collinear_of_isMinimiser_three`), so there is a CyclicPoly on its extreme points (`exists_cyclicPoly`).
  - `card_le_voronoi_packing` gives n ≤ (2/√3)Area + (1/√3)Perim + 1.
  - `polyArea_le_isodiametric_deficit` gives Area ≤ (π/4)D².
  - `polyPerim_le_pi_mul_diam` gives Perim ≤ πD.
  - Together: (2√3/π)n ≤ D² + 2D + 2√3/π = (D + 1)² + 0.1026578. [V]
- **Strict inequality.** (D + 1 + 1/(16D))² − (D + 1)² = 1/8 + 1/(8D) + 1/(256D²) > 0.1026578 for all D > 0. Hence secondOrderDefect n **<** 1 + 1/(16D) ≤ 1.0625 for n ≥ 3 (D ≥ 1). [V]
- **Small n** (from SmallN.lean, `v3_out.txt`) [V]. The binding case is n = 1, so **∀ n, defect ≤ 11/10 holds**.

  | n | minDiam n | defect |
  |---|---|---|
  | 0 | 0 | 0 |
  | 1 | 0 | √(2√3/π) = **1.0500751** |
  | 2 | 1 | 0.4850305 |
  | 3 | 1 | 0.8188 |

- **Eventual bound.** ∀ ε > 0, ∀ᶠ n, defect < 1 + ε follows from the same inequality alone. It gives D ≥ √((2√3/π)n − 0.103) − 1 → ∞. It uses only the public `card_le_voronoi_packing`, with no edits to VoronoiPacking.lean. [V]
- **Note (attribution).** H2.1 is weaker than what is classical on paper. Oler (1961) / Folkman–Graham (1969), with perimeter coefficient ½, give defect ≤ √3/2 + O(1/D). Borodachov–Hardin–Saff (2014) give ≤ 2. Phrase it as: "a formal, weaker-constant instance of the Oler–Groemer area–perimeter bound; the sharp classical constant √3/2 is deferred (H2.2)." Do not call it new.

---

## Audit-6 — `cycle17_h4a_jamming_spec.md` — **FAIL (revise before sealing)**

All runs below use the archived Tier-A winners (best c_n per n per file among runs with kkt and sep both true). Contact tolerance is 1e-9, as in the spec.

**F6.1 Stage 1 as drafted collapses packings (blocking).** The rule "peel if Σ-slack objective > 1e-9", iterated to a fixed point, gives the following (`v4c_out.txt`). The "strict" rule peels i only if ∃ w with **every** incident strut slack > 0 and cable slack < 0 (max-min-slack LP).

| n (seed) | Archived round-1 rattlers | Drafted Σ-slack rule → \|S₁\| | Strict rule (rounds) → \|S₁\| |
|---|---|---|---|
| 127 (r3_ctrl_1) | 8 | 118 | \[8, 1, 0\] → 118 |
| 129 (a2_disk_1) | 8 | 121 | \[8, 0\] → 121 |
| 217 (a2_reul3_1) | 8 | **0** | \[8, 1, 0\] → 208 |
| 331 (a2_disk_1, c15) | 10 | 320 | \[10, 0\] → 321 |
| 331 (a2_disk_04, c16) | 17 | 314 | \[17, 0\] → 314 |
| 506 (a2_disk_06) | 15 | **0** (21 rounds) | \[15, 0\] → 491 |
| 697 (a2_disk_02) | 13 | **0** | \[13, 0\] → 684 |
| 902 (a2_disk_06) | 20 | 879 | \[20, 1, 0\] → 881 |
| 1057 (a2_disk_04) | 17 | **0** | \[17, 4, 1, 0\] → 1035 |

The strict rule's round 1 **exactly reproduces the archived round-1 counts** (8, 8, 8, 10, 17, 15, 13, 20, 17). [V] The cause: a non-strict vertex, which has positive slack on only some contacts, cannot accommodate arbitrary neighbour motion, so dropping its constraints is invalid and cascades.

*Fix:* use the strict max-min-slack criterion. Strict peeling is monotone, so its fixed point is order-invariant.

**F6.2 The Stage-2 cluster rule is gauge-dependent (blocking).** M = {i : ‖v_i‖_∞ > 1e-6}, computed on the strict cores (`v4e_out.txt`) [V]:

| n | Centroid gauge (Σv = 0, Σp×v = 0) | Pin gauge |
|---|---|---|
| 506 | **491/491** | 8 |
| 697 | **684/684** | 2 |
| 902 | **881/881** | 2 |
| 1057 | LP failure | 9 |
| 331 | 0 | 0 |

Projecting out se(2) spreads a local mode to every vertex. The debate's cluster sizes (506: 6, 697: 2, 902: 2, 1057: 5) are therefore not canonical quantities.

*Fix:* drop the box/gauge and solve the **bounded-slack LP** max Σσ_e subject to σ_e ≤ slack_e(v), 0 ≤ σ ≤ 1, with v free. It is gauge-invariant, and its optimum has σ_e = 1 exactly on the unique set E⁺ of edges admitting positive slack. Then define the moving set canonically, for example as vertices outside the rigid component of the zero-slack framework (S₁, E∖E⁺) that contains the cables. Pre-register that rule.

**F6.3 Multi-body peeling is not order-invariant in general.** Unlike Stage 1, "collectively jammed" is not union-closed. Example: two rigid clusters joined by a single strut each look jammed alone, but their union has a relative mode. Greedy removal can therefore depend on which cluster is removed first. Remove the "order-invariant" claim for Stage 2, or adopt the canonical E⁺ / rigid-component rule above.

**F6.4 Zero-slack nontrivial flexes are invisible to Σ-slack objectives.** For example, a vertex between two antipodal contacts has a tangential v with zero first-order slack, yet the struts lengthen at second order, so it is a genuine escape. Either test whether the cone is {0} (whether the contact vectors positively span ℝ²), or route such flexes explicitly to Stage 3.

**F6.5 Stage 3 is ill-posed as drafted.**
- The equilibrium stress from an LP with Σc = 2 is not unique, so the "minimum eigenvalue of Q" is solver- and vertex-dependent. Either solve the SDP max_ω λ_min(Q_ω restricted to K ∩ se(2)^⊥), or pre-register a canonical stress (e.g. the analytic centre) and report the range.
- Handle K ∩ se(2)^⊥ = {0} as "infinitesimally rigid (N/A)".
- Use a **relative** SVD threshold, and normalise rows: cable rows have norm D ≈ 18–33 versus 1 for struts.
- "Directly testing Tensegrity2…" is an overclaim. The theorem concerns exact minimisers with a v-dependent stress, so a negative fixed-stress eigenvalue does not contradict it.

**F6.6 Finite-move certificate.**
- (a) Use the scale-free exact test max_d²/min_d²(P + εv) ≤ max_d²/min_d²(P) instead of "min_d² ≥ 1". Tier-B coordinates have float min_d − 1 ≈ −3e-16, so the absolute test can fail at baseline.
- (b) Add a non-congruence certificate, such as an exact sqSum difference or a different sorted squared-distance multiset.
- (c) Flag a strict diameter decrease separately. That would contradict the KKT certificate, i.e. indicate a bug or non-optimality, rather than a "release".
- (d) Rounding v to rationals makes tight-edge first-order terms ≈ ±1e-17, so small ε may fail while large ε passes. Report eps_max; do not require the full ladder.
- (e) Keep peeled Stage-1 rattlers in the all-pairs check, as drafted.

**F6.7 Data schema and universe** [V]
- Field paths: `run.kkt.kkt_certified` and `run.exact_oracle.strictly_unit_separated`.
- Tier A = 28 runs (c15) + **43 of 54** (c16) = 71.
- Four c16 runs have kkt true but sep false; they are excluded.
- **n = 331 appears in both files** (6 + 7 eligible runs). Pre-register a cross-file winner rule.
- The c16 global best c_n at **n = 902 (a2_reul3_09, 0.21783) is neither KKT-certified nor valid_converged**. "Winner" must be defined within Tier A (→ a2_disk_06, 0.20476), with the reul3 witness reported separately.
- Tier B `cycle05_probe_n21_40.json` contains **only 14 n values** (24, 30, 31, 32, 37, 38 are missing).
- `cycle14 census_125_134` has `slsqp_ok == False` for all 10 entries, and n = 127, 129 overlap Tier A.
- Coordinates live in `best_coords` (c02/05/06/08) and `pts` (c14, c15, c16).

**F6.8** The motivation sentence ("R_s v ≥ 0, R_c v ≤ 0, v ∉ 𝔰𝔢(2) force h(n) = ⊤") mis-states `collective_linear_release_h_eq_top`. Each cable must have ⟨⟩ < 0 **or** Δv = 0. A zero-slack cable with Δv ≠ 0 lengthens at O(t²).

**F6.9** The thresholds (1e-9, 1e-8, 1e-6) are absolute. Normalise them (unit rows; slack relative to max slack).

**F6.10** HiGHS returned "model status Unknown" on the bounded-slack LP (n = 506) and failed on the centroid-gauge LP (n = 1057). Pre-register the solver fallback (e.g. an IPM fallback, as in the Cycle-16 deviation) and `n_unknown` accounting.

Order-invariance verdict:
- **Stage 1** (strict variant): YES.
- **Stage 2 objective:** gauge-invariant YES. Cluster extraction and peeling: **NO** as drafted.
- **Stage 3:** **NOT well-posed** as drafted.

---

## Open [U] items
1. Full text of Schürmann 2002: exact quantifiers (all lattices? uniform n₀?) and whether it also states a quantitative gain.
2. A wider novelty search for Claim 1 (zbMATH full text, Böröczky 2004 book, physics confined-hard-disk literature).
3. Provenance of the constant 1.8934. It is valid, but I did not reproduce its derivation.


---

## Addendum (Lead Researcher Summary) — Resolution of Opus `v2` Re-Audit into `cycle17-h4a-jamming-v3`

*(Authorship note per `assay` `I7.b`: lines 1–289 above are Opus's verbatim Phase 1 report; Opus's verbatim `v2` re-audit is archived separately at `docs/verifications/cycle17_phase1_opus_v2_reaudit.md`. This addendum is a Lead Researcher resolution map summarizing the edits applied from `v2` to `v3`, subsequently verified in Opus's Phase 2 Part A report `docs/verifications/cycle17_phase2_partA_opus_audit.md`.)*

Following the Phase 1 FAIL on Audit-6 (`F6.1`–`F6.10`), the Lead Researcher revised `docs/specs/cycle17_h4a_jamming_spec.md` to `v2` and submitted it to the same Opus `xhigh` L3 session for a focused re-audit prior to sealing.

- **Re-Audit Verdict on `v2`:** **NOT READY TO SEAL — 3 narrow blockers (`B1`–`B3`) + 4 minor items (`m1`–`m4`)**, with `F6.1`, `F6.3` (wording), `F6.4`, `F6.6`, `F6.7`, `F6.8`, and `F6.9` verified resolved (`[V]`). Opus explicitly stated: *"After B1–B3 (all text-level plus the solver settings above), I see no remaining obstacle to sealing."*
- **Pre-Seal Exposure Disclosure (`assay` `I4.a` / `I5.c`, `m4`):** During numerical feasibility testing of `v2`, Opus ran the Stage-2 LP on the 5 Cycle 16 Tier-A winners (`n ∈ {331, 506, 697, 902, 1057}`) and measured `|E⁺|` (`0, 19, 3, 4, 17` at box `10`, default tol). This exposure is explicitly recorded in the sealed `v3` spec (`cycle17-h4a-jamming-v3`).

### Blockers & Minor Notes Resolved in `cycle17-h4a-jamming-v3`

| Item | Opus `v2` Finding | Exact Resolution Applied in `v3` |
|---|---|---|
| **B1** (Stage-2 LP numerics) | `v ∈ [-1e4, 1e4]` + `tol = 1e-10` caused both `highs-ds` and `highs-ipm` to fail on 4/5 C16 winners; fractional `σ` occurred; `v_bound_active` fired on 314/314 vertices at `n = 331` due to `se(2)` gauge; `|E⁺|` sensitive to threshold. | Switched primary box to `v ∈ [-10, 10]` with **HiGHS default tolerances** (no `1e-10`), added **iterated completion loop** restricting `σ` to `E \ E⁺` until convergence, set primary `τ_σ = 1e-6`, added `(B ∈ {1, 10}) × (τ_σ ∈ {1e-7, 1e-6, 1e-5})` `[E]` stability grid on all 9 Tier-A winners, replaced `v_bound_active` with `n_fractional_sigma`, and set 3-step fallback chain `highs-ds → highs-ipm → highs-ds (presolve=False) → solver_unknown`. |
| **B2** (Moving-set extraction) | §3.4 still contained drafting alternatives; pinning 3 vertices could suppress valid modes; connected components of `E \ E⁺` miss sliding contacts. | Replaced with one clean canonical rule: gauge-invariant primaries `|E⁺|` and `|V(E⁺)|`; canonical witness `v_canon := argmin ∑ ‖v_i‖₁` subject to `G v ≥ 0`, `(G v)_e ≥ 1` (`e ∈ E⁺`), `v_a = v_b = 0` on longest cable `(a, b) ∈ E_c \ E⁺` (lex tie-break; 2 endpoints only; `kkt_anomaly` if `E_c ⊆ E⁺`); `|M_canon|` labeled convention-dependent secondary descriptor. |
| **B3** (Stage-3 definitions) | `#{σ_k < 1e-8 σ_max} - 3` undercounts wide `R_norm`; SVD basis not canonical for `d ≥ 2` and `v`-dependent stresses don't cover linear combinations; single `η`-LP conflated equilibrium force units with quadratic margin. | Fixed formula to `rank := #{σ_k ≥ 1e-8 σ_max}`, `nullity_bilateral := max(0, 2|S_1| - rank - 3)`; specified deterministic test set = SVD basis + `1000` seeded (`20261201`) unit directions in `ker(R_norm) ∩ se(2)⊥` strictly labeled `[E]` incomplete; separated 2-stage LP (explicit tight-edge supports, `L_∞` equilibrium `≤ 1e-9`, `∑ c = 2`, maximize `μ*(w) = ∑ c‖Δw‖² - ∑ s‖Δw‖²`). |
| **m1–m4** (Minor) | Exact `Fraction(1, 10**k)` ladder; single `ε` certifying both `ρ²(ε) ≤ ρ²(0)` and `non_congruent`; explicit Stage-1 orientation `u_{ij} = (p_i - p_j)/‖p_i - p_j‖`; record pre-seal exposure. | All four incorporated verbatim into `cycle17-h4a-jamming-v3`. |
