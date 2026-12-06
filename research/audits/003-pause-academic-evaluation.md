# Audit 003: Pre-pause academic, novelty, publication and Palomar-readiness evaluation (Erdős #103, Cycles 28–29)

- **as_of:** 2026-12-06T07:00Z
- **Repository state evaluated:** `research/cycle29` at `a3275ee`.
- **Regime:** editorial evaluation of archived evidence only.
  - Zero experiments were run.
  - Zero code, Lean, data or spec files were modified.
  - The only write is this file.
- **Nature of this document:** a **local, internal, pre-pause editorial evaluation**.
  - It is **not** an official Palomar Registry review.
  - It does not predict the outcome of one.
  - It assigns **no numeric scores** of any kind.
  - The official Palomar policy text is not archived in this repository (`[U]`). The policy criteria are applied as the PI's pause brief summarizes them (§3.1).
- **Out of scope (brief rule 4):** follow-up hypotheses, next-cycle designs and roadmaps. Evidentiary gaps are recorded as gaps, without remedies.

---

## 0. Verdicts

| Question | Verdict | Key reasons |
|---|---|---|
| **Q2: Publication** | **P3. Do not publish now.** | (i) No Cycle 28–29 deductive result reaches a research-note threshold. The kernel-checked content is a generalization of the rattler / free-space principle already present in Paper 1 and Paper 3, plus elementary Euclidean lemmas, plus a re-parametrization of Paper 3's pocket-switch multiplicity theorems with the stabilizer bound *assumed* rather than proved. (ii) The empirical findings are pre-registered and verified, but they describe heuristic (non-minimiser) configurations. They have no external benchmark at n = 506 and 1483. The only out-of-sample law (Gate 29C) lacks its seed-bias control (D2). (iii) The deductive and empirical tracks do not meet: the theorems are about minimisers, and no archived configuration is known to be one. |
| **Q3: Palomar** | **R3. Do not submit now** (neither a new entry nor a v2 of `PALOMAR-2026-12-04-000005`). | The strongest non-duplicative subset is SPS T1–T3 plus PSO T6–T7. It sits below the notability floor as the brief summarizes it, because it is a generalized rattler principle plus folklore-level planar geometry. Part II of SPS carries a "lightly repackaged" risk relative to Paper 3 / flagship III.5. SPS T6 is trivial and has no known instance. A v2 update would trigger a full fresh review of the registered 16-theorem flagship entry, for marginal additions. |

**Open `[U]` items carried into the pause (no remedies proposed):**
- the P4 seed-bias contrast for Gate 29C (D2);
- the H5 chiral sector-switch mechanism (D3);
- Arm 29B-1 cascade rounds 2–3 (D5);
- per-arm `n_unknown` granularity (D4);
- the status of any n = 506 / 1483 value against external literature or record tables;
- whether any archived configuration is a minimiser;
- h(n) for every n ≥ 9 (Erdős #103 remains open).

---

## Independence, exposure and holdout firewall (`I2.c`, `I9.d`)

**Evaluator family and authorship.**
- The evaluator belongs to the L3 verifier family.
- The same evaluator authored Audit 001 (Cycle 28) and Audit 002 (Cycle 29).
- Every `[V]` tag below on a Cycle 28–29 computational or kernel claim is therefore **carried from those audits**. They were not re-executed in this evaluation.
- Artifact identity at `a3275ee` was re-confirmed by SHA-256 (as_of above). For this evaluation, that re-confirmation is an `L1` (self-review) check of my own audits, not a new independent verification.

**Pinned hashes, as_of 2026-12-06T07:00Z:**

| Artifact | SHA-256 |
|---|---|
| `Erdos103/PocketSwitchObstructions.lean` | `875fbde9…` |
| `Erdos103/SectorPatchSwitch.lean` | `875ecb6c…` |
| `Challenge.lean` | `3804210d…` |
| `ChallengeFlagship.lean` at `flagship-v1.0.0` | `630a49a3…` |
| `experiments/results/cycle28_pocket_jamming_bragg.json` | `4152e2d0…` |
| `experiments/results/cycle28_pocket_jamming_bragg_coords.json.gz` | `5ef83c50…` |
| `experiments/results/cycle29_sector_vacancy_bragg.json` | `d04942ba…` |
| `experiments/results/cycle29_sector_vacancy_bragg_coords.json.gz` | `b800ab21…` |
| Audit 001 | `b53ab7f1…` |
| Audit 002 | `71c2d9e0…` |

A path-limited `git diff a3275ee -- Erdos103/ Challenge.lean Solution.lean research/` was empty before this file was written.

**Inputs read:**
- `research/oracle.md` and `research/ledger.md` (C001–C023);
- Specs 001–004;
- Decisions 002 and 004 (Proposer verdicts);
- Audits 001–002;
- the two Cycle 28–29 Lean modules;
- the overlap modules `Erdos103/PocketSwitchMultiplicity.lean`, `Erdos103/Tensegrity2.lean`, `Erdos103/Release.lean`, `Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean` and `Erdos103/Defs.lean`;
- `Challenge.lean`, `formalization.yaml` and `comparator.json` (Paper 1 `v1.2.0`);
- through `git show flagship-v1.0.0:<path>`: `ChallengeFlagship.lean`, `flagship/erdos103_flagship_dcg.tex` and `flagship/references.bib`.

**`I3` exposure.**
- I did **not** read `research/debates/` or any debate log.
- Decision 004 contains forward-looking Proposer text. It was read but is not used or echoed here.
- Decision 002 and ledger row C018 use Proposer framing such as "certified record". That framing is evaluated critically below, not adopted.

**Holdout firewall.**
- I did not open, read, list, `stat` or `git status` the sealed holdout `experiments/results/cycle19_witnesses_and_coords.json.gz`. The same holds for the directory that contains it.
- The only accesses under `experiments/results/` were `shasum` calls on the four explicitly named Cycle 28/29 files listed above.
- Every git command was path-limited or tag-scoped. This evaluation adds no `N_CONFIRM` peek: the `confirm_peeks` count stays at 1 (spent), per `research/oracle.md` `[L]`.
- The earlier procedural disclosure in Audit 002 §4 stands unchanged.

---

## 1. Q1: Delta and novelty

### 1.1 Baselines

**Paper 1, `v1.2.0`** (`PALOMAR-2026-11-30-000030` v2, 25 theorems; statement lock S1 `3804210d…`). The relevant declarations are:
- `h_eq_one_of_le_seven`;
- `h_eight` (h(8) = ⊤, from Bezdek–Fodor 1999 plus free-point release);
- `least_n_two_le_h`;
- `h_eq_top_of_interior_deg_le_two` (an interior point with ≤ 2 unit neighbours gives h = ⊤).

**Paper 3, `paper3-v3.0.0`** (consolidated into the flagship). `Erdos103/PocketSwitchMultiplicity.lean` contains:
- `isMinimiser_and_extremePts_pocketConfig`;
- `pocketConfig_injective`;
- `prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily`;
- `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily`, which states 2^k ≤ 2|ext A|·h(n) with the stabilizer bound **proved**;
- `h_eq_top_of_infinite_interior_pocket`, which requires ext A ⊆ B ⊆ conv(ext A).

**Flagship, `flagship-v1.0.0`** (`PALOMAR-2026-12-04-000005` v1, 16 theorems; statement lock S2 `630a49a3…`). Relevant items:
- **I.2 (Barbier–Sobolev):** the upper bracket limsup c_n ≤ √3/2, which together with the I.1 floor 1/250 ≤ liminf c_n bounds c_n.
- **III.1 `h_eq_top_of_minDiam_eq_succ` (plateau elimination).** Its contrapositive gives `minDiam_lt_succ_of_h_lt_top`. The internal corollary `isUnitSaturated_of_isMinimiser_of_h_lt_top` (`Erdos103/Tensegrity2.lean`) is self-described as an "immediate 2-line corollary" of it.
- **III.3:** the sub-blocking prestress theorem for minimisers.
- **III.4:** `hullIsoCard A ≤ 22` under h(n) < ⊤.
- **III.5:** ∏|F_i| ≤ 12g·h(n), conditional on `IsPocketSwitchFamily` and the shell-defect inequality.
- **Remark `rem:pocket-open`:** unit saturation restricts single-vertex relocation to distance < 1, with a degree-≥5 obstruction. The degree-≥5 case is formalized internally as `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`.
- **Remark `rem:yu-plateau`** (Yu 2026).
- **§5.2 exact table:** c_506 ≥ 0.319137991636299 and c_1483 ≥ 0.324972374347839.
- **§5.2 n = 697 illustration** with a k = 6 / 64-state pocket family. One "switch" crosses a straight-segment barrier.
- **Open Problem 4:** "free rattler (h(n) = ∞) or decoupled pocket-switch family".

**Structural fact relevant to R2 `[V]`** (`git ls-tree`, `git merge-base`, as_of above):
- `flagship-v1.0.0` points to a **parentless release commit** (`53fec83`). It is not an ancestor of `research/cycle29`.
- `ChallengeFlagship.lean`, `comparator_flagship.json` and `flagship/formalization.yaml` exist on that release tree but **not** in the `research/cycle29` tree.
- The Cycle 28–29 modules import the internal `Erdos103.Defs` / `Erdos103.Minimiser` library, not the self-contained flagship specification.

### 1.2 Deductive groups

#### PSO T1–T2 (`finite_singleVertexFreeSpace_of_h_lt_top`, `not_joinedIn_singleVertexFreeSpace_of_h_lt_top`)

- **Content `[V]`** (C009; Audit 001). For n ≥ 3, h(n) < ⊤, a minimiser A and p ∈ A:
  - the single-vertex free space F(A∖{p}) = {x : 1 ≤ d(x,b) ≤ D ∀ b} is finite;
  - no two distinct points of it are joined by a path inside it.
- **Delta vs Paper 1 / Paper 3.**
  - The contrapositive of T1 ("an infinite single-vertex free space forces h = ⊤") generalizes `h_eq_top_of_infinite_interior_pocket`. It drops Paper 3's hull hypotheses (ext A ⊆ B ⊆ conv(ext A)), so the free vertex may sit on the boundary; the `≤ D` constraint handles this.
  - It also strengthens the local sufficient criterion `h_eq_top_of_interior_deg_le_two` into a global "finite-or-continuum" dichotomy.
  - T2 is the topological restatement: a finite set is totally path-disconnected.
- **Delta vs flagship.** There is no direct counterpart. T1–T2 are the k = 1 case of SPS T1–T2 (below), so they are subsumed within the same cycle pair.
- **Literature `[S]`.** This is the rattler principle of jammed-packing theory (Torquato–Stillinger 2001/2010; Donev–Torquato–Stillinger–Connelly 2004), transposed to the congruence-class count h(n).
- **Classification `[E]`:** a modest original *formal* generalization of a folklore principle. The mathematical idea is standard. The novelty lies in its exact form inside the h(n) framework.

#### PSO T3–T5 (`exists_openSegment_lt_one_of_h_lt_top`, `dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace`, `dist_lt_one_of_mem_convexHull_erase`)

- **Content `[V]`.**
  - T3: any alternative placement p′ ≠ p has a point on the open segment pp′ within distance < 1 of A∖{p}.
  - T4: d(p, p′) < 1 or d(p, p′) > minDiam n.
  - T5: if p ∈ conv(A∖{p}), then d(p, p′) < 1.
- **Delta.**
  - T3 is a corollary of T2: the straight segment is a candidate path.
  - T4 is immediate from unit saturation, which is itself the 2-line consequence of III.1.
  - T5 is T4 plus convexity.
  - Remark `rem:pocket-open` already states the "relocation < 1" content informally. T4–T5 formalize that remark and add the d > D alternative.
- **Classification `[E]`:** elementary corollaries. They are a formalization of existing flagship prose and are not independently original.

#### PSO T6–T7 (`four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter`, `sqrt_three_lt_dist_of_crossing_pocket_bridge`)

- **Content `[V]`.**
  - T6: two crossing segments p₁q₁ and p₂q₂ with all four cross distances ≥ 1 satisfy d(p₁,q₁)² + d(p₂,q₂)² ≥ 4. Equality holds at the diagonals of a unit square.
  - T7: if two free-space points with d(p,p′) < 1 have a segment crossing a scaffold segment b₁b₂, then d(b₁,b₂) > √3.
  - T7 is a two-line corollary of T6. Its √3 threshold is sharp as an infimum: take b₁, b₂ = (∓√3/2, 0) and p, p′ = (0, ±1/2) with d(p,p′) → 1⁻.
- **Literature `[E]`.** This is folklore planar geometry: a quadrilateral inequality for crossing diagonals with unit-separated endpoints. No repo or literature overlap was located, and none is expected for lemmas of this kind.
- **Classification `[E]`:** elementary. Correctly formalized, but not a research contribution on its own.

#### SPS Part I, T1–T3 (`finite_collectiveFreeSpace_of_h_lt_top`, `not_joinedIn_collectiveFreeSpace_of_h_lt_top`, `h_eq_top_of_strict_collective_clearance`)

- **Content `[V]`** (C016; Audit 002 §1).
  - T1–T2: the k-vertex collective free space F_k(B, minDiam n) is finite and totally path-disconnected under h(n) < ⊤, for any B ⊆ A with |B| + k = n and |B| ≥ 2.
  - T3: if a nonempty S ⊆ A has every S–(A∖S) distance strictly inside (1, minDiam n), and |A∖S| ≥ 2, then h(n) = ⊤.
- **Delta.**
  - T1–T2 are the k-vertex generalization of PSO T1–T2, and they contain PSO T1–T2 as the k = 1 case.
  - T3 is a strict-clearance (rigid-translation) form of the rattler principle. It overlaps Paper 1's `h_eq_top_of_interior_deg_le_two` and Paper 3's `h_eq_top_of_infinite_interior_pocket`, and it removes their interior/hull hypotheses.
- **Instantiation `[E]`, exact arithmetic on a configuration that is `[S]`.**
  - At n = 8 the Bezdek–Fodor configuration is a unit-side regular heptagon plus one interior point. The heptagon has circumradius 1/(2 sin(π/7)) ≈ 1.15238, and D(8) = 1/(2 sin(π/14)) ≈ 2.24698.
  - With S = {centre}, clearance holds strictly (1 < 1.15238 < 2.24698), so T3 applies. Its conclusion is h(8) = ⊤, which **Paper 1 already proves** (`h_eight`).
  - This instance is not formalized in Lean. No instance at an n where h(n) is unknown is archived.
- **Classification `[E]`:** an original but modest formal generalization of a folklore principle. Its only known instance re-derives a Paper 1 result.

#### SPS Part II, T4–T7 (`isMinimiser_of_sectorPatchSwitch`, `patchState_injective`, `two_le_h_of_orderThree_chiral_sectorSwitch`, `pow_two_le_mul_h_of_scaffold_stabilizer_bound`)

- **Content `[V]`.**
  - T4: every state of an `IsSectorPatchFamily` is a minimiser when the base state is one.
  - T5: the state map is injective.
  - T6: a C₃-symmetric minimiser and a non-C₃-symmetric one are non-congruent, so h(n) ≥ 2.
  - T7: (2^k : ℕ∞) ≤ M·h(n), under an *assumed* `hanchor` bound. That bound says every isometry carrying one state onto another lies in a set G with |G| ≤ M.
- **Delta vs Paper 3 / flagship III.5.** T4, T5 and T7 parallel `isMinimiser_and_extremePts_pocketConfig`, `pocketConfig_injective` and `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily`.
  - **What is new:** the family is parametrized by scaffold-fixing isometries σ_j. Patches may therefore touch the convex hull, which Paper 3's ext A ⊆ B hypothesis forbids.
  - **What is lost:** Paper 3 *proves* its stabilizer bound (2|ext A|), and III.5 proves a 12g quotient. T7 *assumes* M.
  - III.4 (`hullIsoCard ≤ 22`) bounds the self-symmetries of one minimiser. It does not discharge `hanchor`, which concerns congruences *between* states `[E]`.
  - So T7 is more general in hypotheses and weaker in content. T4 and T5 follow directly from the family axioms: σ_j fixes B, plus `cross_sep` and `disjoint_slots`.
- **T6.** This is invariance of a symmetry property under congruence, i.e. a trivial observation.
- **Instantiation `[E]`.**
  - `IsSectorPatchFamily` is satisfiable only degenerately in the archive: k = 1 at n = 8, with P = {c} for an interior point c away from the heptagon centre and σ the rotation by 2π/7, where h(8) = ⊤ is known. No k ≥ 2 instance exists.
  - T6 has no known instance:
    - for n ≤ 7, h(n) = 1 (Paper 1), so its conclusion is false there and its hypotheses cannot hold;
    - at n = 8, every minimiser has the heptagonal hull `[S]`, which has no order-3 symmetry;
    - Arm 29B-2's C₃ "LLL" states are not known minimisers.
- **Classification `[E]`:** T4, T5 and T7 are a re-parametrization of Paper 3 with an assumed bound ("lightly repackaged" risk). T6 is trivial. Part II is a definitional framework without a non-degenerate instance.

### 1.3 Verified empirical findings

#### Gate 29C: the −sin Bragg commensurability law (C019 `[V]`; C013 `[V]`; C015 `[E]`)

- **Finding.**
  - On 12 pre-registered `N_DEV` sizes n ∈ [720, 901], corr(Δc_n, −sin πφ_B) = +0.8385, with Δc_n = c_n(D₃ seed family) − c_n(D₆ seed family) and φ_B = D/(√3/2) mod 2.
  - The one-sided t-test gives p = 3.28e-4 and the permutation test gives p = 7.8e-4. Leave-one-out r ∈ [0.807, 0.916]. D₃ wins 8 of 12 sizes, including all 6 with φ_B ∈ (1, 2).
  - All 47 Cycle 29 certificates are exact: big-integer min/max squared distances, and 130-digit c-intervals.
- **History.**
  - In Cycle 28 the pre-registered −cos form failed (r = 0.1986, Gate 28C FAIL).
  - The −sin form was then found post hoc on the same 11 sizes (r = 0.6836, `[E]`).
  - Cycle 29 pre-registered the −sin form with zero free parameters on disjoint sizes and passed. In total, two functional forms have been exposed. The out-of-sample p-values remain small after a factor-2 multiplicity allowance `[E]`.
- **Scope and limits.**
  - The law concerns the *difference between two heuristic seed families*, as produced by one optimizer. It is not a statement about D(n) itself.
  - The P4 random-seed contrast is `[U]`, because all 12 controls were unjammed (D2). So the effect has not been separated from seed or optimizer bias.
  - No theoretical derivation is archived.
- **Delta vs flagship.**
  - The flagship has no Bragg-phase law.
  - I.2 and I.1 concern asymptotic c_n, and finite-n seed-family differences do not bear on them.
  - The §5.2 table is not affected.
- **Literature `[S]`/`[E]`.**
  - **Period match (exact arithmetic):** the period of φ_B (√3 in D, i.e. √3/2 in radius) equals the reciprocal of the shortest dual-lattice vector of the unit triangular lattice (|ξ| = 2/√3). That is the period of the leading oscillatory term in the lattice-point discrepancy of the triangular-lattice ("Gauss") circle problem.
  - Commensurability or "magic-number" oscillations between lattice-site-centred and hole-centred hexagonal patches are a known phenomenon in circle packing in a circle (Lubachevsky–Graham 1997; Graham–Lubachevsky–Nurmela–Östergård 1998) `[S]`.
  - The row-parity (1a vs 2b centring) interpretation is `[E]`.
  - The specific D₃−D₆ phase law for the minimum-diameter problem was not located in the cited literature. Whether it is new is `[U]`.
- **Classification `[E]`:** a sound pre-registered empirical regularity of a known *type* (lattice commensurability). It is original in its specific form and setting. Its significance is limited by the missing control and by its dependence on the optimizer.

#### `506_vacancy_best` and 1483-final rigid cores (C017, C018, C011 `[V]`)

- **Findings.**
  - **n = 506:** D = 23.293156538596845, giving c_506 = 0.327699546.
    - 490-vertex core with d_f = 0.
    - Strictly proper Stiemke prestress, t* = 4.03e-6.
    - |Sym(A)| = 1 and n_mob = 16 (3.2%).
  - **n = 1483:** D = 40.113013812657038, giving c_1483 = 0.325105627.
    - 1453-vertex core with d_f = 0.
    - t* = 5.65e-8, below the solver's default tolerance at the Σw = 1 scale. The Σw = |E| re-solve plus the projection certificate establish strict positivity at floating-point precision (C4).
    - |Sym(A)| = 1 and n_mob = 30 (2.0%).
- **Delta vs flagship §5.2 (arithmetic from archived values).**
  - c_506 improves from 0.319138 to 0.327700 (ΔD ≈ −0.00856).
  - c_1483 improves from 0.324972 to 0.325106 (ΔD ≈ −0.000133).
  - Both are rigorous *upper bounds* on D(n), via exact coordinate certificates. They do not affect I.1, I.2 or any asymptotic statement.
- **Non-optimality.**
  - Two distinct configurations at n = 506 (`28A2_g2_506_c22win_final`, D = 23.296511960; and `506_vacancy_best`) are both certified d_f = 0 with strictly proper prestress, yet they differ by ΔD = 0.00336.
  - So certification establishes *local* rigidity only, and the first configuration is a certified non-global local optimum.
  - Neither configuration is known to be a minimiser. The ledger's "certified record" (C018) is internal to this repository. Its status against external tables is `[U]`: no comparison at n = 506 / 1483 is archived, and Friedman's table covers n ≤ 50 per Paper 1 metadata `[S]`. The Packomania circle-in-circle records use a different objective (enclosing radius, not diameter) and are not archived here.
- **Relation to III.3 and III.4.**
  - The exhibited strictly proper prestresses are numerical analogues of III.3's existence statement for minimisers. Because these are not known minimisers, they neither test nor illustrate III.3 in a formal sense.
  - |Sym| = 1 is consistent with III.4.
  - Every d_f = 0 rigid core certified in the archive (n ∈ {506, 1483}) has n_mob > 0 `[V]` (C011, C017, C018). The locked n = 697 core (d_f = 8) likewise has n_mob = 14 (Audit 001 §2.3).
  - If any of these configurations were a minimiser, the rattler principle would give h(n) = ⊤. None is known to be one.
- **Literature `[S]`.**
  - The certification pipeline belongs to the methodological family of the linear-programming jamming tests (Donev–Torquato–Stillinger–Connelly 2004), resting on stress-based tensegrity rigidity (Connelly 1982; Connelly–Whiteley 1996; Roth–Whiteley).
  - Rattler fractions of 2–3% are of the order reported for jammed disk packings (Torquato–Stillinger 2010) `[E]`.
  - The non-lattice character of extremal finite packings is consistent with Schürmann 2002 `[S]`.
- **Classification `[E]`:** careful, exact or high-precision computation with standard methodology. The new content is two improved finite-n upper bounds and two certified jammed cores. No method is new.

#### Gate 28B: 0/153 sites with π₀ ≥ 2 (C012 `[V]`)

- **Finding.**
  - For m = 1 (single-vertex) relocations on all 153 mobile sites across 7 `N_DEV` cores, every free space F(A∖{v}) has one path-component: π₀ = 1. No discrete switch exists.
  - All 18 obstructed-chord sites on the n = 697 core `c25_winner_697` lie in one component. This is certified by explicit 110-digit ray-plus-arc paths, together with a Lipschitz grid.
  - The companion m ∈ {2, 3} search (H4 KILL, 0/124) is `[L]` (C014).
- **Delta vs flagship.**
  - The flagship's n = 697 illustration (base `27A_gn85_c25_winner_697`) describes "six discrete switches". One of them crosses a barrier only in the sense that its *straight* segment passes within distance < 1 of B.
  - Gate 28B shows that, on this base at m = 1, obstructed-chord placements are path-connected via circular arcs. A straight-segment barrier is therefore not a topological separation.
  - To the extent that the illustration's pockets are single-vertex relocations, they sample a continuum rather than form a topologically discrete family. The pocket sizes of the illustration were not re-examined in this evaluation (`[U]`).
  - The flagship itself presents the illustration as a geometric `IsPocketSwitchFamily` realization on a non-minimiser, not as a bound on h(697). No flagship theorem is affected.
- **Relation to PSO.** For a *minimiser* with h(n) < ⊤, PSO T2 forbids path-connected multi-point free spaces. The 7 cores are heuristic, so no inference about h(n) follows.
- **Scope.** The scope is a negative result on a heuristic sample, at m = 1 only. It does not resolve Open Problem 4.
- **Classification `[E]`:** a rigorous, narrow negative computational result. Its main value is corrective, relative to an informal flagship illustration.

#### Gate 29A-2 C2: t* = 0 (C020 `[V]`, C022 `[L]`)

- **Finding.**
  - Under strict conical peeling, the n ≥ 1165 deg-3 cores erode to empty.
  - Under relaxed peeling (exactly-π gaps accepted), two tested cores (`27B_n1573`, `26C_n1165`) have d_f = 0 but Stiemke t* = 0, i.e. no strictly proper prestress.
  - Post-activation states for all four targets are `[L]` and were not persisted.
- **Scope.** Two configurations, with method-specific relevance: bar-framework rigidity without a strictly proper tensegrity stress.
- **Delta.** No flagship or literature claim is affected.
- **Classification `[E]`:** a narrow diagnostic. It is not a stand-alone finding.

### 1.4 Literature comparison

Literature content below is `[S]`: bibliographic metadata, flagship text and standard domain knowledge. The primary sources were not re-read in this evaluation.

| Reference | Subject | Relation to Cycle 28–29 output |
|---|---|---|
| Bateman–Erdős 1951 | Origin of the problem; D(7) = 2 (hexagon plus centre) | PSO and SPS Part I hypotheses are satisfiable at n ≤ 7 (h = 1). The only instances found there are trivial. |
| Bezdek–Fodor 1999 | D(8) = 1/(2 sin(π/14)); heptagon plus a free point | The only archived instance of SPS T3, and the only degenerate one of SPS Part II. Its conclusion is already Paper 1 `h_eight`. |
| Lubachevsky–Graham 1997 | Curved hexagonal packings of disks in a circle | Already engaged by flagship I.6. Same family of lattice-in-disk commensurability as Gate 29C. |
| Graham–Lubachevsky–Nurmela–Östergård 1998 | Dense packings of congruent circles in a circle | Different objective (enclosing radius) and small n. No benchmark at n = 506 / 1483. |
| Connelly 1982; Connelly–Whiteley 1996 | Stress-based rigidity; prestress stability of tensegrities | Theoretical basis of the d_f / Stiemke certification. Flagship III.3 is the formal analogue. No new theory in Cycles 28–29. |
| Torquato–Stillinger 2001, 2010 | Jamming categories; rattlers; review | Rattler principle (PSO / SPS Part I); rattler fractions of the 506 / 1483 cores. |
| Donev–Torquato–Stillinger–Connelly 2004 (JCP, JAP) | LP jamming test for hard disks and spheres | Same methodological family as the core certification. The method is not new. |
| Schürmann 2002 | Extremal finite packings | Non-lattice extremal finite packings. Consistent with the |Sym| = 1 non-lattice cores. |
| Bondarenko–Hardin–Saff 2014 | Minimal N-point diameters; asymptotics | The leading-order D(n) asymptotics. Finite-n certificates do not affect them, nor do the flagship's second-order brackets I.1 / I.2. |
| Packomania (Specht) | Circle-in-circle records | Different objective. No comparison archived, so the record status at n = 506 / 1483 is `[U]`. |
| Friedman, maxmin ratio tables | Benchmark configurations, n ≤ 50 (Paper 1 metadata) | No overlap with n = 506 / 1483. |
| Yu 2026 (preprint) | A one-step plateau gives h(n) ≥ ⌈(n+1)/10⌉; a two-step plateau gives a continuum | Shares the plateau / unit-saturation route used by PSO T4–T5. SPS T7 (exponential, under family hypotheses) and Yu (linear, under plateau hypotheses) are both conditional. Neither is instantiated at large n in this archive. |
| Triangular-lattice circle problem (Gauss / Hardy–Voronoi type) | Lattice-point discrepancy oscillations | The period of the Gate 29C law matches the leading dual-lattice oscillation period. The causal link is `[E]`. |

### 1.5 Elementary / folklore vs original: summary `[E]`

| Item | Classification |
|---|---|
| PSO T1–T2 | Formal generalization of a folklore principle (rattler / free space). Subsumed by SPS T1–T2. |
| PSO T3–T5 | Elementary corollaries. They formalize flagship `rem:pocket-open`. |
| PSO T6–T7 | Elementary planar-geometry lemmas. Sharp, but folklore-level. |
| SPS T1–T3 | Modest original formal generalization. Its only instance re-proves Paper 1 `h_eight`. |
| SPS T4, T5, T7 | Re-parametrization of Paper 3's pocket-switch theorems, with the stabilizer bound assumed. Lightly repackaged risk. |
| SPS T6 | Trivial. No known instance. |
| Gate 29C law | Original in its specific form; known phenomenon type; control `[U]`. |
| 506 / 1483 cores and bounds | Original data, standard methods. Not benchmarked externally. Not optimal: the two 506 configurations show certification ≠ optimality. |
| Gate 28B | Original rigorous negative result. Narrow; it qualifies the flagship's informal "discrete switch" illustration (pocket sizes `[U]`). |
| 29A-2 C2 | Narrow diagnostic. |

---

## 2. Q2: Publication verdict

### 2.1 Weighing the Audit 002 discrepancies and caveats, and non-optimality

| Item | Effect on publishability |
|---|---|
| **D1** (`sym_LLL` misreported) | The verdict is unchanged. A referee would flag a reporting error in the archive. |
| **D2** (P4 control unjammed) | **Material.** The headline empirical law has no seed-bias control. A referee would ask whether Δc reflects the optimizer rather than the geometry, and the archive cannot answer. |
| **D3** (LLR construction defective) | **Material** for any H5 / chirality claim. 29B-2 is unusable as evidence about chiral switches. |
| **D4** (`n_unknown` granularity) | Reporting hygiene. Affects completeness of any methods section. |
| **D5** (cascade rounds 2–3 `[U]`) | The provenance of the 506 search is incomplete. The certificate itself stays valid. |
| **C1** (`struts_core` omissions) | No effect: the identical core was reproduced independently. |
| **C2** (peeling strictness) | Rigidity conclusions depend on a convention at exactly-π gaps. This is disclosure-level, not fatal. |
| **C3** (under-converged 29B-2 baselines) | Rules out any structural C₃-vs-D₃ claim. |
| **C4** (t* near solver tolerance) | Rigidity and prestress certificates are floating-point with an a-posteriori margin, not exact or interval. A rigorous discrete-geometry venue would treat "certified rigid" as numerical evidence. |
| **Non-optimality at n = 506 / 1483** | Two certified-rigid 506 states differ by ΔD = 0.00336, so the certified cores are local optima of unknown global status. Any "record" framing would need an external comparison, which is `[U]`. |

### 2.2 P1: a full paper

- **For:** the archive is large, exact and well audited, and two cycles of pre-registered gates were reported with all failures included (`I4.e`).
- **Against (referee level):**
  - There is no main theorem. No new deductive result applies at an n where h(n) is unknown. Part II of SPS re-parametrizes Paper 3, and T6 is trivial.
  - The empirical results concern non-minimisers and lack external benchmarks.
  - The deductive and empirical tracks do not connect: theorems about minimisers, data about heuristic states.
  - A full paper would have to pad thin, unconnected components to reach length.
- **Assessment:** infeasible on the current evidence.

### 2.3 P2: a short note, with the exact minimal scope and a no-padding check

**Most defensible minimal scope (one theme only).**
- An empirical note on the Gate 29C law.
- The 12-size pre-registered out-of-sample correlation, with the Cycle 28 −cos failure and the post hoc −sin discovery fully disclosed.
- The 47 exact certificates as data.
- The period-match observation as context.

**No-padding check:**

| Candidate add-on | Decision | Reason |
|---|---|---|
| PSO / SPS lemmas | Excluded | Unrelated to the law; folklore or repackaging (§1.5). |
| 506 / 1483 cores and bounds | Excluded | Different topic. Without an external benchmark, "improved bound" is internal only. |
| Gate 28B | Excluded | Different topic; corrective rather than constructive. |
| 29B-2, 29A-1/2, 28A | Excluded | KILL / method-internal; D3 and C3 make 29B-2 unusable. |

After exclusion, the note rests on **one correlation over 12 sizes, between two heuristic seed families from one optimizer, with its designed control `[U]` (D2) and no theory**. That does not survive a referee's first question: is this geometry, or the optimizer?

The alternative minimal scope is a deductive note on SPS T1–T3 plus PSO T6–T7. It fails the no-padding check as well: once the corollaries, folklore lemmas and repackaged Part II are removed, what remains is a generalized rattler principle whose only instance re-proves h(8) = ⊤.

- **For:** the quickest route to recording the out-of-sample law; the archive supports full transparency.
- **Against:** the missing control (D2); dependence on the optimizer; no theory; a known phenomenon type; heuristic data only.
- **Assessment:** both minimal scopes fail at referee level on the current evidence.

### 2.4 P3: do not publish now

- **For:**
  - It does not present heuristic regularities as structure, and it does not present local optima as records.
  - It avoids a repackaging critique against Paper 3 and the flagship.
  - It leaves the registered and published record (Paper 1, Paper 2, Paper 3, flagship) clean.
  - The archive (ledger, seals, specs, Audits 001–003) preserves every result with its verification level.
- **Against:**
  - The pre-registered out-of-sample Gate 29C result and the improved exact upper bounds at n = 506 / 1483 stay unpublished, and so are not citable as peer-reviewed results.
  - The Gate 28B qualification of the flagship's "discrete switch" illustration stays internal.

### 2.5 Decision

**P3.** The decisive reasons:
1. There is no deductive result that reaches a note threshold.
2. The only out-of-sample empirical law lacks its control.
3. All empirical objects are non-minimiser heuristic states without an external benchmark.
4. Every minimal P2 scope fails the no-padding check.

---

## 3. Q3: Palomar-readiness verdict

### 3.1 Policy basis applied

The criteria below are as summarized in the PI's pause brief. The official text is `[U]` in this repository. No score is assigned or implied.

- The result must plausibly warrant a research paper or note.
- A credible research area and audience must exist.
- Below the notability floor, rejection is mandatory.
- Excluded:
  - trivial results;
  - definitions designed to manufacture conclusions, including vacuous or uninstantiated conditional structures;
  - duplicated or lightly repackaged work.
- An update must use the same repository, project path and comparator config path, and it triggers a full fresh review.

### 3.2 Per-group analysis

| Group | Vacuity / instantiation | Proof depth `[V]` module size; `[E]` character | Overlap | Editorial floor `[E]` |
|---|---|---|---|---|
| **PSO T1–T2** | Non-vacuous. At n = 3, F(A∖{p}) = {p, mirror of p}, so T2's hypotheses hold. No instance at an n where h(n) is unknown. | 464-line module overall. Moderate: finiteness of congruence classes plus two-circle intersection; IVT. | Subsumed by SPS T1–T2 (k = 1). Generalizes Paper 3 `h_eq_top_of_infinite_interior_pocket`. | Below the floor stand-alone. |
| **PSO T3–T5** | Non-vacuous at n = 3 (T3, T4). T5 holds only trivially at n = 7 (p′ = p). | Shallow: corollaries of T2 and unit saturation. | III.1 → `isUnitSaturated_of_isMinimiser_of_h_lt_top`; `rem:pocket-open`; `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`. | Below the floor; formalized flagship prose. |
| **PSO T6–T7** | Unconditional and instantiated (unit square; sharp √3 configuration). | Elementary Euclidean. | Folklore. | Excluded as trivial / folklore-level. |
| **SPS T1–T2** | Non-vacuous (n ≤ 7). | 752-line module overall. Moderate. | Generalizes PSO T1–T2 and the Paper 3 infinite-pocket theorem. | Below the floor stand-alone. |
| **SPS T3** | Instantiated on paper only at n = 8, where the conclusion is Paper 1 `h_eight`. | Moderate (perturbation argument). | Paper 1 `h_eight`, `h_eq_top_of_interior_deg_le_two` (a separate registered entry). | Below the floor; cross-entry duplication risk. |
| **SPS T4, T5, T7** | `IsSectorPatchFamily` instantiable only degenerately (k = 1, n = 8). T7 depends on an assumed `hanchor` bound. | Shallow to moderate; direct from the structure axioms. | Paper 3 `isMinimiser_and_extremePts_pocketConfig`, `pocketConfig_injective`, `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily`; flagship III.5. | Lightly repackaged; conditional structure with no non-degenerate instance. Excluded. |
| **SPS T6** | Uninstantiated: hypotheses unmet at n ≤ 8; no archived pair of minimisers. | Trivial (congruence invariance). | None. | Excluded as trivial and vacuous in practice. |

**Area and audience.** A credible area exists: discrete geometry, Erdős problems, and formalized mathematics. This criterion is met at the area level. The failing criteria are notability, triviality, vacuity and duplication.

### 3.3 R1: a new entry

**Exact candidate subset** (strongest, non-duplicative):
- `finite_collectiveFreeSpace_of_h_lt_top`
- `not_joinedIn_collectiveFreeSpace_of_h_lt_top`
- `h_eq_top_of_strict_collective_clearance`
- `four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter`
- `sqrt_three_lt_dist_of_crossing_pocket_bridge`

PSO T1–T2 are subsumed by the k = 1 case. PSO T3–T5 are corollaries. SPS T4–T7 are excluded per §3.2.

- **For:**
  - Kernel-checked with standard axioms, and `statement_amendments = 0` (C009, C016).
  - Clean statements, which do not disturb the existing entries.
- **Against:**
  - The subset does not plausibly warrant a paper or note (§2.3).
  - Two of the five are folklore-level lemmas.
  - SPS T3's only known instance duplicates a theorem in the Paper 1 entry.
  - SPS T1–T2 generalize a principle already registered in substance (Paper 1 / Paper 3).
  - The modules depend on the internal `Erdos103` library and would need a self-contained challenge file. Whether their definitions align with the registry's shared core definitions is `[U]`.
- **Assessment `[E]`:** likely below the notability floor.

### 3.4 R2: a v2 update of `PALOMAR-2026-12-04-000005`

**Candidate declarations to add:** the same five as R1. Adding SPS T4, T5 and T7 next to III.5 would invite a duplication finding.

**Mechanics `[V]`** (tree inspection). The update would have to come from the flagship's project path and comparator config:
- `ChallengeFlagship.lean`;
- `comparator_flagship.json`;
- `flagship/formalization.yaml`.

These exist only on the parentless `flagship-v1.0.0` release tree, not on `research/cycle29`. The new statements would have to be re-expressed in the flagship's self-contained pure-Mathlib specification. That means new statement text and a new statement-lock version (`I5.b`), outside this pause's zero-modification scope.

- **For:**
  - The additions are thematically adjacent to Arc III (III.1, III.5) and Open Problem 4.
  - It keeps one consolidated entry rather than a thin new one.
- **Against (risk of reopening):**
  - A full fresh review re-examines all 16 registered theorems.
  - The additions are partly folklore and partly overlapping with Paper 3, the paper that III.5 itself consolidates.
  - Reviewers may read the additions as lightly repackaged, or the `IsSectorPatchFamily` / `HasOrderThreeSymmetry` structures as uninstantiated conditionals. That reading could weaken the assessment of an entry that currently stands.
  - SPS T3 would add a theorem whose only instance belongs to the separate Paper 1 entry. The flagship declares itself disjoint from Paper 1.
- **Assessment `[E]`:** the risk outweighs the marginal gain.

### 3.5 R3: do not submit

- **For:**
  - Both registered entries stay stable.
  - It avoids submitting content that is below the floor or repackaged.
  - It is consistent with P3.
  - The kernel-checked modules remain in the repository with their audits.
- **Against:**
  - The Cycle 28–29 Lean work stays unregistered.
  - The modest genuine generalization (SPS T1–T3: boundary-allowed, k-vertex form of the rattler principle) gets no registry visibility.

### 3.6 Decision

**R3.** R1 is likely below the notability floor. R2 would reopen a full fresh review of a registered 16-theorem entry for marginal, partly repackaged additions that cannot be ported without statement changes outside this pause's scope.

---

## 4. Q4: Verification-level table (all Cycle 28–29 claims)

`[V]` tags are carried from Audits 001 and 002 (as_of 2026-12-06T03:46Z for Cycle 28, 05:14Z for Cycle 29). Artifact identity was re-confirmed by SHA-256 at 07:00Z. Nothing was re-executed (see the independence section).

### 4.1 Deductive, kernel-checked `[V]`

| Claim | Ledger | Scope | Non-vacuity status |
|---|---|---|---|
| PSO T1 finite F(A∖{p}) | C009 | Exact locked statement (Spec 001; amendments 0); axioms `propext`, `Classical.choice`, `Quot.sound`; 0 `sorry` | Non-vacuous (n = 3..7); no instance at an open n |
| PSO T2 ¬JoinedIn | C009 | as above | Non-vacuous (n = 3: two-point F) |
| PSO T3 open-segment obstruction | C009 | as above | Non-vacuous (n = 3) |
| PSO T4 d < 1 ∨ d > D | C009 | as above | Non-vacuous (n = 3: second disjunct) |
| PSO T5 d < 1 for hull-interior p | C009 | as above | Trivially instantiated only (n = 7, p′ = p) |
| PSO T6 crossing-segment inequality | C009 | Unconditional | Instantiated; equality at the unit square |
| PSO T7 √3 bridge bound | C009 | as above | Instantiated; threshold sharp as infimum |
| SPS T1 finite F_k | C016 | Exact locked statement (Spec 003; amendments 0); same axioms; 0 `sorry` | Non-vacuous (n ≤ 7) |
| SPS T2 ¬JoinedIn F_k | C016 | as above | Non-vacuous (n ≤ 7) |
| SPS T3 strict clearance ⇒ h = ⊤ | C016 | as above | On-paper instance at n = 8 (Paper 1 `h_eight` conclusion); not in Lean |
| SPS T4 state minimality | C016 | as above | Degenerate only (k = 1, n = 8) |
| SPS T5 `patchState` injective | C016 | as above | Degenerate only |
| SPS T6 C₃-chirality ⇒ h ≥ 2 | C016 | as above | **No known instance** |
| SPS T7 2^k ≤ M·h(n) under `hanchor` | C016 | as above; M assumed | Degenerate only (k = 1, conclusion trivial at h = ⊤) |

The non-vacuity assessments are `[E]`: paper-level reasoning on Paper 1 statements (`[L]` as registered) and on the Bezdek–Fodor configuration (`[S]`).

### 4.2 Exact computational / statistical `[V]`

| Claim | Ledger | Scope | Limitations |
|---|---|---|---|
| Gate 28A-1 FAIL (3/4 ≥ 500 unit triangles) | C010 | 5 `N_DEV` cores; Q = 10^85 | Method-internal gate |
| `506_c22win_final` rigid core (D = 23.296511960…, n_mob = 13) | C011 | One configuration; exact D upper bound | Rigidity is float-level (C4); not a minimiser; Group II `n_unknown = 2` |
| Gate 28B: 0/153 π₀ ≥ 2; k_disc^(m=1) = 0 | C012 | 7 heuristic `N_DEV` cores; m = 1 only; 110-digit plus Lipschitz certificates | Heuristic sample; says nothing about minimisers |
| Gate 28C FAIL, r = 0.1986 | C013 | 11 sizes; −cos form | — |
| Gate 29A-1 PASS, 1483-final core (d_f = 0, t* > 0, n_mob = 30) | C017 | One configuration; D exact | t* below solver tolerance at Σw = 1, resolved at float precision (C4); C1 member-list caveat (no effect) |
| Gate 29B-1, `506_vacancy_best` D = 23.293156538596845 (n_mob = 16; WEAKEN) | C018 | One configuration; exact D upper bound on D(506) | "Record" is internal only (`[U]` externally); D5 provenance gap; not a minimiser |
| Gate 29C PASS, r = 0.8385 (one-sided p = 3.28e-4 t-test; p = 7.8e-4 permutation) | C019 | 12 pre-registered `N_DEV` sizes, two heuristic seed families, one optimizer; 47/47 exact certificates | P4 control `[U]` (D2); post hoc origin of the functional form (C015); no theory |
| 29A-2 forensics; C2 t* = 0 on two relaxed cores | C020 | 4 targets (forensics); 2 relaxed cores (t*) | Peeling-convention dependence (C2) |
| Gate 29B-2 KILL by rule (0/3) | C021 | 3 sizes | D1 correction; C3 under-converged baselines; H5 untested (D3) |
| Derived ΔD vs flagship §5.2 (−0.00856 at 506; −0.000133 at 1483) | this audit | Arithmetic on archived exact values | Internal comparison only |

### 4.3 `[L]`

| Claim | Ledger | Note |
|---|---|---|
| Gate 28A-2a FAIL (0/4); Gate 28B H4 KILL (0/124 at m ∈ {2, 3}); Arm 28C D values | C014 | Not re-executed or not persisted |
| Gate 29A-2 FAIL (0/4) post-activation; Cycle 28 Arm 28C baselines cited in C3 | C022 | Not persisted |
| Registry entries and theorem counts (Paper 1 v2 with 25 theorems; flagship v1 with 16) | C002, `research/oracle.md` | Registry state not re-checked against the live registry |
| `N_CONFIRM` `confirm_peeks` = 1 (spent) | `research/oracle.md` | Unchanged by this evaluation |

### 4.4 `[E]`

| Claim | Ledger / source |
|---|---|
| Post hoc −sin form, r = 0.6836 (Cycle 28) | C015 |
| Row-parity / lattice-commensurability interpretation of Gate 29C | this audit §1.3 |
| Typicality of the rattler fractions (2–3%) | this audit §1.3 |
| All novelty, overlap, floor and publication judgments | this audit §§1–3 |
| Non-vacuity assessments | this audit §4.1 |

### 4.5 `[U]` and failed controls

| Item | Ledger / source |
|---|---|
| **Failed control:** Gate 29C P4 random-seed contrast. 12/12 controls unjammed; `n_unknown_secondary = 12`. | C023, D2 |
| H5 chiral sector-switch mechanism: untested (`n_unknown = 3`) | C023, D3 |
| Arm 29B-1 cascade rounds 2–3 | C023, D5 |
| Per-arm `n_unknown` for Arms 29A-1, 29A-2 and 29B-2 | C023, D4 |
| Status of the n = 506 / 1483 values against external literature or record tables | this audit §1.3 |
| Whether any archived configuration is a minimiser; global optimality at n = 506 / 1483 | this audit §1.3 |
| h(n) for n ≥ 9; Open Problem 4 | C008, flagship |
| Official Palomar policy text; definitional alignment of the Cycle 28–29 modules with the registry's shared core | this audit §3 |

---

## 5. Q5: Sign-off

- **Publication:** **P3** (do not publish now).
- **Palomar:** **R3** (do not submit; no new entry and no v2 of `PALOMAR-2026-12-04-000005`).
- **Key reasons:**
  - The kernel-checked Cycle 28–29 content consists of a modest formal generalization of the rattler / free-space principle (SPS T1–T3, subsuming PSO T1–T2), elementary corollaries and lemmas (PSO T3–T7), and a re-parametrization of Paper 3's pocket-switch theorems with an assumed stabilizer bound (SPS T4, T5, T7), plus a trivial, uninstantiated symmetry result (SPS T6).
  - The verified empirical findings are exact or pre-registered but confined to heuristic non-minimiser configurations. They have no external benchmark, and the one out-of-sample law (Gate 29C) lacks its seed-bias control.
- **What was not done:**
  - No experiments.
  - No code, Lean or spec changes.
  - No re-execution of Audit 001/002 checks; tags are carried with hashes re-confirmed.
  - No access to the sealed holdout.
  - No follow-up research proposed.
- **This document is a local internal pre-pause editorial evaluation, not an official Palomar Registry review.**
