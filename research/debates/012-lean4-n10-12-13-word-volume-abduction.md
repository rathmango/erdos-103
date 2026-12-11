# Debate 012: Kernel Word Volume of the n = 10, 12, 13 Covering Proof (Round 2)

- **Date (UTC):** 2026-12-11
- **Trigger:** Milestone M0 (`gen_n10_12_13/results/m0_report.md`, ledger C074) measured exact-replay programs of
  3,402,562 / 16,399,358 / 115,795,393 VM words (n = 12 / 10 / 13), 12–27× the Decision 017 projection; this breaks the
  M1 budget, a new obstacle under AGENTS Rule 1.
- **Protocol:** blind two-stage cross-family abduction. Partner A = Claude Code Fable 5.2 high, Partner B = Codex Astra
  6.2 high, both fresh workers in empty isolated folders (no repository access), brief-only, English. Brief lint:
  `PHASE-1 BRIEF LINT CLEAN (0 violations, domain=math)`. Pool: `POOL_CLEAN`, seed 31987978, 3 cards
  (Card-1, Card-2 = Partner A; Card-3 = Partner B). No Lead option entered Stage 1 or Stage 2.
- **Outcome:** converged (Section 4). Decision: [018](../decisions/018-lean4-n10-12-13-covering-tree-regeneration.md).

## 1. Stage 1 Brief (verbatim)

# Round 2 — Stage 1 Blind Brief (Lean 4 formalization, Erdős #103 at n = 10, 12, 13: kernel workload)

Context: Erdős Problem #103 concerns n-point subsets of the Euclidean plane with all pairwise distances >= 1. D(n) is the minimum possible diameter; h(n) is the number of congruence classes (full planar isometry group, reflections included) of diameter minimisers, valued in N ∪ {∞}.

## 1. Raw Verified Observations ([V])

### 1.1 Target statements (paper results, dual-verified, not yet formalized)
- n = 12: D(12)^2 = 5 + 2√3 (root of z^2 - 10z + 13), and h(12) = 1.
- n = 10: D(10)^2 = z10*, the unique real root in a rational bracket of width <= 1e-28 of a monic degree-22 integer polynomial P10 (6 real roots total; coefficients up to 8 decimal digits; irreducible mod 5 via Rabin test); z10* ≈ 7.713455164156202; h(10) = 1.
- n = 13: D(13)^2 = z13*, the unique real root in a rational bracket of a monic degree-18 integer polynomial P13 (irreducible mod 23); z13* ≈ 9.930035788773031; h(13) = 1.
- Secondary paper facts (also verified, not required by the two headline statements): symmetry groups D_3 (n=12), C_1 chiral (n=10), Z_2 (n=13); unit-equilateral-triangle counts #K3 = 7 / 2 / 2.

### 1.2 Canonical Lean definitions that the final statements must use (Lean 4 v4.36.0 + Mathlib v4.36.0)
- Plane := EuclideanSpace ℝ (Fin 2).
- separatedSets n := { B : Finset Plane | B.card = n ∧ pairwise edist >= 1 }.
- IsMinimiser n A := A ∈ separatedSets n ∧ IsMinOn (Metric.diam) (separatedSets n) A.
- Congruent A B := ∃ f : Plane ≃ᵢ Plane, f '' A = B.
- h n : ℕ∞ := ⨆ over finsets S of minimisers that are pairwise non-congruent, of S.card.
- minDiam n := sInf (image of Metric.diam over separatedSets n).
- These definitions exist in a frozen, published library and are reused read-only; a self-contained "Challenge" file restating them over pure Mathlib is the registry convention.

### 1.3 Certificate semantics (identical schema for all three sizes; integer coordinates)
- Normalization: diameter pair pinned at p0 = (0,0), p1 = (U,0); all n points in x ∈ [0, U], y ∈ [-7U/8, 7U/8]. Integer constraints on every pair: squared distance in [L_n, U^2], where L_n is an integer lower cutoff below U^2 / D(n)^2.
- Grid: nx × ny rectangular cells, dx = U/nx, dy = 7U/(4 ny); cell diagonal squared < L_n, so each cell contains at most one point. Cells compatible with both anchors form a pool (28 cells for n=10,12; 30 cells for n=13). Root boxes = k-cliques (k = n-2 free points) in the pairwise cell-compatibility graph, reduced to one canonical representative per orbit of the Klein group V4 = {id, x-mirror x ↦ U-x, y-mirror y ↦ -y, both} by lexicographic minimum over the 4 sorted images (orbit-stabilizer sum check against total clique count).
- Per tree node: an outward 5-sweep integer FBBT pass over all pairs (uses integer square roots for interval narrowing); a node whose FBBT pass returns empty is an interval leaf.
- Leaf types: interval (FBBT empty); "F" Farkas leaf = list of (pair-code, positive integer weight) aggregating secant/tangent linear inequalities, checked by an exact integer box-minimum > rhs test; "C" cone leaf = (anchor a ∈ {0,1}, integer direction (hx,hy)), an integer sign test over candidate unit/diameter neighbours of the anchor; "L" local leaf = (frame id, sx, sy, permutation π of the k free slots), checked by rational containment of each box (scaled by 1/U) within radius R_f of precomputed outward rational enclosures of the frame realization.
- Split node = (point index >= 2, axis, integer cut, left, right), closed halves [lo,cut] and [cut,hi]; cut strictly inside the FBBT-contracted interval.
- Roots that close at depth 0 by FBBT are not listed (implicit interval roots); only "nontrivial" roots carry explicit trees.

### 1.4 Size table (exact counts from verification receipts)
| n | k | grid | U | L_n | roots (nontrivial) | leaves I / C / F / L | splits | depth | cert gz / raw |
|---|---|---|---|---|---|---|---|---|---|
| 12 | 10 | 4×8 | 2^25 | 133,020,603,725,856 | 75,114 (1,644) | 85,651 / 456 / 3,712 / 5 | 14,710 | 37 | 0.309 / 0.994 MiB |
| 10 | 8 | 4×8 | 2^25 | 145,965,703,161,741 | 61,726 (4,510) | 156,446 / 42,142 / 129,623 / 13 | 266,498 | 67 | 6.524 / 23.21 MiB |
| 13 | 11 | 4×9 | 9·2^25 | 9,184,044,689,683,951 | 132,528 (33,660) | 893,895 / 77,345 / 385,829 / 23 | 1,224,564 | 97 | 29.661 / 97.21 MiB |
- n = 13 roots: 4,534,920 cliques → 1,133,982 V4-canonical → 132,528 after an exact 2-sweep integer FBBT pre-filter on the root boxes (1,001,454 pruned).
- n = 12 / 10 roots: 299,728 / 246,246 cliques → 75,114 / 61,726 V4-canonical (no pre-filter).
- Reference stdlib-Python replay times: n=12 ≈ 10 s, n=10 ≈ 62–76 s, n=13 ≈ 560–633 s; streaming C++ replay peak RSS 4.5–14 MiB.

### 1.5 Algebraic blocks inside the certificates
- n = 12: all 12 points given exactly in Q(√3) (unnormalized: unit edges = 1, diameter edges = 5+2√3; and frame-0 normalized: diameter = 1, unit edges = u = 1/z); 21 unit edges, 6 diameter edges, 39 inactive pairs checked strictly inside (1, z) by √3 interval bracket (width <= 1e-60); 6 frames, each frame rotation with unit vector of exact norm 1 in Q(√3). R_f = 1/100 for all frames; Lemma-3.1 weight scale 10^12; 40 weight rows × 26 edges per frame.
- n = 10: 13 unit edges, 5 diameter edges, 5 frames; 17×17 rational Krawczyk contraction on frame 0 (box radius <= 1e-35); frames 1..4 obtained from frame 0 by an exact square-root-free quadratic rotation formula; Kronecker RUR witness: coordinates x_i = NX_i(z)/P'(z), y_i = (NY_i(z)/P'(z))·y_ref with y_ref = ±sqrt(S(z))/|P'(z)| and S(z) > 0 on a tight bracket, each active-edge distance identity checked as an exact polynomial remainder = 0 mod P10, and RUR points shown to lie inside the Krawczyk box. R_f = 1/500; 32 weight rows × 17 edges per frame.
- n = 13: 19 unit edges, 6 diameter edges, 6 frames; 7×7 Krawczyk in an Eisenstein-reduced (√3-bracketed) coordinate system + exact polynomial-span check for all 25 active edges + 23×23 frame-0 Krawczyk + RUR mod P13 + quadratic propagation to frames 1..5. R_f = 1/400; 44 weight rows × 24 edges per frame.
- Every vertex of each S_n* has active degree >= 3 (number of incident unit or diameter edges); min active degree 4 / 3 / 3.

### 1.6 Paper proof skeleton (as written in the verified manuscript)
- Lemma (V4 root cover): every normalized optimal configuration has a V4-image whose free points lie in some canonical clique (in ascending cell order).
- Proposition (interval & Farkas soundness): FBBT-empty boxes and Farkas-certified boxes contain no real configuration satisfying the pairwise [L_n, U^2] constraints.
- Lemma (cone): if an optimal A lies in a "C" box, then moving anchor p_a by ε·h gives A' still optimal with z0(A') >= z0(A) + 1, where z0 = number of points of active degree 0 (rattlers).
- Lemma 3.1 (interval-tolerant local rigidity): for each frame f, with curvature multipliers q_e ∈ {8 (unit edge, no anchor), 2 (unit edge, one anchor), 0 (non-anchor diameter edge)}, if for all 4k signed basis directions v the rational residual E_v + (R_f/W)·Σ q_e w_{v,e} < 1, then any configuration with anchors (0,0),(1,0), moving points within ℓ∞ radius R_f of q_f*, unit edges >= u* >= u_n*, and diameter edges <= 1, equals q_f* exactly. An "L" leaf therefore forces D(n) = sqrt(z_n*) and congruence to S_n*.
- Global synthesis: pick A* maximizing z0 over all optimal sets; trace it down the tree; interval/F leaves impossible; C leaf contradicts z0-maximality; so A* reaches an L leaf, hence A* ≅ S_n* and max z0 = z0(S_n*) = 0; then any optimal A cannot reach a C leaf (would create z0 >= 1), so it reaches an L leaf, hence A ≅ S_n*. Existence: S_n* is a valid separated set with diameter sqrt(z_n*).

### 1.7 Existing kernel-checked Lean 4 artifact for n = 11 (frozen, published; zero edits allowed)
- Proves minDiam 11 = sqrt(z11) (z11 = unique root >= 8 of a quartic, 16-decimal bracket) and h 11 = ⊤; 0 sorry, 0 native_decide; axioms exactly {propext, Quot.sound, Classical.choice}.
- The n = 11 paper certificate (separate stdlib-Python verifier) has 75,790 roots, 877,040 leaves (281,255 I / 128,574 C / 467,159 F / 52 L), 801,250 splits, depth 66.
- The Lean replay data is NOT that tree. Its 2,759,420 nonzero 60-bit words split into 384,446 words for a root-layer prefix tree (30,860 prefix nodes; at each prefix node VM code runs on the partial box of the points placed so far, narrowing it or refuting the whole prefix with any VM leaf type; besides count/upper/mirror pruning; 2,463 depth-9 prefix leaves survive out of the 75,790 roots) and 2,374,974 words for the subtrees below those 2,463 survivors (5,385 chunks, 2,922 delegations, 0 mismatches against an independent emulator).
- Opcode scan of the 227 generated shard files (re-measured for this brief): contraction words 85.6–87.6 %, Farkas-term words 8.9–10.4 %, split words ≈ 41,500–42,500 (1.5–1.8 %), Farkas-finish ≈ 23,000–27,000, empty-check ≈ 14,600–15,700, cone ≈ 5,500–6,200. So the Lean subtrees contain ≈ 42 K splits, versus 801,250 in the paper certificate. The generator that produced these subtrees is not in the repository; how they were derived is [U].
- Encoding: Nat-only stack VM, 60-bit fixed-width instruction set (8 opcodes: contraction step with explicit witness integer k, split cut, delegate-to-subtree, empty check, Farkas term, Farkas finish, cone check, local-frame check); coordinates shifted to Nat (offset 2U); witnesses mean the kernel only checks k·k + m·m >= U^2-type inequalities (no square roots in-kernel). Words packed into 360/2880-bit Nat literals (hex-string macro expanding to nat_lit), balanced code tree; each chunk is a separate theorem `BoxCovered root` proved by `rfl` on a Bool-valued replay function, with dependencies on other chunk theorems (inductive covering predicate); a second inductive predicate stitches the prefix tree. 5,811 kernel rfl units; ≈ 230 generated shard files, ≈ 53 MB source.
- Hand-written soundness layer ≈ 9 modules (≈ 400 KB). Lemma 3.1 there is the strict form with integer frame centres; the cone predicate is discharged via a (diameter, diameter-pair-count) minimiser; h 11 = ⊤ via an explicit continuum family.
- Measured n = 11 costs on this host: cold parallel `lake build` of all 241 modules 5.48 min, RSS 1.48 GiB; official `lake comparator --paranoid` (6 kernels: lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron) 41.15 min, peak RSS 2.79 GiB; leanchecker-paranoid j=1 9.7–14.2 min (= 0.21–0.31 ms per word); nanoda j=4 1.3–1.6 min.

### 1.8 Lean work already built for n = 10, 12, 13 (independently audited: PASS, 0 blockers)
- A new size-generic library (≈ 3,000 lines, builds in 45 s, axioms exactly the standard three on 133 theorems) proves the real-number side generically in k (n = k + 2) and the grid unit U:
  - a closing theorem: given a candidate S : Fin n → ℝ×ℝ with pairwise squared distances in [1, z], every point having some partner at squared distance exactly 1 or z, and a per-size covering hypothesis, it concludes minDiam n = √z, the candidate is a minimiser, every minimiser is congruent to it, and h n = 1;
  - the per-size covering hypothesis: for every s >= U^2/z and every admissible integer-scaled configuration X (anchors (0,0), (U,0); all pair squared distances in [s, U^2]), some V4 image X' of X is either cone-improvable (an anchor move strictly increases the rattler count) or frame-identified (equal, as a labelled set, to a frame realization of the candidate);
  - generic leaf lemmas in witness form: one interval-end FBBT update with an integer witness k, emptiness by one pair, split, Farkas aggregation with box-minimum test, cone sign test with box-only s_max, Lemma 3.1 equality form with a rational check function, local-leaf containment transfer; a predicate "box closed" with one rule per leaf type.
- Not yet proved: any per-size data, the V4 root-cover lemma, VM/tree induction, the per-size algebra (Q(√3), RUR), the cutoff L_n <= U^2/z_n*.
- Kernel evaluation of the rational Lemma 3.1 check: plain `decide` gets stuck in Rat normalisation; `decide +kernel` works and adds no axioms. A synthetic n = 13-sized frame (13 points, 24 edges, 10^-40-denominator enclosures, W = 10^12, 44 residuals) took 26.3 s wall (`#eval` 6.1 s).

### 1.9 Measured replay of the three certificates (compiler + independent emulator; all gates pass)
- An ISA was written that replays the reference verifier exactly: same per-node 5-sweep FBBT boxes, same leaves, same splits, the n = 13 root layer as a checker-driven prefix DFS with the 2-sweep. Each interval-end update of the FBBT is one witness word; 60-bit words with 32-bit operand fields (n = 13 needs 30-bit cuts and 29-bit witnesses, which overflow the n = 11 widths of 27 and 26 bits). An emulator written only from the ISA text accepts all three programs; differential replay against the reference verifier: 0 structure / box / depth mismatches on 104,534 / 594,722 / 2,581,656 tree nodes (n = 12 / 10 / 13), n = 13 root boxes bit-identical (132,528); 16 / 16 / 18 single-word tamper mutations rejected.
- Word totals, exact replay: n = 12 3,402,562; n = 10 16,399,358; n = 13 115,795,393 (103,654,404 tree + 12,140,989 root layer). Words per tree node 32.5 / 27.6 / 40.2; per leaf 37.9 / 50.0 / 85.3. Narrowing (FBBT witness) words are 95.5 / 88.4 / 92.4 % of tree words.
- Per node type (words per node; n = 12 / 10 / 13): interval leaf 30.3 / 31.1 / 44.7; split 30.8 / 16.2 / 25.5; Farkas leaf 83.8 / 41.8 / 70.7 (Farkas-term words alone 48 K / 1.30 M / 5.29 M in total); cone leaf 90.2 / 42.4 / 67.6; local leaf 120 / 50 / 73.
- Trivial roots (closed at depth 0 by the 5-sweep) cost 2.01 M / 1.18 M / 3.05 M words (27.4 / 20.6 / 30.9 per root); the nontrivial trees cost 1.39 M / 15.22 M / 100.60 M. Words per nontrivial tree p50 / p90 / p99 / max: n = 12 228 / 1,395 / 10,954 / 143,956; n = 10 316 / 4,952 / 54,442 / 671,659; n = 13 345 / 3,067 / 43,007 / 1,801,948.
- n = 13 root layer: 1,366,082 DFS nodes visited (sound count and symmetry pruning only), 12.14 M words = 10.5 % of the total. The DFS also needs popcount / lowest-bit / mask-intersection on <= 30-bit masks and three V4 image masks per node (not priced in words). n = 10, 12 have no root pre-filter (0 root-layer words).
- Dependency-closed backward slice (keep only narrowing words whose results are read by the terminal; boxes become supersets): 2.30 M / 13.99 M / 96.55 M words (−32 / −15 / −17 %).
- Greedy step deletion with recomputed (largest valid) witnesses, measured on 2,000 sampled depth-0 interval roots per size: mean words per root 27.9 → 8.9 (n = 12), 21.1 → 7.2 (n = 10), 31.1 → 8.8 (n = 13). Not measured on whole trees.
- Offline nogood measurement (n = 13 root layer): cell-subset cores refuted by an iterated 5-sweep; 2,034 distinct cores modulo V4 (sizes 2–11) cover all 1,100,322 canonical cliques killed at depth 0; with them the prefix DFS would visit 431,539 nodes; core table did not saturate when the sample was doubled (+39 % new cores); 3 cores (25 V4 images) are not refuted within 6 rounds of that FBBT. 7,135 of the 33,660 nontrivial n = 13 roots also contain such a core.
- Operand bounds: Farkas weights <= 10^8 (27 bits), <= 23 terms per leaf; |cone h| <= 10^6; Farkas accumulators may exceed 63 bits at n = 13. Algebra side: P' != 0 and sign change proved by exact Taylor bounds on all 17 published brackets; RUR polynomial identities have exact quotient witnesses Q_e with <= 174-bit coefficients and degree <= 63; n = 12 frame is exact in Q(√3) with small numerators.
- Arithmetic at the n = 11 per-word rate (0.21–0.31 ms per word on leanchecker-paranoid j=1; not measured for this ISA): n = 12 12–18 min, n = 10 57–85 min, n = 13 6.8–10.0 h; ≈ 136 M words for the three sizes together.
- Reference replay times on the same certificates (stdlib Python): n = 12 ≈ 10 s, n = 10 ≈ 62–76 s, n = 13 ≈ 560–633 s.

## 2. Available Capabilities & Constraints
- Toolchain: Lean 4 v4.36.0, Lake, Mathlib v4.36.0 (pinned); the six-kernel comparator; `#print axioms`.
- Hard proof rules: 0 sorry; 0 native_decide (no `Lean.ofReduceBool`); axioms exactly {propext, Quot.sound, Classical.choice}; no custom axioms, `opaque`, `unsafe`, `partial`, `implemented_by`; final statements over the canonical definitions in §1.2 (fidelity checked against a pure-Mathlib Challenge restatement).
- Registry source conventions applied to the n = 11 entry: `module` headers; per-line <= 120 chars; per-file <= 10k lines.
- Freeze rules: zero edits to the published n = 11 library, the published n <= 8 library, both papers, the three bit-frozen certificates, and their seals. Reading them is permitted.
- Certificates may be re-encoded, compressed, re-derived, or augmented with extra witnesses by new generator code, provided every Lean-side fact is kernel-checked. The frozen certificates and the reference verifiers (stdlib Python; zero-dependency C++20 streaming) are available as data and as differential oracles. Nothing requires the Lean replay to follow the paper certificate's tree.
- Current project gates for the kernel workload (set by the project, not by the registry): per-word kernel cost <= 2× the n = 11 rate; n = 13 comparator --paranoid <= 120 min; peak RSS <= 5.5 GiB. Official registry resource ceilings for large kernel workloads: [U]. Whether the three sizes are one registry entry or three is undecided.
- Compute: one Apple M5 Pro host, 18 logical cores, 48 GiB RAM; Python 3, clang/g++, GMP, OpenMP. No GPU in scope.
- Labor: parallel Lean-capable worker agents (isolated git worktrees); an independent auditor for every milestone.
- Scope frozen by the human owner: no n >= 14 work; no GPU experiments.

## 3. Prior Kill / Failure Ledger (Premise Counts)
Measured failures from the n = 11 Lean work (all [V], this host class):
- Int arithmetic plus Nat.sqrt evaluated inside the kernel replay function: maxRecDepth on the first call (1 attempt, NO-GO).
- Monolithic theorem over ≈ 6,593 roots: failed at 1,238 s / 33.5 GiB RSS (1 attempt). Per-theorem chunks of ≈ 100 leaves lowered single-thread peak RSS 6.7×–7.6×.
- A legacy tree-verifier variant diverged from the Python oracle on 52 % of nodes (caught by differential replay; deleted).
- Equation-compiler `match` in hot VM paths: replaced by direct recursor dispatch, 3.8×–5.5× kernel speedup, 6.3× RSS drop on nanoda.
- Flat word-stream encoding via Nat.rec: +217–248 s on leanchecker-paranoid j=1, +120–440 MiB on nanoda j=4 (rejected).
- Pre-remediation resource gates (2.76 M words): exported .ndjson 259–269 MiB vs 185 MiB ceiling; comparator peak RSS 6.21–6.25 GiB vs 5.5 GiB; nanoda j=4 RSS growing 0.71–2.06 KiB/word (3 FAILs, closed after recursor dispatch + chunk restructuring).
- Per-theorem RSS on the comparator path: linear law of 111–248 KiB per word (R² 0.95–1.00, 80-run sweep).
Falsified in the n = 10, 12, 13 work:
- The previous round projected ≈ 0.28 M / 1.03 M / 4.27 M words (n = 12 / 10 / 13) by multiplying the paper-certificate node counts by 1.64 words per node (= 2,759,420 Lean words ÷ 1,678,290 n = 11 paper-certificate nodes). Measured exact replay is 12.2× / 15.9× / 27.1× that (§1.9). By §1.7 the n = 11 Lean words did not replay the n = 11 paper tree, so that ratio did not measure words per replayed node.
Untested:
- Kernel wall-clock and RSS of any n = 10, 12, 13 replay program (no Lean data file emitted yet).
- Words per node of any tree other than the paper certificates' trees.

## 4. Mode, Card Schema & Open Question
Mode: SEARCH

Submit either 1–2 Mechanism Cards OR exactly 1 Abstention Card, using the exact templates below (field labels verbatim).

```markdown
### CARD
- **Mode & Target:** <EXPLAIN or SEARCH> | <exact target, observable, lemma, or component>
- **Core Mechanism:** <1-2 concrete sentences explaining the causal or structural mechanism>
- **Why It Survives the Default Neutralizer:** <exact reason it defeats the baseline barrier / arbitrage / trivial obstruction / noise floor>
- **Premise Signature:** (<input_or_lever_class> | <target_scope> | <clock_or_intervention_point>)
- **Nearest Rival & Single Discriminator:** <strongest null/artifact rival> || <single test/check where mechanism and rival predict opposite outcomes>
- **Prior-Kill Separation:** <verified structural difference from Section 3 failed premises, or explicitly [U] if unverified>
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: <<5% | 5-20% | >20%> | Discriminator call: <YES/NO + specific direction> | 0-budget check: <metadata, finite-case, conservation, or unit-invariant check before spending main budget>
```

```markdown
### ABSTAIN
- **Blocking Constraint & Quantitative/Structural Basis:** Stop Type: <IMPOSSIBLE | UNRESOLVED_STOP | NEEDS_HUMAN_REFRAME> | <explicit bound, contradiction, actual limit, or honest lack of workable idea derived from [V] facts; no invented resource excuses>
- **Strongest Blocked Direction:** <single highest-conviction direction that would work if the blocker were lifted>
- **Missing Capability or Constraint Relaxation:** <exact missing resource, tool/lemma, rule change for human approval, or [U] if none>
- **Cheapest 0-Budget Prerequisite Check:** <exact static/feasibility check before spending evaluation effort>
```

In each card, the Core Mechanism and 0-budget check may be multi-sentence where needed, but stay concrete: name what the kernel would check, the expected word or node count per size with the arithmetic behind it, and the acceptance gate of the first milestone.

Open Question:

Given the facts above, how should the per-size covering hypothesis of §1.8 be discharged for n = 12, 10 and 13 so that the kernel-checked proof fits the single-host compute envelope and the project gates of §2, and what is the first measurement that would falsify your answer?

## 2. Stage 1 Slates (verbatim, author-labelled after unblinding)

### 2.1 Partner A (Fable 5.2 high) — became Card-1, Card-2

# R2 Stage 1 — Blind Abduction Cards (worker: fable)

Answer in one line: do NOT replay the paper trees. Discharge the covering hypothesis with a re-derived,
word-minimal certificate — n = 12 by exact replay as the kernel pilot (3.40 M words), n = 10 and n = 13 by
regenerated trees (Card 1) under a shared core-table root layer (Card 2). Word budget per size ≈ 5.0 M.
Budget arithmetic (from §1.7/§2): time 120 min × 2,759,420 / 41.15 min = 8.05 M words at 1× the n = 11 rate
(4.02 M at the 2× rate limit); RSS 5.5 GiB ÷ (2.79 GiB / 2.759 M words) = 5.44 M words (zero-intercept law).

### CARD
- **Mode & Target:** SEARCH | The tree part of the per-size covering hypothesis (subtrees below surviving roots): kernel program sizes W12 = 3.40 M (exact replay, pilot), W10 ≤ 4.0 M, W13 ≤ 5.0 M total with trees ≤ 3.8 M, against measured exact replay 3.40 M / 16.40 M / 115.80 M (comparator at the n = 11 rate: 51 min / 245 min / 1,727 min).
- **Core Mechanism:** A new offline generator emits, for the already-proved "box closed" rules only, a tree chosen to minimise kernel words instead of mirroring the paper tree: (a) lazy narrowing — an FBBT witness word is kept only if deleting it (with downstream witnesses recomputed as the largest valid ones) breaks some descendant terminal, and a kept word is hoisted to the highest ancestor so a subtree pays it once; (b) terminal-first collapse — at each node try to close the whole box by one terminal (FBBT to fixpoint, LP-optimal Farkas over all secant/tangent rows with ≤ 23 terms and weights ≤ 2^27, cone test) and split only on failure, picking the cut by word lookahead. The kernel checks exactly the n = 11 VM facts (witness inequalities k·k + m·m ≥ …, exact box-minimum > rhs, integer sign test, rational Lemma 3.1 check); no new leaf type, no square root. Arithmetic for the n = 13 nontrivial trees (100.60 M): narrowing ≈ 92.8 M, non-narrowing ≈ 7.8 M (5.29 M Farkas terms + 1.22 M splits + ≈ 1.26 M terminals). With narrowing ÷ a and node count ÷ c: W_tree ≈ (92.8/a + 7.8)/c M. At the measured a = 3.5 this is 34.3/c M, so ≤ 3.8 M needs c ≥ 9 (≤ 136 K splits); at a = 1 it needs c ≥ 26.5 (≤ 46 K splits, the size of the n = 11 Lean tree: ≈ 42 K splits, 2.37 M words, ≈ 27.5 words per node). n = 10 trees (15.22 M: 13.4 M narrowing + 1.84 M other): a = 3.5, c = 1 gives 5.7 M (88 min, marginal); c ≥ 1.5 gives ≤ 3.8 M. n = 12: no generator needed.
- **Why It Survives the Default Neutralizer:** The baseline obstruction is "exact replay is 115.8 M words and the last projection was wrong by 27×". This card assumes no words-per-node ratio: it starts from the measured per-type table and needs two factors that each have a [V] anchor — greedy deletion measured 3.1–3.5× on 6,000 depth-0 roots (27.9→8.9, 21.1→7.2, 31.1→8.8), and the n = 11 kernel-checked artifact covers its roots with ≈ 42 K splits versus 801,250 in the paper tree (19×) at an unchanged ≈ 27.5 words per node. Neither alone suffices for n = 13 (non-narrowing words alone are 7.8 M > 5.0 M, so deletion without collapse floors at 34.3 M; 100.6/19 = 5.3 M); the product 34.3/19 = 1.8 M has 2× headroom under 3.8 M.
- **Premise Signature:** (certificate re-derivation with a kernel-word objective: lazy witness deletion × terminal-first collapse | subtrees below surviving roots, n = 12/10/13 | offline generator before any Lean data emission; kernel sees only standard VM words)
- **Nearest Rival & Single Discriminator:** Rival: the paper trees are already near node-minimal for this leaf family — the n = 11 19× came from the prefix layer deleting whole roots (75,790 → 2,463 survivors), not from smaller subtrees, and the 3.5× is a depth-0 artifact because in-tree leaves live on boxes that need their ancestors' narrowing. || Regenerate the single heaviest n = 13 root (1,801,948 words ≈ 44.8 K nodes): mechanism predicts ≤ 90 K words (≥ 20×, ≤ 2.3 K splits-equivalent at 40 words/node); rival predicts ≥ 360 K words (< 5×).
- **Prior-Kill Separation:** (1) Not the falsified 1.64-words-per-node projection: every input is a measured exact-replay word count or the counted n = 11 opcode scan, and the gate is stated in words. (2) Keeps every n = 11 remediation: witness form (no Int/Nat.sqrt in kernel), recursor dispatch, balanced code tree (not the rejected flat Nat.rec stream), per-theorem chunks ≤ 1,000 words (RSS law 111–248 KiB/word ⇒ ≤ 0.24 GiB per theorem; no monolithic theorem). (3) The 52 %-divergence kill: a regenerated tree cannot be diffed node-by-node against the Python oracle, so acceptance must be the independent emulator plus root-box cover conservation and tamper mutations. [U]: whether the shifted word mix (fewer cheap contraction words, more Farkas/split words, 32-bit operands, > 63-bit accumulators at n = 13) keeps the per-word rate ≤ 2× n = 11.
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% (my estimate ≈ 40 % for n = 13 ≤ 5.0 M total, ≈ 85 % for n = 10 ≤ 4.0 M, ≈ 95 % for n = 12 exact replay) | Discriminator call: YES — the heaviest n = 13 root regenerates to ≤ 90 K words | 0-budget check: from the existing emulator logs, sort the 33,660 n = 13 nontrivial roots by words and read the share held by the 337 roots above p99 (each ≥ 43,007, so ≥ 14.5 M; the max root alone is 1.80 M = 36 % of a 5.0 M budget). If that share is ≥ 50 % the first measurement M0 runs on those 337 trees only. Conservation identities I checked on the brief's table and that the generator must preserve: leaves − splits = roots (89,824 − 14,710 = 75,114; 328,224 − 266,498 = 61,726; 1,357,092 − 1,224,564 = 132,528) and Σ(type count × words/node) = 3.40 / 16.39 / 103.69 M vs 3.40 / 16.40 / 103.65 M. First falsifying measurement M0 (offline, no kernel): stratified n = 13 sample (all 337 roots above p99, 300 from p90–p99, 300 below p90), projected W_tree ≤ 3.8 M → GO; 3.8–6.8 M → GO only with Card 2's in-tree stretch; > 6.8 M (total > 8.05 M) → this answer is falsified for n = 13 under the current gates.

### CARD
- **Mode & Target:** SEARCH | Root layer, depth-0 closures and cross-root sharing: replace the n = 13 root-layer DFS words (12.14 M) and trivial-root words (3.05 M), and the trivial-root words at n = 12 / 10 (2.01 M of 3.40 M / 1.18 M), by a kernel-checked sub-configuration nogood ("core") table with a subsumption rule; target ≤ 1.2 M words for the n = 13 root layer (12.7× below 15.19 M).
- **Core Mechanism:** A core is a partial box (m ≤ 11 cells for m free points, all other points unconstrained) proved closed once by the ordinary VM; two generic lemmas make it reusable — closedness is antitone in the box and invariant under relabelling free points, and the covering predicate is V4-invariant because "some V4 image" is already inside the §1.8 hypothesis, so one proof serves up to 4 images. The kernel then walks the prefix tree in ascending cell order and each visited node costs one data word plus mask work: descend, count-prune, symmetry-prune, or "killed by core c", checked as (coreMask AND prefixMask) = coreMask. Arithmetic: 2,034 cores cover all 1,100,322 depth-0 kills (1,001,454 pre-filtered + 98,868 trivial roots; 541 kills per core) and cut the DFS from 1,366,082 to 431,539 nodes; 431,539 × ≈ 2 word-equivalents = 0.86 M, plus 2,034 cores × ≤ 150 words = 0.31 M (the 3 cores not refuted in 6 rounds get small split trees) ≈ 1.2 M. It also deletes 7,135 of the 33,660 nontrivial roots. Stretch: the same subsumption opcode inside trees, with cuts restricted to a dyadic lattice per cell so equal sub-boxes recur across sibling roots.
- **Why It Survives the Default Neutralizer:** The baseline obstruction is "depth-0 cost scales with the 1.13 M canonical cliques (12.5 words per prefix node at n = 11: 384,446 / 30,860, because VM code runs at every node)". Here VM code runs only inside the 2,034 shared core proofs; prefix nodes carry containment checks only, and full coverage by that table is already a measured offline fact, not a projection.
- **Premise Signature:** (shared refutation lemmas with monotone subsumption + V4 invariance | root layer and depth-0 closures of all three sizes, stretch: in-tree leaves | Lean-side: two generic lemmas + one opcode; generator-side: core extraction before tree generation)
- **Nearest Rival & Single Discriminator:** Rival: the unpriced DFS mask work (candidate mask, popcount, lowest bit, three V4 image masks) costs ≥ 10 word-equivalents per visited node, so the root layer stays ≥ 4.3 M and the core table buys nothing over the n = 11 design. || Kernel micro-benchmark of the prefix walk alone on n = 12 (28-cell pool, 75,114 canonical cliques, no VM code): mechanism predicts ≤ 3 word-equivalents per visited node (≤ 0.93 ms on leanchecker-paranoid j=1); rival predicts ≥ 10.
- **Prior-Kill Separation:** Each core is its own small theorem (≤ 150 words ⇒ ≤ 36 MiB by the 248 KiB/word law), so neither the monolithic-theorem kill nor the flat-stream kill applies; the layout is the kernel-validated n = 11 two-predicate prefix design with the per-node VM work moved into a shared table. The in-tree stretch is [U]: no measurement exists on how many points a typical in-tree leaf really reads.
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% for the root-layer scope (my estimate ≈ 60 %); the in-tree stretch alone 5-20% | Discriminator call: YES — ≤ 3 word-equivalents per visited prefix node | 0-budget check: with the existing emulator, sum the exact-replay words of the 2,034 core proofs (gate ≤ 0.31 M) and count the 431,539-node walk's data words; then extract cores for n = 12 and n = 10 (prediction ≤ 600 cores each covering all 73,470 / 57,216 trivial roots). For the stretch: histogram of the number of points read by the dependency-closed slice of each n = 13 in-tree interval/Farkas leaf — if the median support is > 6 of 13 points, drop the stretch.

## Supporting notes
1. Why exact replay is out for n = 13 and n = 10: 115.80 M words → 28.8 h comparator and ≈ 117 GiB by the zero-intercept RSS law; 16.40 M → 245 min. The backward slice alone leaves 96.55 M. n = 12 fits as is (51 min; ≈ 3.4 GiB).
2. Combined n = 13 target: root layer ≤ 1.2 M + trees ≤ 3.8 M = 5.0 M words → 75 min comparator at 1× rate (120 min is reached at 1.61× the n = 11 per-word rate) and 3.9–5.1 GiB RSS. So for n = 13 the effective rate gate is 1.6×, not 2×.
3. Sequence: M0 (offline word projection, Card 1) and the Card 2 static count run first and cost no Lean work. M1 is the first kernel measurement: n = 12 exact replay, 3,402,562 words, gates leanchecker-paranoid j=1 ≤ 35 min (0.62 ms/word; expected 12–18 min), comparator ≤ 101 min (expected 51), per-theorem RSS ≤ 248 KiB/word. M1 is the only thing that tests the new ISA's per-word rate (32-bit operand fields).
4. The n = 11 19× split reduction is not understood ([U], generator missing). Card 1's rival attributes it to the prefix layer; if that is true, the weight moves to Card 2's in-tree stretch. Recovering how the n = 11 subtrees were derived (shard opcode traces vs the paper tree on a few shared roots) is a cheap read-only side check.
5. Unpriced constraint to settle before any emission: the n = 11 ledger shows a 185 MiB export (.ndjson) ceiling that 2.76 M words overran at 259–269 MiB before remediation. 185 MiB / 2.759 M = 70 bytes per word is the densest that could fit; at that density 5.0 M words is 335 MiB. If that ceiling is a per-entry registry rule, the per-size budget is ≈ 2.8 M words, not 5.0 M, and n = 13 needs c ≥ 15 at a = 3.5. Read the ceiling's source and the n = 11 post-remediation export size first.
6. Entry structure: three registry entries over one shared generic library keep each comparator run and RSS peak independent; one combined entry would have to fit ≈ 10 M words (3.4 + ≤ 4.0 + ≤ 5.0 with n = 12 unreduced) and fails both the 120 min and 5.5 GiB arithmetic.
7. Not proposed: in-kernel integer square root (NO-GO precedent), new leaf types (second-order/stress leaves reduce to the existing Farkas bound with the same 8/2/0 curvature constants, so no asymptotic gain away from S_n*).
8. Hand-written Lean work implied: VM soundness for the 32-bit ISA, tree and prefix induction, V4 root-cover (via V4-invariance of the predicate rather than lex-min reasoning where possible), subsumption lemma, per-size algebra — none of it depends on M0's outcome, so it can proceed in parallel with n = 12.

### 2.2 Partner B (Astra 6.2 high) — became Card-3

### CARD
- **Mode & Target:** SEARCH | Discharge the §1.8 cover by direct replay for n = 12 and 10, and by reusing proofs of infeasibility across different n = 13 roots and split branches.
- **Core Mechanism:** For n = 12 and 10, prove soundness of chunked replay and feed it the measured 3,402,562 and 16,399,358 words. For n = 13, extract from an interval or Farkas refutation just the input coordinate bounds it used, name its points by occupied grid cell, and prove once that those bounds are jointly infeasible. During a new prefix and split search, close any box implying those bounds by a checked call to that lemma, even if other points have yet to be placed.
- **Why It Survives the Default Neutralizer:** Backward slicing makes one execution shorter. A projected refutation can eliminate many executions, including both children of a split when its assumptions already hold at the parent. The measured 7,135 nontrivial roots containing a refutable core establish an opportunity beyond trivial roots. Reuse below split nodes, which this proposal needs, is unmeasured.
- **Premise Signature:** (coordinate-bound support of an infeasibility proof | all placements extending that partial box, across root and split boundaries | before placing the next point or executing the next split)
- **Nearest Rival & Single Discriminator:** Refutations mostly depend on root-specific cuts, so support projection saves little beyond the measured root cores. || On the same n = 13 forest, compare root-core pruning alone with root-core pruning plus cross-branch projected lemmas. Charge definition bodies once and every lookup, implication check and fallback. Does the second version fit a 5.0 M-word tree budget, including calls, with the first version above budget?
- **Prior-Kill Separation:** The proposal derives each lemma from actual replay dependencies, with a kernel proof of substitution and box inclusion. It uses no ratio between different trees. The n = 11 split reduction is not a premise. Keep the balanced literal encoding, bounded theorem chunks, direct recursors and Nat square witnesses from the successful implementation.
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: 5-20% | Discriminator call: YES, projected reuse brings the n = 13 tree below 5.0 M words; this is a low-confidence search prediction. | 0-budget check: the published 5.29 M Farkas terms alone exceed that budget by 0.29 M before charging any other opcode. Reject any design that still emits every original Farkas term per occurrence. Also reconcile “3 cores (25 V4 images)”: three individual cores have at most 12 distinct V4 images. Require an explicit interpretation or individual checked proofs before crediting those closures.

**Kernel obligations and first measurement**

- Prove root enumeration complete from the occupied-cell mask, including a tie rule for points on grid boundaries and transport of the sorted labels under the chosen V4 image. Replay splits with both closed children. Restrict projected lemmas to infeasibility. Check cone and local outcomes on the complete labelled configuration, then transport the latter through its frame permutation. A missing or invalid reuse candidate always falls through to the ordinary covering proof.
- In a reusable lemma, retain only the premise endpoints needed by the terminal and its witness steps. At each call check the injection into current slots, anchor identities, and the direction of each endpoint inclusion. A valid call proves infeasibility for every completion. Index candidates off-kernel and encode a witness ID where practical. Charge any checker-driven prefix mask traversal even when it emits zero instruction words.
- For n = 13 the working forecast is at most 6.0 M words: 1.0 M for core proofs and root instructions plus 5.0 M for the remaining forest and its shared lemmas. After the 7,135 known core hits, 33,660 − 7,135 = 26,525 nontrivial roots remain. The tree allowance is just 188.5 words per remaining root, amortized, versus 100.60 M / 33,660 ≈ 2,989 originally. These are falsifiable design targets. The 431,539 projected prefix visits carry an additional, unpriced kernel cost.
- First measure a paired n = 13 compiler census over the full forest, before emitting Lean shards. Count unique proved bodies, all call sites and their operands, prefix visits and fallback words separately. Full counts prevent the 1,801,948-word largest tree from disappearing in a median-root estimate. Exceeding either assigned word budget falsifies this forecast, even if some other design could meet the wall-clock gate.
- First Lean milestone: one end-to-end panel including the root-mask traversal, core calls, long Farkas leaves with multiword accumulators, and heavy split subtrees. Scale each measured component by its own census count. At n = 11's aggregate comparator rate, 6.0 M words would cost 41.15 × 6.0 / 2.75942 ≈ 89.5 min, leaving 30.5 min for excess cost including prefix work and algebra. Accept the panel only if its component-weighted estimate including fixed costs is ≤ 120 min, the single-kernel per-word cost is ≤ 2× its matched n = 11 rate, and peak RSS at intended shard concurrency is ≤ 5.5 GiB. Final acceptance requires the actual full comparator and axiom check.
- The cover must consume checked per-size cutoff, frame realization and local residual theorems. Use the exact quadratic-field frame for n = 12 and checked RUR identities, sign brackets and frame propagation for n = 10 and 13. Then apply the existing closing theorem over the canonical definitions. No Stage 1 timing or extrapolation certifies those obligations.

## 3. Stage 2 Non-Author Critiques (verbatim)

### 3.1 Partner A on Card-3

# R2 Stage 2 — Cross-Examination of Card-3 (critic: fable; Card-1 and Card-2 skipped as mine)

## Card-3

**1. Verdict:** KILL for the n = 13 leg as specified (lemmas "derived from actual replay dependencies") and for the n = 10 direct-replay leg against the RSS gate. The n = 12 leg stands. The checked "implication call" survives as a component, not as the node-count lever.

**2. Sharpest Checkable Attack:**

(a) Monotonicity makes replay-derived projection unable to remove a single split.
- The brief's FBBT is a fixed 5-sweep pass over all pairs at every node, and each update is isotone (narrower inputs give narrower outputs, outward rounding included).
- Take a lemma sliced from an interval leaf: hypothesis H = entry bounds on a support set S, proof = the sliced steps on pairs inside S ∪ anchors.
- Take any node ν (other root or other branch) whose entry box implies H. Free points are labelled in ascending cell order in every root, so the S-pairs occur in the same relative order in ν's own pass, interleaved with extra steps that only narrow further.
- By induction ν's pass is empty no later than the lemma's last step, so ν is already an interval leaf of the replayed tree (I am assuming the pass order is the fixed index order; the brief does not state it).
- Consequence: the card's flagship case, "eliminate both children of a split when its assumptions already hold at the parent", has zero instances for interval lemmas at entry bounds. If the assumptions held at the parent, there would be no split there.
- Two channels remain, and neither is "reuse": applying a lemma after ν's own pass (this is iterated FBBT, measured strength = the 7,135 of 33,660 roots that close in ≤ 6 rounds), and cases where the paper generator's Farkas search missed an existing certificate.

(b) Word floor with every interval and Farkas leaf made free (zero-cost bodies, zero-cost calls):
- split nodes: 1,224,564 × 25.5 = 31.2 M words;
- cone leaves: 77,345 × 67.6 = 5.23 M words. A cone test reads every point (each is either a candidate neighbour or excluded by its bounds), so it has no proper sub-configuration to project;
- floor = 36.4 M = 7.3× the 5.0 M tree budget. Passing needs ≥ 86 % of all nodes removed (1 − 1/7.3), which (a) says projection cannot supply.
- The card's own rule ("reject any design that still emits every original Farkas term", 5.29 M) has two twins it does not apply: the 5.23 M cone words and the 31.2 M split-node words.

(c) Hypothesis-width dilemma.
- A leaf's entry bounds are the product of ancestor narrowing that used non-support points.
- If H is stated in those narrowed bounds, every call site must first pay its own ancestor narrowing to make the implication true. That is the 31.2 M above.
- If H is stated in raw cell-and-cut bounds, the support grows to everything that fed the narrowing. The measured backward slice removes only 17 % of n = 13 words (115.8 → 96.55 M), so traced supports are near all 13 points and the lemma is root-specific. The card extracts "the bounds it used" (traced, not minimised).

(d) The cited opportunity is small.
- 7,135 roots are 21 % of nontrivial roots by count, but they are the ones that close with a slightly longer depth-0 pass, so they are probably light (inference, not measured).
- At the median tree size (345 words) they hold 7,135 × 345 = 2.5 M = 2.4 % of the 100.6 M tree words; even at the mean (2,989) they hold 21 %.
- The target needs 95 % removed (100.6 → ≤ 5.0 M).

(e) n = 10 direct replay (16,399,358 words) is 5.94× the n = 11 workload.
- Comparator time at the n = 11 rate: 245 min.
- Peak RSS from the n = 11 point (2.79 GiB at 2.76 M words): 16.6 GiB with zero intercept, 9.3 GiB with a 1.48 GiB intercept. Both exceed the 5.5 GiB gate, which is not n = 13-specific.
- The card prices this leg in words only.

**3. Cheapest Verification Check:**
- 0-budget: the two products in (b) come straight from the brief's table and already settle "fits 5.0 M" as NO for any tree that keeps the replayed split nodes and cone leaves.
- Minimal cost, emulator only: on the single heaviest n = 13 root (1,801,948 words, about 44.8 K nodes), extract the sliced lemma of every interval leaf and test every split node of that tree against all of them. Record three numbers:
  1. hits at entry bounds — my prediction is exactly 0; any hit refutes (a);
  2. hits at post-pass bounds — the card needs these to remove ≥ 86 % of splits;
  3. median support size — I predict ≥ 9 of 13 points; the card needs about ≤ 6.
- For (e): fit a two-point comparator-RSS slope from the n = 11 receipt and the n = 12 pilot (3.40 M words, predicted 3.1–3.4 GiB) before emitting any n = 10 data.

**4. Discriminator Re-Check:** It does not separate mechanism from rival.
- It is the full experiment (new search plus lemma extraction over the whole forest), not a single cheap test.
- It is confounded. A "new prefix and split search" that passes may pass because its refutations are stronger (iterated sweeps, re-optimised Farkas), not because they are shared. A third arm is needed: the same new search with every lemma call replaced by an inline proof. If the node count is unchanged, reuse contributed only leaf-local words.
- "Charge every implication check" has no unit. The brief prices words; containment and mask work are explicitly unpriced. The 5.0 M comparison is undefined until one implication check is timed in ms on leanchecker-paranoid.
- The side check on "3 cores (25 V4 images)" is arithmetically right (3 × 4 = 12 < 25) and should be run, but it tests the brief's bookkeeping, not this mechanism.

## Convergence Note
- **Merge, in milestone order:**
  1. Offline heaviest-root measurement (the gate below), then the 337 roots above p99, with projected n = 13 trees ≤ 3.8 M words.
  2. n = 12 exact replay as the kernel pilot (all three cards agree): 3,402,562 words, leanchecker-paranoid ≤ 0.62 ms/word, comparator ≤ 101 min, and the RSS slope that decides n = 10. Runs in parallel with step 1.
  3. Core-table root layer (Card-2), using Card-3's checked implication call as the same opcode (box inclusion keyed by occupied cell). Cores must come from strengthened refutations (iterated FBBT), since by attack (a) only those close nodes the paper pass leaves open. Gate: prefix walk ≤ 3 word-equivalents per node.
  4. n = 10 with lazy narrowing and terminal-first collapse (Card-1), ≤ 4.0 M words.
  5. n = 13 at ≤ 5.0 M words total.
- **Adopt from Card-3:** the "no design may emit every original Farkas term" rule, extended to the 5.23 M cone words and 31.2 M split-node words; and the reconciliation of "3 cores (25 V4 images)" before any closure is credited.
- **Drop:** n = 10 direct replay (245 min; 9.3–16.6 GiB projected), and replay-derived in-tree projection as a node-count lever. Keep in-tree subsumption only if the heaviest-root audit shows median support ≤ 6 points and post-pass hits on a large share of splits.
- **Single gating measurement:** regenerate the heaviest n = 13 root (1,801,948 words) offline with lazy narrowing, strengthened terminals and priced implication calls, logging support sizes and entry/post-pass hits.
  - Pass: ≤ 90 K words.
  - Fail: ≥ 360 K words. n = 13 is then infeasible under the current gates and needs a human reframe.
  - In between: run the 337-root projection before committing Lean effort to n = 13.

### 3.2 Partner B on Card-1 and Card-2

### Card-1

1. **Verdict:** SURVIVES (conditional on measuring joint savings on the surviving n = 13 forest with every hoisted witness valid on its destination box).
2. **Sharpest Checkable Attack:** The product of the two savings factors assumes that the nodes surviving collapse admit the same narrowing reduction as the sampled depth-0 interval roots. Collapse can preferentially remove exactly those easy interval leaves and replace them with expensive Farkas terminals. A witness valid after a child cut can also fail at the wider parent. Even the stated model gives (92.8/3.5 + 7.8)/9 ≈ 3.81 M, just above the 3.8 M target. The n = 11 split count cannot resolve the joint effect because its prefix layer changed the population reaching the subtrees.
3. **Cheapest Verification Check:** On a fixed post-core root sample, including the heavy tail, run collapse alone, deletion alone, and both together against the exact-replay baseline. Recheck every proposed hoist at the parent and replay both children. Count operand words, Farkas terms and delegations on the emitted programs. Weight the stratum means by their surviving root counts and report uncertainty against 3.8 M. The combined arm directly measures the interaction whose sign the estimate assumes.
4. **Discriminator Re-Check:** A ≤ 90 K result on the original 1,801,948-word root demonstrates a ≥ 20× reduction on that root if it survives root-core pruning and both runs begin with the same box. It cannot settle the forest budget. The heaviest root accounts for only 1.8% of the original 100.60 M nontrivial words, and a result between 90 K and 360 K satisfies neither forecast. Use the card's stratified test for the forest claim, with sampling weights and all strata retained.

### Card-2

1. **Verdict:** SURVIVES (conditional on checked infeasibility for each reused core and an inclusive n = 13 prefix cost within the root allocation).
2. **Sharpest Checkable Attack:** The proposed discriminator can pass while its budget fails. With 0.31 M word-equivalents charged for core proofs, the 1.2 M allowance leaves (1.20 M − 0.31 M)/431,539 ≈ 2.06 equivalents per prefix visit, including dispatch and mask work. At the advertised passing rate of 3, the total is 1.60 M. The n = 12 walk also omits the core-hit lookup and dispatch mix that the n = 13 checker will execute.
3. **Cheapest Verification Check:** Price the actual core bodies once and run a chunked n = 13 prefix-only checker, with real core IDs, V4 transport, mask operations and separately proved core references. Use the same kernel and calibration for both cost terms. Check the reuse rule independently: a partial interval/Farkas contradiction extends to any completion by restriction to its named slots. A cone move established on a partial placement can acquire a blocking neighbour upon completion, so a generic partial “box closed” result alone is insufficient. Verify a refutation for every referenced core.
4. **Discriminator Re-Check:** The n = 12 walk distinguishes the two claimed speed bands on that walk only. For the budget claim use the actual n = 13 weighted cost and the threshold above. Even the rival's 10 equivalents per visit gives about 4.63 M including core bodies, which would miss 1.2 M yet could still improve substantially on 15.19 M under comparable pricing.

### Convergence Note

Start with a sound root cover and chunked exact n = 12 replay. Use direct n = 10 replay as the baseline. In parallel project planning, reserve n = 13 prefix costs separately from surviving-tree costs.
The first measurement gating the proposed n = 13 root plan is its inclusive prefix-only kernel cost. Pass if core-proof cost plus the full prefix walk is ≤ 1.20 M matched n = 11 word-equivalents; above that, revise the allocation before committing to a subtree target. This gate tests the proposed budget, not feasibility of the project.
On the surviving roots, combine terminal-first regeneration, checked witness deletion and projected interval/Farkas lemmas. Compare the alternatives on identical inputs and count shared proofs once and every call. Drop the multiplicative savings forecast.
After the full compiler census, measure representative shard costs across the six kernels, complete the per-size algebra and closing theorems, and run the full comparator. Final acceptance uses the measured per-word, time and RSS gates and the stated axiom and declaration checks.

## 4. Lead Synthesis (Claude Code Opus 5.5 xhigh)

### 4.1 Lead independent note (frozen before reading any Stage-1 output)

Diagnosis in the note: words per replayed node (27–45) are not anomalous; the volume driver is the node count of the
paper trees times exact per-node FBBT replay. Expected levers, by prior: (1) Lean-cost-aware tree re-derivation,
(2) prefix-layer refutation of partial configurations, (3) whole-tree witness minimisation, (4) human gate relaxation.
Expected n = 13 total 15–40 M words. Both partners converged on (1) and (2) without seeing the note; neither proposed (4)
as the plan of record.

### 4.2 Lead first-hand checks (`[V]`, run during Stage 2, not shown to partners)

1. **Heavy tail.** Summing the M0 exact-replay chunk words per root (chunk files + sidecars): n = 13 tree words
   103,654,404; the 337 roots above p99 hold **54.34 M (52.4 %)**, top 100 35.3 %, top 1,000 67.4 %, top 10,000 90.8 %.
   n = 10: top 337 hold 71.7 %, top 100 50.7 %. n = 12: top 337 hold 31.9 % (trivial-root mass dominates).
2. **n = 11 paper tree vs n = 11 Lean replay.** The n = 11 paper certificate has 3,949 nontrivial roots carrying
   801,250 splits; splits per tree p50 3, p90 76, max 147,369 (the smallest 2,463 trees hold 3,682 splits, the largest
   2,463 hold 800,483). The n = 11 Lean replay executes ≈ 41.5–42.5 K split words in total, i.e. fewer than the single
   largest paper tree. So the kernel-checked n = 11 proof covered the same roots with far fewer splits than the paper
   tree, through prefix-layer refutation, smaller subtrees, or both (which one is `[U]`: the generator is not in the
   repository). This removes the "paper trees are near node-minimal" rival in its strong form.
3. **`.ndjson <= 185 MiB`** was a project pre-registered gate of the n = 11 Gate 1.5 debate (met at 181.17 MiB), not a
   known registry rule. Registry ceilings remain `[U]`.
4. **Nogood bookkeeping.** In `n13_nogood.json`, 3 of the 2,034 mod-V4 representatives and 25 of the 8,080 V4-closed
   masks are not refuted by the 6-round FBBT; the 25 masks are not all images of the 3 representatives (the sweep order
   is not V4-symmetric). The brief's wording "3 cores (25 V4 images)" was imprecise; Card-3's arithmetic objection is
   correct about the wording. Every one of the 1,100,322 killed cliques is covered by the final 8,080-mask table.
5. **Arithmetic re-checks.** Split-node floor 1,224,564 × 25.5 ≈ 31.2 M (M0: 31,198,439) and cone floor 5,224,871 words
   (Stage-2 attack on Card-3) are exact M0 figures. Card-2's per-visit allowance (1.20 M − 0.31 M) / 431,539 ≈ 2.06
   word-equivalents (Stage-2 attack on Card-2) is correct.

### 4.3 Verdicts

| Card | Author | Stage-2 verdict | Lead disposition |
| :-- | :-- | :-- | :-- |
| Card-1 (Lean-cost-aware tree regeneration: lazy witnesses + terminal-first collapse) | Fable | SURVIVES, conditional on measuring the joint effect on the surviving forest with every hoisted witness valid at its destination | **Adopted** as the n = 10 / n = 13 tree mechanism; the multiplicative forecast is dropped and replaced by measured arms |
| Card-2 (core table for the root layer, subsumption + V4 invariance) | Fable | SURVIVES, conditional on checked infeasibility per core and an inclusive prefix cost ≤ 1.2 M | **Adopted** for the n = 13 root layer and depth-0 closures, restricted to interval/Farkas infeasibility |
| Card-3 (direct replay n = 12/10; replay-derived projected lemmas for n = 13) | Astra | KILL for the n = 13 leg and the n = 10 direct-replay leg; n = 12 leg stands; checked implication call kept as a component | **n = 12 exact replay adopted** (unanimous); n = 10 direct replay dropped (245 min at the n = 11 rate); replay-derived in-tree projection dropped as a node-count lever pending the entry-bound hit count of G1 (predicted 0 by the monotonicity argument); the "no design may re-emit every original Farkas term" rule adopted and extended to cone words (5.23 M) and split-node words (31.2 M) |

### 4.4 Converged elements

1. The covering hypothesis need not follow the paper trees. For n = 10 and n = 13 a new generator re-derives the
   covering trees with a kernel-word objective; soundness of what it emits rests only on the already-proved leaf rules,
   the M0 independent emulator, root-box cover conservation and tamper tests (node-by-node differential against the
   reference no longer applies to re-derived trees).
2. n = 12 is replayed exactly with the M0 ISA (3,402,562 words) and serves as the first kernel measurement: the new
   ISA's per-word rate, comparator time and the comparator-RSS slope that the n = 10 / 13 budgets need.
3. Partial-configuration reuse (core table, subsumption opcode) is limited to interval/Farkas infeasibility; cone and
   local leaves are checked on complete labelled configurations only (a cone move valid on a partial placement can be
   blocked by a later point).
4. Budgets are stated per component and measured with all calls, shared bodies counted once, and prefix/mask work
   priced in matched kernel time.
5. The first gate is offline (generator + emulator, no Lean): the heaviest n = 13 root, then the heavy-tail stratum.

Execution owner: Fable 5.2 high (workers) — M0b offline regenerator and gates G1–G3 (W1, `gen_n10_12_13/`) and M1 n = 12 exact-replay kernel pilot (new worker, new Lean VM library + n = 12 shards); Lead integrates.
