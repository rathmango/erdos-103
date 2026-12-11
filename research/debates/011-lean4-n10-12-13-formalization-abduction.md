# Debate 011: Lean 4 Formalization Architecture for `n = 10, 12, 13` (Round 1)

- **Date (UTC):** 2026-12-11
- **Protocol:** `AGENTS.md` Rule 1 (blind two-stage cross-family abduction) + `abduction-protocol` Steps 0–4
- **Lead:** Claude Code Opus 5.5 `xhigh` (coordinator; did not author cards)
- **Partner A:** fresh Claude Code Fable 5.2 `high` Orca worker; **Partner B:** fresh Codex Astra 6.2 `high` Orca worker (both kept open only Stage 1 -> Stage 2, released after Round 1)
- **Pinned commit:** `b5a3672` (`research/n10-12-13-lean4`)
- **Stage 1 brief lint:** `abduction_tool.py lint-brief --domain math` -> `0 violations` (EXIT 0); Mode `SEARCH`
- **Stage 2 pool:** `abduction_tool.py pool` -> `POOL_CLEAN`, 4 cards, `seed = 36483004`, 0 redactions, no premise-overlap clusters
- **Unblinding key:** Card-1 = Astra, Card-2 = Fable, Card-3 = Fable, Card-4 = Astra
- **Contamination notes:** (1) both partners received a completion-command correction (task/dispatch ids only, zero content); (2) the Codex worker auto-loads repo `AGENTS.md`, whose only design-adjacent content is a neutral directory-naming example listing both a unified and a per-size layout. No Lead hypothesis, candidate list, or file path reached either partner in Stage 1.

---

## 1. Stage 1 Brief (verbatim)

# Round 1 — Stage 1 Blind Brief (Lean 4 formalization, Erdős #103 at n = 10, 12, 13)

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
- Certificate scale: 75,790 roots, 877,040 leaves (281,255 I / 128,574 C / 467,159 F / 52 L), 801,250 splits, depth 66.
- Encoding: a Nat-only stack VM with a 60-bit fixed-width instruction set (8 opcodes: contraction step with explicit witness integer k, split cut, delegate-to-subtree, empty check, Farkas term, Farkas finish, cone check, local-frame check). Coordinates shifted to Nat (offset 2U). Contraction steps carry their result witness so the kernel only checks k·k + m·m >= U^2-type inequalities (no square roots evaluated in-kernel).
- Instructions packed into 360/2880-bit Nat literals (hex-string macro expanding to nat_lit), grouped in a balanced code tree; each chunk is a separate theorem `BoxCovered root` proved by `rfl` on a Bool-valued replay function, with dependencies on other chunk theorems (inductive covering predicate). A 28-cell prefix tree (V8 tables, mirror/upper/count pruning) is stitched by a second inductive predicate. 2,759,420 nonzero 60-bit words; 83,623 packed literals; 5,811 kernel rfl units; 240 proof modules (≈230 generated shard files, ≈53 MB source).
- Hand-written soundness layer: ≈ 9 modules (VM definition 59 KB; two soundness modules 54 KB + 50 KB; grid data 19 KB; grid-to-real bridge 61 KB; Lemma 3.1 79 KB; core algebra 38 KB; global bridge 22 KB; multiplicity 23 KB). The real-side interface quantifies over P : Fin 11 → ℝ × ℝ with a structure bundling: anchors, separation >= s*, diameter <= U^2, a cone-optimality predicate, and a local-frames-refuted predicate.
- The n = 11 Lean Lemma 3.1 is stated in the strict form (configurations with squared min-distance strictly above U^2/z11 are refuted), with pure-integer frame centers and integer radii in grid units. The n = 11 Lean cone predicate is discharged by choosing a (diameter, diameter-pair-count) minimiser via compactness; h 11 = ⊤ is obtained by an explicit continuum family, not by uniqueness.
- Measured n = 11 costs on this host: cold parallel `lake build` of all 241 modules 5.48 min, RSS 1.48 GiB; official `lake comparator --paranoid` (6 kernels: lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron) 41.15 min, peak RSS 2.79 GiB; leanchecker-paranoid j=1 9.7–14.2 min; nanoda j=4 1.3–1.6 min.

## 2. Available Capabilities & Constraints
- Toolchain: Lean 4 v4.36.0, Lake, Mathlib v4.36.0 (pinned); the six-kernel comparator; `#print axioms`.
- Hard proof rules: 0 sorry; 0 native_decide (no `Lean.ofReduceBool`); axioms exactly {propext, Quot.sound, Classical.choice}; no custom axioms, `opaque`, `unsafe`, `partial`, `implemented_by`; final statements over the canonical definitions in §1.2 (fidelity checked against a pure-Mathlib Challenge restatement).
- Registry source conventions applied to the n = 11 entry: `module` headers; per-line <= 120 chars; per-file <= 10k lines.
- Freeze rules: zero edits to the published n = 11 library, the published n <= 8 library, both papers, the three bit-frozen certificates, and their seals. Reading any of them is permitted; no written rule forbids importing the frozen libraries as dependencies. New Lean work goes into new, dedicated libraries/directories on the current research branch (name and granularity undecided).
- Certificates may be re-encoded, compressed, re-derived, or augmented with extra witnesses by new generator code, provided every Lean-side fact is kernel-checked; the frozen JSON certificates and the two reference verifiers (stdlib Python; zero-dependency C++20 streaming) are available as data sources and differential-test oracles.
- Compute: one Apple M5 Pro host, 18 logical cores, 48 GiB RAM; Python 3 (stdlib, uv), clang/g++, GMP, OpenMP. No GPU in scope.
- Labor: parallel Lean-capable worker agents (each on an isolated git worktree when editing concurrently); a separate independent auditor for every milestone.
- Scope frozen by the human owner: no n >= 14 work; no GPU experiments.
- Final packaging: registry submission (Challenge + Solution, comparator --paranoid, axiom audit) and a Zenodo archive; whether one combined entry or several per-size entries is undecided. Official registry resource ceilings for large kernel workloads: [U].

## 3. Prior Kill / Failure Ledger (Premise Counts)
Tested and failed premise classes during the n = 11 Lean work (all [V], measured on this host class):
- In-kernel evaluation using Int arithmetic plus Nat.sqrt inside the replay function: hit maxRecDepth on the first call (1 attempt, NO-GO).
- Monolithic per-sample theorem containing ≈ 6,593 roots (8.7 % of n = 11): full run failed at 1,238 s / 33.5 GiB RSS (1 attempt, NO-GO as built). Splitting into per-theorem chunks of ≈ 100 leaves lowered single-thread peak RSS 6.7×–7.6× across 3 kernels.
- Legacy tree-verifier variant diverged from the Python oracle on 52 % of nodes (detected by differential replay; deleted).
- Equation-compiler `match` dispatch in hot VM paths: replaced by direct recursor (`Bool.rec`, structure `.rec`) dispatch, measured 3.8×–5.5× kernel speedup and 6.3× RSS drop on nanoda (1 remediation cycle).
- Flat word-stream encoding via Nat.rec: +217–248 s on leanchecker-paranoid j=1, +120–440 MiB on nanoda j=4, −0.34 MiB elsewhere (1 attempt, rejected).
- Pre-remediation resource gates (n = 11, 2.76M words): exported .ndjson 259–269 MiB vs a 185 MiB ceiling; comparator peak RSS 6.21–6.25 GiB vs a 5.5 GiB ceiling; nanoda j=4 RSS growing 0.71–2.06 KiB/word (3 FAILs, all closed after recursor dispatch + chunk restructuring).
- Per-theorem RSS on the comparator path measured as a linear law of 111–248 KiB per word (R² 0.95–1.00) in an 80-run sweep.
Untested / open remainder (no attempt so far on n = 10, 12, 13):
- Any Lean encoding of the n = 10, 12, 13 certificates (signed coordinates, full-orbit V4 canonicalization, n-point slots with n ∈ {10,12,13}, 4×9 grid, 2-sweep root pre-filter, rational-interval Lemma 3.1 with q_e ∈ {8,2,0}).
- Any Lean formalization of: the z0-maximization global synthesis; the non-strict (equality-forcing) Lemma 3.1; congruence uniqueness h(n) = 1; Q(√3) arithmetic; Krawczyk existence; RUR polynomial identities; Sturm/irreducibility for degree 18/22.
- Kernel wall-clock and RSS for 89,824 / 328,224 / 1,357,092 leaves under any encoding: not measured.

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

In each card, the Core Mechanism and 0-budget check may be multi-sentence where needed, but stay concrete: name the end-to-end formal architecture, the order of work across the three sizes, and measurable milestones with acceptance gates.

Open Question:

Given only the facts above, what end-to-end formalization architecture and milestone sequence would yield kernel-checked Lean 4 statements of D(n)^2 = z_n* and h(n) = 1 for n = 10, 12, 13 over the canonical definitions, within the stated proof rules and the single-host compute envelope, and what is the first measurement that would falsify it?

---

## 2. Stage 1 Slates (verbatim, author-labelled after unblinding)

### 2.1 Partner A (Fable 5.2 high) — became Card-3, Card-2

# R1 Stage 1 — Blind Abduction Cards (p1_fable)

Tags: [V] = stated in the brief; [D] = arithmetic derived from brief numbers only; [U] = unverified inference. No repository, file, web, or code access was used.

### CARD
- **Mode & Target:** SEARCH | End-to-end logical architecture: one size-generic theorem "kernel-checked cover certificate ⇒ `minDiam n ^ 2 = z_n*` ∧ `h n = 1`" in a new library, instantiated in the order n = 12 → 10 → 13.
- **Core Mechanism:** Every logically new ingredient (V4 root cover, cone/z0 synthesis, equality-forcing Lemma 3.1, congruence uniqueness) is size-independent, so it is proved once against an abstract certificate interface and each size contributes only data. Concretely: (a) a *semantic* box predicate `Resolved B` := "every grid-normalized configuration in B with all pair dist² ∈ [L_n, U²] that comes from a minimiser is either the (frame, sx, sy, π)-image of S_n* or yields a minimiser with strictly larger z0"; this predicate is invariant under V4 plus relabeling (x-mirror swaps the anchor labels 0↔1) at the real level, so symmetry is never replayed by the kernel, and each VM opcode is proved once to imply `Resolved`. (b) Global synthesis as one generic theorem: z0 ≤ n, so a z0-maximiser exists by finiteness alone (compactness is needed only for existence of a minimiser); maximiser → L leaf → max z0 = 0 → no minimiser can sit in a C box → every minimiser is congruent to S_n* → any pairwise non-congruent family has card ≤ 1, and S_n* gives card ≥ 1. (c) Exact algebra without fixed-point theorems: z_n* is obtained from one rational sign change of P_n (IVT) plus a rational interval bound P_n′ ≠ 0 on the bracket (uniqueness in the bracket); S_n* is *defined* by the RUR formulas at z_n* (n = 12: an a + b√3 carrier over ℚ×ℚ); each active-edge identity is a kernel-checked integer-polynomial identity `lhs_e = Q_e · P_n` with a generator-supplied quotient Q_e (multiply-and-compare, no in-kernel division); containment in the rational enclosures is interval Horner on the bracket. Krawczyk existence, Brouwer, Sturm (6 real roots) and irreducibility are thereby off the proof path of the two headline statements. (d) Lemma 3.1 is one abstract theorem over (k, edge list, q_e ∈ {8,2,0}, weights, enclosure, R_f) whose rational hypothesis `E_v + (R_f/W)·Σ q_e w_{v,e} < 1` is discharged by kernel computation; 6 + 5 + 6 = 17 frame instantiations. Milestones and gates: M0 static checks (below); M1 cost spike of the generic VM with no soundness proofs (n = 12 complete, 2 % stratified n = 13 sample, 1 % n = 11 calibration sample) on lean / leanchecker-paranoid / nanoda; M2 n = 12 full vertical slice (`minDiam 12 ^ 2 = 5 + 2·√3`, `h 12 = 1`, Challenge file, comparator --paranoid, axiom audit, independent audit) — gate: axioms exactly the three, comparator ≤ 10 min, RSS ≤ 3 GiB; M3 n = 10 (new work = P10 bracket + RUR identities + shards); M4 n = 13 (4×9 grid, U = 9·2^25, root pre-filter, shards); M5 packaging as three per-size Challenge/Solution entries over one shared core library.
- **Why It Survives the Default Neutralizer:** The default is "port the n = 11 stack three times". The n = 11 real interface is `Fin 11`-specific, its Lemma 3.1 is the strict form, and its multiplicity result is h = ⊤ by an explicit family [V], so no part of the uniqueness path exists to port and three ports mean three ≈ 400 KB hand-written rewrites [D: 59+54+50+19+61+79+38+22+23 KB]. A generic interface makes the hand-written cost ≈ 1× and the per-size cost data-only; n = 12 exercises every logical layer with the smallest data (0.994 MiB raw, 5 L leaves) and with exact Q(√3) algebra, so logic bugs surface before any degree-22/18 algebra or million-leaf shard exists. The quotient-witness RUR route removes the only blocks with no obvious Mathlib path (multivariate fixed-point existence; Sturm chains for degree 18/22), because the headline statements need only one root in a bracket and ring identities.
- **Premise Signature:** (proof-interface lever: size-generic semantic `Resolved` predicate + quotient-witness RUR algebra | logic and algebra layers for n ∈ {10, 12, 13}, headline statements only | design time, before any shard generation; first exercised end-to-end on n = 12)
- **Nearest Rival & Single Discriminator:** Rival: "size-specialized copies of the frozen n = 11 design are the only kernel-affordable route, because a size-generic VM (point count and tables as runtime data, packed-Nat state) loses the constant factors bought by the n = 11 remediations" || Re-encode a 1 % sample of the frozen n = 11 certificate under the new generic VM and measure per-word kernel time on leanchecker-paranoid j=1 against the frozen baseline of 0.21–0.31 ms/word [D: 9.7–14.2 min / 2,759,420 words]: mechanism predicts ≤ 1.5× baseline (≤ 0.46 ms/word) and per-theorem RSS ≤ 350 KiB/word; rival predicts > 2×.
- **Prior-Kill Separation:** No in-kernel `Int` arithmetic or `Nat.sqrt` (Nat-only shifted coordinates, witness-carried contraction, sign-split coefficient lists for the polynomial identities); no monolithic theorem (chunks ≈ 100 leaves each, stitched by an inductive predicate); recursor dispatch, no equation-compiler `match` in hot paths; balanced code tree, not a flat `Nat.rec` word stream; the differential oracle is a Python emulator of the *new Lean VM* cross-checked leaf-by-leaf against both reference verifiers, not a legacy tree verifier. [U]: whether the frozen n = 11 state layout is already packed-Nat, i.e. whether the generic layout is a new cost at all.
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% | Discriminator call: YES — generic VM stays within 1.5× of the n = 11 per-word kernel time, and the n = 12 slice closes with the three standard axioms only | 0-budget check: (1) bit-budget table for the 60-bit word at n = 13: U = 301,989,888 < 2^29, shifted coordinates < 2^30, U² ≈ 9.12·10^16 < 2^57, point index 4 bits, pair code 7 bits (78 pairs), opcode 3 bits — confirm the largest Farkas weight and cut in each certificate fit the remaining field; (2) certificate-metadata check that the RUR blocks for n = 10 and n = 13 carry every moving coordinate and all 18 / 25 active-edge identities as remainder 0 mod P_n (if n = 13 exactness lives only in the 7×7 Eisenstein system, item (c) fails for n = 13 and a Banach/Krawczyk formalization is back on the path), and record max coefficient bit-length of NX_i, NY_i, S; (3) conservation check leaves = roots + splits: 75,114 + 14,710 = 89,824; 61,726 + 266,498 = 328,224; 132,528 + 1,224,564 = 1,357,092 [D, all three hold], so implicit roots are exactly the depth-0 I leaves; (4) confirm the Challenge wording for n = 10, 13 is "`P_n.eval (minDiam n ^ 2) = 0` ∧ `minDiam n ^ 2 ∈ Icc a b` ∧ uniqueness of the root in `Icc a b`", which needs no irreducibility.

### CARD
- **Mode & Target:** SEARCH | Kernel cost of the root layer at n = 13 (4,534,920 cliques; 1,001,454 pre-filtered + 98,868 implicit depth-0 roots) and its effect on total replay size: a nogood-compiled prefix cover with prefix-decidable symmetry breaking.
- **Core Mechanism:** Depth-0 refutation removes 73,470 / 75,114 = 97.8 % (n = 12), 57,216 / 61,726 = 92.7 % (n = 10) and 1,100,322 / 1,133,982 = 97.0 % (n = 13) of the canonical cliques with no split [D]; kill rates that high from a weak 2- or 5-sweep filter indicate that infeasibility is carried by small cell subsets shared by many cliques. The generator therefore extracts minimal infeasible cell subsets ("nogoods": both anchors plus j free cells, j small) by deletion filtering, proves each one once as a (j+2)-point run of the same size-generic VM (a sub-configuration of an admissible configuration is admissible), and the kernel-checked prefix DFS over the 30-cell pool prunes a prefix by one `Nat.land` mask test against a referenced nogood. Full-orbit lexicographic-minimum canonicalization is not decidable on prefixes, so the DFS uses a prefix-decidable V4 breaker (free-point counts: upper rows ≥ lower rows, left columns ≥ right columns), and each surviving non-canonical clique c is discharged by semantic V4 transport from the canonical root's theorem, the kernel checking only `sort (g · c) = c_root`. Order of work: build and measure this on n = 13 first (it is the only size with the pre-filter and the 4×9 grid), then reuse unchanged on n = 12, where real tree work drops to 1,644 roots and 16,354 leaves [D: 89,824 − 73,470], and n = 10 (270,008 leaves [D]). Gate: root-layer cost ≤ 25 % of the n = 13 tree cost in words; total n = 13 ≤ 4.6 M words.
- **Why It Survives the Default Neutralizer:** The default replays the certificate as listed: one refutation trace per depth-0 root and one lexicographic-minimum check per clique. At the n = 11 average of 1.64 words per node [D: 2,759,420 / 1,678,290], 1,100,322 depth-0 refutations cost ≈ 1.8 M words and the kernel must also visit 4.53 M cliques, on top of ≈ 3.96 M words for the remaining 1,258,224 leaves at 3.15 words/leaf [D] — i.e. the n = 13 root layer alone is of the order of the whole n = 11 tree workload. Sharing is admissible because §2 permits re-derived and augmented witnesses provided every Lean-side fact is kernel-checked, and the frozen certificate is read, not modified.
- **Premise Signature:** (re-derived-witness lever: shared small-core nogoods + prefix-decidable symmetry breaker with semantic transport | root layer of n = 13, reused for n = 10, 12; kernel cost only | generator stage, measured before any soundness proof is written)
- **Nearest Rival & Single Discriminator:** Rival: "depth-0 kills are global (the FBBT chain runs through ≥ 6 free points), so nogoods do not share and the table is as long as the root list" || Deletion-filter core-size histogram plus greedy cover on a uniform 10,000-root sample of the 1,001,454 pre-filtered n = 13 roots (offline, minutes): mechanism predicts median core ≤ 4 free cells and ≤ 1,000 distinct nogoods covering ≥ 95 % of the sample, with the count saturating when the sample is doubled; rival predicts median ≥ 6 and a distinct-nogood count growing roughly linearly with sample size.
- **Prior-Kill Separation:** No monolithic unit (each nogood and each DFS segment is its own small theorem, ≤ ≈ 100 leaf-equivalents); Nat-only masks and recursor dispatch; DFS encoded as a balanced data tree, not a flat `Nat.rec` stream; lowers words per theorem and total words, the two variables of the measured 111–248 KiB/word law. [U]: whether the frozen n = 11 28-cell prefix tree (V8 tables, mirror/upper/count pruning) already contains an equivalent partial-prefix kill; the sub-configuration nogood and the transport to lexicographic-minimum roots are new relative to what the brief states.
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% | Discriminator call: YES — small cores and a saturating nogood table; projected n = 13 total ≤ 4.6 M words (≤ 1.7× n = 11), comparator --paranoid ≤ 90 min, peak RSS ≤ 5.5 GiB | 0-budget check: (1) orbit conservation: 4 · 1,133,982 − 4,534,920 = 1,008 must equal Σ(4 − |orbit|) over cliques with non-trivial stabilizer (likewise 728 for n = 12 and 658 for n = 10) [D]; (2) finite-case check in Python before any Lean: every pool clique satisfying the count rule either contains a nogood or maps under some g ∈ V4 to a listed root; (3) metadata lookup of the final n = 11 exported .ndjson size, multiplied by the projected word ratio, against the 185 MiB figure used as the n = 11 gate.

## Supporting notes
1. First falsifying measurement, in execution order: (i) the 10,000-root core-size histogram (Card 2, offline, no Lean); (ii) the n = 11 calibration ratio of the generic VM (Card 1, M1). If (i) fails, n = 13 is still reachable but at ≈ 5.8 M words [D: 3.96 M + 1.8 M] plus 4.53 M clique visits; if (ii) fails, drop size-genericity in the VM only and keep it in the real-side layer.
2. Scale projection at the n = 11 ratio of 3.146 words/leaf [D]: n = 12 ≈ 0.28 M, n = 10 ≈ 1.03 M, n = 13 ≈ 4.27 M words; sum ≈ 5.6 M ≈ 2.0× n = 11, i.e. comparator ≈ 85 min and cold build ≈ 11 min if linear. Linearity in words is [U]; n = 13 has 78 pairs versus 55, which may raise words per I/F leaf.
3. Peak RSS should stay chunk-bound (≈ 2.8 GiB class) if the per-theorem chunk size is held, since the measured law is per theorem; wider n = 13 state (11 free points) may raise KiB/word by 1.2–1.4× [U].
4. The time and size gates quoted (10 min, 90 min, 5.5 GiB, 185 MiB) are proposals anchored on n = 11 figures; official registry ceilings are [U] and need an owner decision before M5.
5. z0 is the right potential and should not be swapped for the n = 11 (diameter, diameter-pair-count) minimiser: the argument needs a potential whose value at S_n* is the trivial extreme (z0 = 0) while cone moves push it the other way. A diameter-pair count does not give the second-stage contradiction.
6. z0(S_n*) = 0 needs only one active edge per vertex plus the exact edge identities; the min-degree 4/3/3 facts, symmetry groups, #K3 counts, 6-real-roots and irreducibility claims are outside the headline statements and should be optional addenda.
7. Lean traps to budget for: truncated Nat subtraction with signed y (shift by U or 7U/8 before any difference); ℓ∞ radius R_f is not rotation-invariant, so each frame needs its own weight check (17 cheap rational checks); the cone lemma needs an ε-smallness argument over finitely many strict inequalities and the case split "unique diameter pair ⇒ diameter drops ⇒ contradiction".
8. Congruence in §1.2 uses the full isometry group, so the chiral n = 10 set and its mirror image are one class; L-leaf sign flips map to reflections with no extra case.
9. Generator contract: contraction steps are a backward slice ending in the emptiness or leaf test, not a replay of the 5-sweep; the split rule "cut strictly inside the contracted interval" is not needed for soundness (closed halves cover for any cut in range).
10. The 41 L leaves (5 + 13 + 23) can be individual hand-stitched theorems outside the hot VM path.
11. Work streams that can run on separate worktrees after M1: real-side generic layer; generator + shards; algebra blocks (Q(√3), P10, P13).
12. [U] items that a Stage 2 reading should settle: n = 13 RUR coverage of all 25 edges; n = 11 state layout; whether minimiser existence in the frozen libraries is stated for general n and is importable.

### 2.2 Partner B (Astra 6.2 high) — became Card-1, Card-4

### CARD
- **Mode & Target:** SEARCH | One equality-case theorem giving both canonical conclusions for each size.
- **Core Mechanism:** Maximize the minimum squared pair distance on the compact space of diameter-one anchored tuples with all pair distances at most one, then maximize the integer rattler count among optimizers. Make the certificate return a disjunction for each optimizer: another optimizer with strictly larger count, or equality to a labelled candidate frame after an explicitly recorded reflection and permutation.
- **Why It Survives the Default Neutralizer:** A candidate with minimum squared distance 1/z gives the weak inequality needed for local rigidity, even at equality. The count takes values in 0..n, so its maximum needs no continuity proof. A maximum-count optimizer must equal a frame and therefore has count zero. The improvement branch is then impossible for every optimizer. Scaling back fixes the common diameter and turns the normalized frame identification into full planar congruence.
- **Premise Signature:** (attained normalized optimum and finite integer rank | minimum diameter and singleton congruence class | after semantic certificate coverage)
- **Nearest Rival & Single Discriminator:** Strict local exclusion suffices for the value but leaves multiplicity open || instantiate the local interface at the exact candidate, where the two minimum squared distances coincide: the required conclusion identifies every free coordinate and does not discharge the case by contradiction.
- **Prior-Kill Separation:** The n=11 strict local theorem and continuum construction in §1.7 have different conclusions. This mechanism uses a weak local bound and finite rank; its Lean implementation is [U].
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% | Discriminator call: YES, equality is retained through the local inequality | 0-budget check: set t to the maximum absolute free-coordinate displacement; for t>0 choose the signed coordinate attaining it. Check on paper that the corresponding row yields t ≤ (E_v + (R_f/W)Σ q_e w_e)t, with no division by a distance slack. Failure to derive this at zero slack falsifies the proposed local interface before tree generation.

### CARD
- **Mode & Target:** SEARCH | A shared certificate checker with independently buildable size instances, in order 12, 10, 13.
- **Core Mechanism:** Separate candidate realization and equality-case rigidity from tree replay by passing each numbered frame's exact-edge, enclosure and signed-row theorems to a common real soundness theorem. Compile a prefix cover and delegated tree fragments into bounded, balanced Nat-literal chunks with witnessed contractions; each accepted chunk proves coverage of its input box, and each prefix theorem covers every admissible continuation of its prefix.
- **Why It Survives the Default Neutralizer:** The generator can choose the clique representative, split the proof and propose integer rounding witnesses, but Lean must establish coverage for each choice. In particular every omitted root needs a proof of incompatibility, symmetry transport to a covered representative, or witnessed contraction to empty. Counts alone cannot detect a missing orbit replaced by a duplicate.
- **Premise Signature:** (proof-carrying prefix and box partitions | all three finite covers, including 4×9 | before full shard generation)
- **Nearest Rival & Single Discriminator:** A uniform bound on leaves per theorem controls kernel cost || replay two fragments with comparable leaf counts but very different numbers of contraction and Farkas words; predict that the word-heavy fragment has higher single-theorem peak RSS, motivating a word budget including long unary paths.
- **Prior-Kill Separation:** Balanced chunks, explicit contraction witnesses and direct recursors follow the measured n=11 remediation. No flat Nat.rec stream, in-kernel square root or multi-thousand-root proof is required. Cost transfer to larger fields and the 30-cell cover is [U].
- **Accountable Prediction & Cheapest 0-Budget Check:** Pass band: >20% | Discriminator call: YES, size by words and measure peak RSS | 0-budget check: make an operand-width table at U=9·2^25 including signed shifts, endpoint differences, actual encoded witness bounds and slot indices up to 12. Check encode/decode ranges before reusing a 60-bit layout; use extra Nat literals for wide operands. The first host measurement is single-job six-kernel replay of a word-heavy n=13 fragment and a 2-sweep prefix fragment before bulk generation. If either cannot verify within 48 GiB even when split at individual operations, reject this replay design for the host.

Milestones and acceptance gates

1. Prove the common implication parametrically over realizations, rows and a cover theorem as explicit hypotheses. Show that a positive normalized optimum excludes coincident labels; pinning a diameter pair and rescaling in both directions must recover the canonical finset minimum. For h, the witness singleton attains one and pairwise non-congruence bounds every competing finset by one.
2. Close n=12 first. Realize the six frames in Q(√3), prove their exact active edges, strict inactive bounds, positive separation and row residuals, then verify grid coverage and all four leaf rules. Exercise equality on an actual L leaf and optimizer improvement on an actual C leaf before generating the full tree. Accept only the two closed headline theorems over the canonical definitions.
3. For n=10 and then n=13, isolate the specified root by endpoint signs and a derivative interval excluding zero, subdividing or using an exact Sturm count if necessary. Check nonzero denominators, positive radicand, all active identities by polynomial remainders, all inactive bounds, and frame enclosures for the chosen real RUR realization. An explicit RUR point already supplies existence; use a Krawczyk block if needed to identify an enclosure or frame. The acceptance condition is the same frame theorem consumed at n=12. Irreducibility is unnecessary for uniqueness inside a proved isolating interval.
4. For the n=13 prefix cover, account semantically for every 2-sweep rejection before 5-sweep replay. Use 1,133,982 = 1,001,454 + 132,528 as a generator cross-check. Compare decoded leaf decisions with the reference verifier, including closed split boundaries, implicit interval roots and symmetry images. Require actual kernel proofs for every delegated input.
5. Record per-fragment word count, wall time and peak RSS; choose job count from measured concurrent RSS. At each closed size require lake build, the permitted-axiom and prohibited-construct audits, independent statement review, then six-kernel paranoid comparison at the release gate. Registry resource acceptance is [U] until its ceilings are known.

---

## 3. Stage 2 Non-Author Critiques (verbatim)

### 3.1 Partner A on Card-1 & Card-4

# R1 Stage 2 — Cross-Examination (p2_fable)

Scope: Card-1 and Card-4 only. Card-2 and Card-3 are skipped (not evaluated, not defended). Tags: [V] = brief; [D] = derived from brief numbers or worked on paper here; [U] = unverified. No repository, file, web, or code access was used.

## Card-1

1. **Verdict:** SURVIVES (conditional on (i) the rank being maximised over a re-anchoring-invariant space rather than over anchored tuples, and (ii) the cone-leaf candidate-neighbour rule being sound for an optimizer whose minimum distance is bounded only from below). It is a correct synthesis component, not an end-to-end architecture: it names no encoding, no size order, no kernel-cost gate.

2. **Sharpest Checkable Attack:** Two precise gaps in the stated disjunction "another optimizer with strictly larger count, or equality to a frame".
   - (a) *The optimisation space is not closed under the improvement move.* The space is "diameter-one **anchored** tuples". The cone move displaces anchor p_a strictly toward all of its diameter neighbours, and the other anchor is one of them, so |p0 p1| drops below 1 and the moved tuple leaves the space. "Another optimizer" exists only after re-anchoring on a *different* diameter pair by a rigid motion plus relabeling, which requires the count to be defined invariantly under isometry and relabeling. If p0p1 was the only diameter pair there is no second optimizer at all: the diameter drops, rescaling gives a strictly larger minimum distance, and the case closes by contradiction with optimality. The card's two-branch disjunction therefore needs a third branch, and its sentence "the count takes values in 0..n, so its maximum needs no continuity proof" is true only once the count is a function on the invariant space.
   - (b) *Circular threshold risk in the improvement branch.* In the max-min formulation an optimizer has squared minimum distance m ≥ 1/z*, but its unit neighbours are the pairs at distance exactly m, and m has no a priori upper bound until the theorem is proved. The C-leaf sign test runs over "candidate unit/diameter neighbours" [V]. It is sound for every optimizer in the box only if the candidate-unit set contains every j whose box permits dist²(a, j) = m for *any* admissible m; excluding j needs an upper bound on m. A box-derived bound (m ≤ min over pairs of the box-maximum squared distance) is non-circular; a bound derived from z* is circular in the first stage, where the maximum-count optimizer is not yet known to equal a frame. The card's interface is silent on which bound the certificate uses [U].

3. **Cheapest Verification Check:** (a) Paper check, four lines: apply the cone move to an optimizer with exactly one diameter pair and with two diameter pairs, and write which branch of the disjunction each lands in; the card passes only if the statement is over finsets (or tuples modulo re-anchoring) with a third contradiction branch. (b) One read of the C-leaf rule in the reference verifier (or the paper's cone lemma): record the exact inequality that defines "candidate unit neighbour". Pass if it is a function of the box and [L_n, U²] alone; fail (re-order the synthesis) if it uses a z*-specific upper cutoff.

4. **Discriminator Re-Check:** Does not separate. I ran the card's 0-budget derivation on paper [D]: with δ = q − q_f*, t = ‖δ‖∞, a unit edge with no anchor gives 2 d*·Δδ ≥ −|Δδ|² ≥ −8t², one anchor gives ≥ −2t², a diameter edge gives 2 d*·Δδ ≤ −|Δδ|² ≤ 0, so the weighted row for the signed coordinate attaining t yields t ≤ (E_v + (t/W) Σ q_e w_{v,e}) t ≤ (E_v + (R_f/W) Σ q_e w_{v,e}) t with no division by a slack; the multipliers 8 / 2 / 0 match §1.6. The check passes, and it could not have failed, because §1.6 already states the lemma in the equality-forcing form [V]. Mechanism and rival agree on every observable ("strict form leaves multiplicity open" is not disputed by anyone). The discriminator confirms a statement form; it does not test the mechanism against a live alternative. A separating check would be item 3(b), where a box-only rule and a z*-dependent rule predict opposite outcomes for the validity of the improvement branch.

## Card-4

1. **Verdict:** SURVIVES (conditional on (i) replacing the 48 GiB rejection criterion with gates on the dimensions that actually bind, (ii) adding a sharing mechanism for the n = 13 root layer, and (iii) fixing the improvement order used by the C-leaf semantics before the common soundness theorem is stated).

2. **Sharpest Checkable Attack:**
   - (a) *The stated falsifier cannot fire.* "If either cannot verify within 48 GiB even when split at individual operations, reject." Under the measured per-theorem law of 111–248 KiB per word [V], a theorem holding one operation costs well under 1 MiB above baseline, and the whole n = 11 comparator run peaked at 2.79 GiB [V]. The gate that actually failed at n = 11 was 5.5 GiB RSS and 185 MiB export [V], 8.7× tighter than 48 GiB [D]. Splitting at individual operations also creates millions of declarations (n = 13 is ≈ 4 M words at the n = 11 ratio [D]), which moves the cost into export size and wall time, the two dimensions the card leaves ungated. The card's first host measurement therefore has no pass/fail threshold in any binding dimension: no ms/word bound against the n = 11 baseline (0.21–0.31 ms/word on leanchecker-paranoid j=1 [D]), no export bound.
   - (b) *The root-layer commitment is unpriced and likely dominant.* The card requires, for every omitted root, "a proof of incompatibility, symmetry transport to a covered representative, or witnessed contraction to empty". At n = 13 that is 4,534,920 − 1,133,982 = 3,400,938 symmetry transports plus 1,001,454 + 98,868 = 1,100,322 depth-0 contractions to empty [D]. The card's "each prefix theorem covers every admissible continuation of its prefix" does not absorb the transports, because lexicographic-minimum over the four sorted images is a property of the full clique and is not decidable on a prefix. At ≥ 1 word-equivalent per object this is ≥ 4.5 M units, more than the ≈ 3.96 M words projected for the remaining 1,258,224 tree leaves [D], i.e. the n = 13 workload more than doubles with no lever stated.
   - (c) *Milestone 1 cannot be stated as written.* The common implication is parametrised over "realizations, rows and a cover theorem", and h = 1 is closed by "pairwise non-congruence bounds every competing finset by one". That presupposes every minimiser is congruent to the candidate, which depends on the order used in the C branch ("optimizer improvement", left unspecified). With the order available in the frozen n = 11 work (minimise diameter-pair count [V]), a C move gives a strictly smaller count, which contradicts only the count-minimiser; an arbitrary optimizer with a larger count sitting in a C box is not excluded, so uniqueness does not follow [D]. Only an order whose extreme value at the candidate is the trivial bound (rattler count 0, pushed upward by C moves) closes the second stage.

3. **Cheapest Verification Check:** (a) Arithmetic only: (words per single-operation theorem) × 248 KiB versus 48 GiB, and declarations × per-declaration export overhead from the n = 11 final receipt versus 185 MiB. (b) Arithmetic from the receipts as above, then one offline run on 1,000 sampled n = 13 cliques counting kernel-visible objects (transports, depth-0 traces) per canonical root under the card's own rule. (c) Paper check, five lines: write the second-stage argument ("every optimizer reaches an L leaf") once with a minimised diameter-pair count and once with a maximised rattler count; only one of them closes.

4. **Discriminator Re-Check:** Does not separate, because the outcome is already in the ledger. "Word-heavy fragment has higher single-theorem peak RSS" is the 80-run linear law in words (R² 0.95–1.00) of §3 [V]; the rival "leaves per theorem controls cost" was retired by that measurement. Both outcomes also lead to the same action (budget by words), and neither outcome bears on whether a *shared* checker is affordable relative to size-specific copies, nor on the 30-cell cover, which the card itself marks [U]. A separating measurement would be per-word kernel time of the shared checker on a re-encoded n = 11 sample against the frozen n = 11 rate, or the root-layer unit count in 3(b).

## Convergence Note

1. Skeleton: Card-3's size-generic semantic box predicate and one global theorem, stated the way Card-4's milestone 1 phrases it — realizations, signed rows and the cover theorem as explicit hypotheses — so the real-side proof, the algebra blocks and the shard generator can proceed in parallel.
2. Synthesis: Card-1's formulation (compact normalised max-min problem, finite rattler rank, weak local bound), amended to maximise over finsets or re-anchoring classes with the third "diameter drops" branch.
3. Algebra: root isolation by endpoint signs plus a derivative interval (Cards 3 and 4 agree); exact active edges by RUR identities, with quotient witnesses in place of in-kernel remainders; Q(√3) for n = 12.
4. Root layer: Card-2's shared nogoods and prefix-decidable symmetry breaker, under Card-4's rule that every omitted root carries a kernel proof.
5. Hygiene from Card-4 worth keeping: operand-width table at U = 9·2^25, word budgets per theorem including long unary paths, differential comparison including closed split boundaries, implicit roots and symmetry images.
6. Order: logic and soundness closed on n = 12 first, then n = 10, then n = 13; the n = 13 root-layer and per-word cost measurements run at the start, in parallel with the n = 12 logic, because they decide the encoding.
7. Drop: Card-4's 48 GiB rejection criterion and its leaves-versus-words discriminator (already settled in §3); Krawczyk and Sturm fallbacks from the headline path; Card-1's discriminator as a gate (keep it as a paper lemma).
8. Before any measurement, two zero-cost reads settle open premises for all four cards: the exact C-leaf candidate-neighbour rule, and whether the n = 13 RUR block carries all 25 active-edge identities.
9. First measurement: on a uniform 10,000-root sample of the n = 13 pre-filtered roots, the minimal-core size histogram and distinct-nogood count, converted into a projected n = 13 total word count. The merged plan is falsified in its current form if the projection exceeds ≈ 2× the n = 11 word count (≈ 5.5 M words) with no saturation of the nogood table; the per-word kernel-time calibration on a re-encoded n = 11 sample is the second measurement.

### 3.2 Partner B on Card-2 & Card-3

### Card-2

1. **Verdict:** SURVIVES (conditional on sound prefix pruning and net savings on previously unseen roots).
2. **Sharpest Checkable Attack:** A complete clique can be reflected to satisfy both count inequalities, but either inequality can fail on a prefix of that very clique. For example, one lower-row cell followed by two upper-row cells reverses the vertical imbalance. Pruning on the current sign could therefore discard an admissible completion. Separately, the observed rejection fraction gives no bound on the number of distinct infeasible subsets, their sizes, or how early their last cell occurs in DFS order. Even a shared four-cell subset can first become available at the last level.
3. **Cheapest Verification Check:** Permit imbalance pruning only when even the most favorable remaining slots and eligible cells cannot repair it. Exhaustively compare the resulting DFS with unpruned enumeration at n=13, checking that every feasible candidate orbit retains a representative or has an independently replayable refutation. For cost, freeze the learned nogood table and evaluate it on disjoint canonical roots; record the first prunable prefix depth and count actual DFS nodes and encoded words saved after charging for table proofs and lookups.
4. **Discriminator Re-Check:** The proposed histogram and saturation test measure reuse in the sampled pre-filter rejects. Deletion filtering yields inclusion-minimal cores for a given deletion order and replay procedure; finding a six-cell core does not exclude a different four-cell one. A 95% hit rate also leaves prefix depth and proof overhead undetermined. The discriminator tests the proposed generator's output, but cannot establish the 4.6 M-word or comparator target.

### Card-3

1. **Verdict:** SURVIVES (conditional on a scale-recovery lemma and verified enclosures for the exact RUR realizations).
2. **Sharpest Checkable Attack:** Equality to the labelled frame in diameter-normalized coordinates determines a similarity class. The original diameter has been divided out. Every dilation of the candidate by a factor greater than one is still separated and gives the same normalized frame, so this equality alone cannot justify the claimed planar isometry. For a canonical minimiser one must recover the scale. In addition, interval Horner evaluation at the supplied z-bracket has no stated guarantee of sufficient precision for a coordinate box of radius at most 10⁻³⁵.
3. **Cheapest Verification Check:** Write d for the minimiser's diameter. One active shortest edge in the identified normalized frame has length 1/√z. Original separation gives d/√z ≥ 1, and candidate attainment and minimality give d ≤ √z. These two inequalities recover d = √z before transporting the isometry. For the algebra gate, interval-evaluate every cleared-denominator coordinate formula, including the chosen square-root sign, against its actual enclosure; refine the isolating bracket if precision is insufficient.
4. **Discriminator Re-Check:** A generic 1% sample compared with a full-build average confounds VM overhead with instruction mix, fixed import costs and chunk size. Run the same selected n=11 fragments through both checkers with matched chunk boundaries and kernel settings; report time per common semantic operation as well as word counts. A slowdown on that paired test challenges the hot-path encoding but leaves the size-generic semantic theorem available.

### Convergence Note

Merge the optimizer rank argument with the semantic box disjunction, explicit scale recovery, exact candidate realization, and word-bounded replay. Require proof of each symmetry transport and omitted root. Retain shared nogoods as an optional encoding with direct contraction witnesses as fallback.
First close the equality-case and normalization interfaces on n=12, then the complete n=12 theorem pair, followed by n=10 and n=13. Gate the latter two on root isolation, cleared-denominator edge identities and actual frame containment. Drop the assumption that the depth-zero kill rate alone warrants mandatory nogood compilation.
First measurement: on one fixed word-heavy n=13 fragment with both contraction and Farkas steps, compare the generic checker with its size-specialized version on identical witnesses and chunk boundaries under leanchecker-paranoid, j=1. Record elapsed replay time per common semantic operation after import. A generic/specialized ratio above 2 falsifies the proposed cheap generic hot path on that fragment and directs specialization before bulk generation.

---

## 4. Lead Synthesis (after unblinding) and Lead 0-Budget Counter-Checks

### 4.1 Card verdicts (both non-author critiques + Lead checks)
| Card | Author | Non-author verdict | Lead disposition |
| :--- | :--- | :--- | :--- |
| Card-1 (z0-rank synthesis, equality-case local interface) | Astra | SURVIVES, conditional on (i) rank defined on an isometry/relabel-invariant space with a third "unique diameter pair -> diameter drops -> contradiction" branch, (ii) box-only cone candidate rule | **ACCEPT (amended).** Condition (ii) settled `[V]` by Lead read of the reference verifier: `S_max(B) = min_{i<j} reach(B_i,B_j)^2`, candidate-unit `gap(p_a,B_j)^2 <= S_max(B)`, candidate-diam `reach(p_a,B_j)^2 >= U^2` — box-only, non-circular. Condition (i) adopted as a required Lean case. |
| Card-2 (nogood-compiled root layer, prefix-decidable V4 breaker) | Fable | SURVIVES, conditional on prefix pruning that only fires when irreparable + net savings measured on unseen roots | **ACCEPT AS OPTIONAL OPTIMIZATION**, gated by M0 root-layer measurement. Prefix symmetry pruning only when no completion can repair it; full-clique canonicity check retained. |
| Card-3 (size-generic semantic `Resolved` interface; RUR quotient-witness algebra; 12 -> 10 -> 13) | Fable | SURVIVES, conditional on explicit scale-recovery lemma + verified RUR enclosures at sufficient precision | **ACCEPT (backbone).** RUR coverage settled `[V]` by Lead read: n=10 RUR carries all 10 points and all 18 active edges, n=13 all 13 points and all 25 active edges (identity checked per active edge mod `P_n`); coefficients <= 43 bits, denominators <= 16 bits, degree <= 21; `z_tight` bracket width ~1e-61 and the reference verifier already passes RUR-in-`Q_0*` containment at that bracket. Scale recovery adopted (Lemma 3.1(a) conclusion `u* = u_n*` must be part of the Lean statement). |
| Card-4 (shared checker, proof-carrying prefix cover, operand-width table, order 12 -> 10 -> 13) | Astra | SURVIVES, conditional on binding gates (not 48 GiB), a root-layer sharing lever, and a fixed C-leaf improvement order | **ACCEPT (hygiene + milestone skeleton).** 48 GiB criterion and leaves-vs-words discriminator dropped (already settled by the 80-run per-word law). Operand-width check run by Lead `[V]`: max Farkas weight 27 bits (all sizes), max cone `|h|` 20 bits, max `|cut|` 25 / 25 / 29 bits (n=12/10/13) -> the n=11 27-bit cut / 26-bit contraction fields cannot hold n=13 shifted coordinates; a widened layout is required. |

### 4.2 Converged design (both Convergence Notes agree on every item below)
1. One size-generic real-side core + per-size data instances (12 -> 10 -> 13).
2. z0-maximisation synthesis on an invariant space (Card-1 amended), equality-forcing Lemma 3.1 with scale recovery, box-only cone rule.
3. Exact algebra without fixed-point theorems: n=12 in Q(sqrt3); n=10/13 via explicit RUR realization, root isolation by endpoint sign change + `P_n' != 0` on the stated bracket, active-edge identities by integer quotient witnesses; Krawczyk boxes used only as rational enclosure data; Sturm, Brouwer/Krawczyk existence, and irreducibility off the headline path.
4. Witness-carrying Nat-only replay VM with recursor dispatch, balanced code trees, word-budgeted chunks, widened operand layout; generic hot path unless a paired generic-vs-specialized measurement exceeds 2x.
5. Root layer: kernel-checked prefix DFS reproducing the exact certificate root boxes (n=13: per-depth witnessed 2-sweep), sound pruning only; nogood sharing optional and measurement-gated.
6. First measurements, run in parallel with the generic logic layer: n=13 root-layer DFS node/word projection; per-word kernel cost of the new VM (paired generic vs specialized on one word-heavy n=13 fragment + n=11 calibration).

### 4.3 Dropped
- Card-4's 48 GiB rejection criterion and leaves-per-theorem discriminator.
- Card-1's discriminator as a gate (kept as a paper lemma).
- Krawczyk / Sturm / irreducibility on the headline proof path.
- Mandatory nogood compilation justified only by depth-0 kill rates.

**Execution owner: Fable 5.2 high (workers) — M0 generator/emulator/measurements and M2 generic real-side Lean core, in isolated child worktrees.**
