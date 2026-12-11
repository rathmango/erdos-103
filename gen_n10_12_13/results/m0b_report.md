# M0b report — regenerated covering trees and the n = 13 core table (Decision 018)

Status tag: `[L-PROBE]` (offline generator and measurements; no Lean in this milestone).
Branch `rathmango/m0b-regen`. Machine-readable copy of every number below:
`gen_n10_12_13/results/m0b_summary.json` (written by `m0b_summary.py` from the per-run
result files). Host: Apple M5 Pro, 18 cores; Python 3.14.6 (stdlib scripts), `uv 0.12.7`
with Python 3.13, `highspy==1.11.0`, `numpy==2.3.3` (search oracle only).

## 0. Verdicts against the pre-registered gates

| gate | threshold | measured | verdict |
| :-- | :-- | :-- | :-- |
| **G1** heaviest n = 13 root (122824, 1,801,948 exact words), arm "both", emulator-accepted | pass ≤ 90,000; stop ≥ 360,000 | **63,690 words** (3.5 % of exact) | **PASS** |
| **G2** n = 13 stratified projection, tree words | GO ≤ 3.8 M; 3.8 – 6.8 M GO only with core/in-tree reuse; > 6.8 M reframe | under the core table: **3,120,011** (95 % interval 2,931,926 – 3,308,095). Without it (M0 root boxes): 4,137,578 (3,940,058 – 4,335,098) | **GO with the core table**; the same trees without core reuse fall in the middle band |
| G2 check: full n = 13 regeneration under the core table (census, not required) | — | **3,095,170 tree words**, 24,992 roots, emulator ACCEPT with full cover | inside the projected interval |
| **G2** n = 10 in full (all 61,726 roots), emulator ACCEPT with full cover | total ≤ 4.0 M words | **1,171,780 words** (7.1 % of the 16,399,358 exact words) | **PASS** |
| **G3** n = 13 core table, inclusive word-equivalents | ≤ 1.2 M (visit price from M1) | 363,366 data words + 423,027 prefix visits | passes iff a prefix visit costs ≤ 1.98 word-equivalents (Lead to price) |

Complete n = 13 program in the core design: 3,095,170 tree words + 363,366 root-layer data
words = **3,458,536 words** (exact replay: 115,795,393), plus 423,027 prefix visits. Against
the 5.0 M budget of Decision 018 this leaves room for a visit price up to 3.64
word-equivalents.

None of the three "no design may re-emit" items of Decision 018 is re-emitted: the full
n = 13 program has 411,235 Farkas-term words (original 5.29 M), 4,159 cone words (5.23 M)
and 72,761 split words (original split-node words 31.2 M).

## 1. What was built

| file | role |
| :-- | :-- |
| `regen_core.py` | exact engine (stdlib, integers only): FBBT with step recording, sequential step replay with recomputed largest witnesses, exact Farkas / cone / local tests, tree evaluation, lazy narrowing (`lazy_delete`), emission to ISA words, chunking |
| `regen_search.py` | search oracle (numpy + HiGHS): Farkas LP over secant/tangent rows, cone search, split choice, subtree portfolio, leaf optimisation, terminal repair, Farkas-term sparsification. Every proposal is exact-checked before it enters a tree |
| `regen.py` | driver for the four arms (`exact`, `collapse`, `delete`, `both`), inputs `m0` / `core`, parallel over roots, writes a build directory for `emulate.py` |
| `coretable.py` | n = 13 core table: cores, refutation bodies, `CTRL/CORE` word stream, surviving roots |
| `ISA.md` | updated **first**: `root_sweep = 2` (6.5), `CTRL/CORE` word (3), core bodies (4.10), `cores.bin` (8.4), two fact-index lines (7), harness facilities (9.1) |
| `emulate.py` | extended **from the ISA text**: core-table root layer, core-body VM (`core_q`), `--subset`, `--root-only`, leaf hook for cone/local. The tree VM itself is unchanged; the three M0 programs are re-accepted with identical counts (`n1{0,2,3}_m0bcheck_emulate.json`) |
| `regen_check.py` | every Farkas / cone / local leaf of a build (and every core Farkas leaf) is handed, on its own box, to the unmodified reference `verify_farkas_flat` / `verify_cone_flat` / `verify_local_flat`; cross-checked against the emulator's leaf counts and cover conservation |
| `tamper.py` | extended: `--subset`, five core-table mutations (T19 – T23), mutations without a target in a build are listed as not applicable |
| `g2.py`, `m0index.py`, `lemma_log.py`, `m0b_summary.py` | stratified sample and estimator; per-root index of the M0 build; lemma-hit log of G1; summary |

### 1.1 Regenerated trees (mechanisms of Decision 018 §2.2)

A narrowing **step** is the identity of a `NARROW` word without its witness. Steps are
executed sequentially (every emitted word has `s = 1`) with the largest valid witness for
the current box, recomputed at emission; since every rule is isotone in the box, deleting a
step only widens later boxes, so "delete and recompute downstream" is well defined.

- **Terminal-first collapse.** At each node: FBBT to a thresholded fixpoint, then cone, local
  and a Farkas LP (one secant and one tangent row per pair; duals rounded to weights
  ≤ 2^27, exact-checked; `FTERM.w` maximum emitted 134,217,728 = 2^27, 28 bits of the 32-bit
  field). Split only on failure. The split is the (point, axis, midpoint) whose two children
  shrink most under FBBT (both children probed for every candidate).
- **Subtree portfolio.** Search outcomes are chaotic: on root 122874 the same search with
  different lookahead settings gave between 17.6 k and 31.8 k words. Each subtree with 4 – 64
  nodes, then 64 – 512 nodes, is rebuilt with four other settings under a node budget and the
  smallest is kept. (An LP-margin lookahead as the *primary* split score was worse than the
  cheap FBBT score: heaviest root 143,691 words against 75,109 without the portfolio and
  63,690 with it.)
- **Leaf optimisation.** Interval leaves keep a 1-minimal step chain; a chain longer than 8
  words is replaced by "shortest prefix + Farkas" when that is cheaper; Farkas and cone leaves
  keep only the steps without which the LP / cone search no longer closes.
- **Lazy narrowing.** Bottom-up over the tree: a step of a node is deleted when the whole
  subtree still closes with all downstream witnesses recomputed (failing Farkas / cone
  terminals are re-optimised on the wider box). Because leaves are minimised first and
  ancestors afterwards, a step survives at the highest node that some descendant needs.
  An explicit hoisting pass (`hoist`) moved 4 steps on a 1,597-node tree and is not used.
- **Sparsification.** Farkas terms are removed greedily while a re-solved LP on the
  remaining rows still closes the final box.

- **Certificate-guided fallback** (`--guide`, used for n = 10; section 3): the free search
  runs under the node count of the certificate's tree; if it needs more, the certificate
  tree is the skeleton and only subtrees that the search closes with fewer nodes are replaced.

Not used, measured and dropped: steepest-step Farkas chains (`greedy`, −0.7 %),
multi-position cuts (`cuts`), LP-margin scores as primary score.

### 1.2 Core table (Decision 018 §2.3 – 2.4)

The root layer is the deterministic prefix DFS of ISA 6.1 without any narrowing. A prefix
is closed by one `CTRL/CORE` word naming a core `C` and a V4 image index `t` with
`g_t(C) ⊆ prefix`; the checker peeks at the next word and consumes it only if its mask field
equals the current prefix, so data words exist for closed prefixes only. A core is a cell
subset whose box (anchors + its cells) is refuted by a program of `NARROW`, `EMPTY`,
`FTERM`/`FFIN` and `SPLIT` words on those points alone (interval/Farkas infeasibility; no
cone, local or delegate — ISA 4.10). Soundness needs two new facts (ISA section 7):
restriction of an admissible configuration to a point subset, and transport by the two
reflections. Prefixes without any child under rules 1 – 2 need no word (66,845 such visits).

Construction: pass 1 grows the table online (FBBT fixpoint with threshold 2^-10, then the
Farkas LP on every unclosed prefix; a refuted prefix is shrunk by a deletion filter, highest
cells first); bodies longer than 24 words are also regenerated as small covering trees and
the shorter body kept; pass 2 walks again with the complete table and emits the words.

## 2. G1 — heaviest n = 13 root (index 122824), four arms on the M0 root box

| arm | words | narrowing | split | Farkas-term | terminal | delegate | nodes (S / I / F / C / L) | emulator | seconds |
| :-- | --: | --: | --: | --: | --: | --: | :-- | :-- | --: |
| exact baseline (M0 chunks) | 1,801,948 | 1,569,921 | 25,571 | 180,505 | 25,572 | 379 | 25,571 / 10,488 / 12,312 / 2,772 / 0 | ACCEPT | 0.7 |
| collapse alone | 208,165 | 196,487 | 2,496 | 6,644 | 2,497 | 41 | 2,496 / 1,597 / 477 / 423 / 0 | ACCEPT | 421 |
| deletion alone | 602,452 | 370,683 | 25,571 | 180,505 | 25,572 | 121 | 25,571 / 10,488 / 12,312 / 2,772 / 0 | ACCEPT | 112 |
| **both** | **63,690** | 40,665 | 2,496 | 18,020 | 2,497 | 12 | 2,496 / 368 / 1,706 / 423 / 0 | ACCEPT | 498 |

Word classes are decoded from the emitted words by one function for all arms: `terminal` =
`EMPTY`, `FFIN`, `CONE`, `LOCAL` and the emptying `NARROW` (`e = 1`); `delegate` = one word
per chunk boundary (6,000-word chunks). Root-layer words are not part of a single root.

- "collapse alone": new tree structure, every FBBT step emitted, first certificate, no
  deletion. "deletion alone": the certificate's own tree and terminals; its 1,569,921
  narrowing steps replayed sequentially (no cut had to be spliced, no terminal repaired) and
  1,199,236 of them deleted. "both": the full pipeline of 1.1.
- Supplementary (not the gated number): the same root from its **raw cell box**, as it
  occurs under the core table, regenerates to **36,800 words** (1,421 splits).
- All four builds: emulator ACCEPT (subset scope, 1 root), `leaves = roots + splits`,
  reference re-acceptance of every Farkas / cone leaf (`n13_g1_*_check.json`), tamper
  16 / 16 on the "both" and "deletion" builds (no `LOCAL` word in this tree).

**Lemma log for the interval leaves of this tree** (`lemma_log.py`, exact-replay tree,
10,488 interval leaves, each with its leaf-local backward slice as a lemma; 25,571 split
nodes tested):

| bounds tested | split nodes with a hit | total hits |
| :-- | --: | --: |
| entry bounds of the split node | 0 | 0 |
| post-pass bounds (after the node's own narrowing) | 53 (0.20 %) | 464 (44 by lemmas of the node's own descendants) |

Median support of these lemmas: **6 free points** (7 points with anchors; histogram in
`n13_lemma_log_root122824.json`). Slice-derived interval lemmas essentially never fire at
other nodes of this tree, so in-tree lemma reuse was not pursued.

## 3. G2 — n = 13 stratified projection and n = 10 in full

Strata are defined on the M0 exact-replay words of the 132,528 roots (seed 20261211,
`n13_g2_sample.json`): A = all 337 nontrivial roots ≥ 43,007 words (54,339,919 exact words,
52.4 %); B = 300 of the 3,029 nontrivial roots in [3,067, 43,007); C = 300 of the 30,294
nontrivial roots below 3,067; D = 1,000 of the 98,868 trivial roots (added so that the
total covers every root; the three pre-registered strata are A, B, C). Estimator: stratum
size × sample mean, finite-population correction, normal 95 % interval.

Two inputs were measured with the identical generator ("both" arm):

**(a) under the core table** — raw cell boxes of the cliques that survive the core table; a
sampled root that a core closes costs 0 tree words (its cost is in G3).

| stratum | N | n | closed by a core | sample words | mean | stratum total | s.e. |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| A | 337 | 337 | 0 | 853,339 | 2,532.2 | 853,339 | 0 |
| B | 3,029 | 300 | 0 | 80,328 | 267.8 | 811,045 | 48,274 |
| C | 30,294 | 300 | 84 | 14,415 | 48.1 | 1,455,627 | 82,935 |
| D | 98,868 | 1,000 | 1,000 | 0 | 0 | 0 | 0 |
| **total** | | | | | | **3,120,011** | 95,962 (95 %: 2,931,926 – 3,308,095) |

Classes (stratum-weighted): narrowing 2,546,510; split 72,264; Farkas-term 403,716;
terminal 97,441; delegate 80. Sample build: emulator ACCEPT (subset, 853 roots), reference
check PASS (18,765 Farkas, 2,509 cone, 8 local leaves; 1,475 core Farkas leaves), tamper 21 / 21.

**(b) without the core table** — the M0 root boxes (after the reference's root sweeps), all
four strata regenerated:

| stratum | N | n | sample words | mean | stratum total | s.e. |
| :-- | --: | --: | --: | --: | --: | --: |
| A | 337 | 337 | 947,958 | 2,812.9 | 947,958 | 0 |
| B | 3,029 | 300 | 77,345 | 257.8 | 780,927 | 51,278 |
| C | 30,294 | 300 | 16,184 | 53.9 | 1,634,260 | 82,004 |
| D | 98,868 | 1,000 | 7,833 | 7.8 | 774,433 | 28,313 |
| **total** | | | | | **4,137,578** | 100,776 (95 %: 3,940,058 – 4,335,098) |

This variant would also keep the M0 root layer (12,140,989 words), so it is not a design
candidate. The difference to (a) is mainly the 98,868 trivial roots (0.77 M words here, all
closed by cores in (a)) and the light roots that cores close. Sample build: emulator ACCEPT (subset, 1,937 roots), reference check PASS.

**Census under the core table (beyond the gate).** All 24,992 surviving roots were
regenerated (`--roots all --input core`):

| | words | narrowing | split | Farkas-term | terminal | delegate | root-layer |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| trees (24,992 roots, 170,514 nodes) | 3,095,170 | 2,513,341 | 72,761 | 411,235 | 97,753 | 80 | — |
| root layer (section 4) | 363,366 | (171,622) | (796) | (10,954) | (3,921) | — | 149,477 `CORE` words + 26,596 cell entries + 187,293 body words |
| **program** | **3,458,536** | | | | | | |

Emulator **ACCEPT with full cover** (`n13_regen_emulate.json`): 24,992 root boxes, each with
a chunk; 97,753 leaves = 24,992 roots + 72,761 splits; maximum depth 75; largest chunk 5,978
words. Reference check PASS: 43,998 Farkas, 4,159 cone, 8 local leaves and 1,475 core Farkas
leaves re-accepted. Tamper 21 / 21. The census is inside the projected interval (3.12 M ± 0.19 M).
Per-root words: median 64, 90th percentile 178, maximum 47,691. By stratum (census): A 337
roots 853,339 words; B 3,028 roots 736,845 (projected 811,045 ± 48,274); C 21,627 surviving
roots 1,504,986 (projected 1,455,627 ± 82,935). 81 % of all tree words are narrowing.

**n = 10 in full** (all 61,726 roots, raw cell boxes, root layer unchanged = 0 words):

| | words | narrowing | split | Farkas-term | terminal | delegate | root-layer | nodes (S / I / F / C / L) |
| :-- | --: | --: | --: | --: | --: | --: | --: | :-- |
| exact replay (M0) | 16,399,358 | 14,659,161 | 266,498 | 1,299,664 | 171,778 | 2,257 | 0 | 266,498 / 156,446 / 129,623 / 42,142 / 13 |
| **regenerated, "both" with `--guide`** | **1,171,780** | 856,808 | 31,287 | 190,645 | 93,013 | 27 | 0 | 31,287 / 62,563 / 24,603 / 5,837 / 10 |

(The exact-replay row is taken from `n10_compile_stats.json`, where an emptying `NARROW`
is counted as narrowing rather than as a terminal.) Emulator **ACCEPT with full cover**
(`n10_regen_emulate.json`): 61,726 root boxes, 93,013 leaves = 61,726 roots + 31,287 splits,
maximum depth 59. Reference check PASS: 24,603 Farkas, 5,837 cone and 10 local leaves
re-accepted. Tamper 16 / 16. 58,559 roots close at depth 0 (median root: 6 words); the
heaviest regenerated roots are 55884 (30,356 words, exact 671,659), 56015 (28,582) and
55613 (19,726).

**Certificate-guided fallback (`--guide`), found necessary at n = 10.** The first full n = 10
run used the free search only. It finished 61,725 roots (1,305,190 words; root 55613 alone
128,569) and was stopped on the last root, 55884, after a separate diagnostic showed that
the free base search needs 551,207 nodes there against 33,423 nodes in the certificate (and
38,813 against 25,987 for root 55613): near the extremal configuration the FBBT-shrink
split score is uninformative. `--guide` gives the free search the certificate's node count
as its budget and, when that is exceeded, keeps the certificate tree as the skeleton and
lets the portfolio replace only subtrees it closes with fewer nodes. It triggers for 22 of
the 61,726 roots (4 trivial, 18 nontrivial; counted by a one-off budgeted search, the run
itself predates the `guided` column) and brings root 55613 to 19,726 words and root 55884
to 30,356. For n = 13 the fallback is defined on the M0 root boxes only; on root 122824 it
does not trigger and reproduces the 63,690 words of G1 exactly. The n = 13 runs under the
core table use raw cell boxes and therefore no fallback (see limits).

## 4. G3 — n = 13 core table

| quantity | value |
| :-- | --: |
| cores referenced by the walk (built: 3,150) | 3,125 |
| cores by number of cells (2 … 11) | 1, 4, 47, 79, 159, 376, 792, 813, 634, 220 |
| cores whose body contains `SPLIT` (largest body tree: 11 nodes) | 774 |
| refutation body words, each body counted once | 187,293 |
| — narrowing / split / Farkas-term / terminal (`EMPTY` + `FFIN`) | 171,622 / 796 / 10,954 / 3,921 |
| core cell entries (table rows) | 26,596 |
| `CTRL/CORE` words = closed prefixes, every call counted | 149,477 |
| — by prefix depth 1 … 11 | 0, 1, 5, 49, 249, 729, 3,331, 10,043, 28,144, 41,424, 65,502 |
| — by V4 image (identity, ρ1, ρ2, ρ3) | 70,524 / 47,899 / 9,325 / 21,729 |
| references per core: maximum / median | 43,942 / 3 |
| **prefix visits** (every child reached by the walk) | **423,027** |
| — by depth 1 … 11 | 8, 80, 452, 1,965, 6,616, 17,972, 37,307, 64,023, 95,933, 108,177, 90,494 |
| — of which childless prefixes (no word, no child) | 66,845 |
| surviving roots (raw cell boxes handed to trees) | 24,992 |
| **data words in total** (`CORE` words + bodies + cell entries) | **363,366** |

The M0 exact-replay root layer for comparison: 12,140,989 words, 1,366,082 visits, 132,528 roots.
Every core of the table (3,125, all referenced) is refuted by the emulator's core-body VM
(`n13_core_emulate.json`: root layer ACCEPT; 2,446 interval and 1,475 Farkas terminals), and
the 1,475 core Farkas leaves are re-accepted by the reference `verify_farkas_flat` on their
own boxes with the core's point count. All 24,992 survivors are M0 roots, all nontrivial
(A 337, B 3,028, C 21,627); every trivial M0 root and 8,668 nontrivial ones are closed by cores.

Gate arithmetic left to the Lead (visit price `p` from M1, in word-equivalents):
`363,366 + 423,027·p ≤ 1,200,000 ⇔ p ≤ 1.98`; n = 13 total
`3,458,536 + 423,027·p ≤ 5,000,000 ⇔ p ≤ 3.64`.

## 5. Soundness evidence (Decision 018 §2.6)

| build (`build/n<N><tag>`) | emulator | cover conservation | reference re-acceptance (F / C / L, core F) | tamper |
| :-- | :-- | :-- | :-- | :-- |
| `n13_g1_exact` | ACCEPT (subset 1) | 25,572 = 1 + 25,571 | 12,312 / 2,772 / 0 | — |
| `n13_g1_collapse` | ACCEPT (subset 1) | 2,497 = 1 + 2,496 | 477 / 423 / 0 | — |
| `n13_g1_delete` | ACCEPT (subset 1) | 25,572 = 1 + 25,571 | 12,312 / 2,772 / 0 | 16 / 16 |
| `n13_g1_both` | ACCEPT (subset 1) | 2,497 = 1 + 2,496 | 1,706 / 423 / 0 | 16 / 16 |
| `n13_g2_core` | ACCEPT (subset 853) | 28,274 = 853 + 27,421 | 18,765 / 2,509 / 8, core 1,475 | 21 / 21 |
| `n13_g2_m0` | ACCEPT (subset 1,937) | 32,877 = 1,937 + 30,940 | 21,202 / 3,021 / 13 | — |
| `n13_core` (root layer only) | ACCEPT (root-only) | — | core 1,475 | (in `n13_regen`) |
| **`n13_regen`** (complete program) | **ACCEPT (full)** | 97,753 = 24,992 + 72,761 | 43,998 / 4,159 / 8, core 1,475 | **21 / 21** |
| **`n10_regen`** (complete program) | **ACCEPT (full)** | 93,013 = 61,726 + 31,287 | 24,603 / 5,837 / 10 | **16 / 16** |

- Exact integer arithmetic for everything emitted: witnesses, cuts, weights and cone
  directions are integers produced or re-checked by `regen_core.py`; floats and the LP only
  choose what to try. `lp_fail_exact = 0` in every run (no LP certificate failed the exact
  check), and the engine re-verifies every tree (`verify_tree`) before emission.
- Subset scope means: the covering requirement is restricted to the listed roots and no
  other chunk tree may exist (ISA 9.1). It is a measurement mode, not a proof of the size.
  The full-scope ACCEPT of `n13_regen` and `n10_regen` has no such restriction.
- Tamper mutations (per size, on regenerated programs): witness ±1 (HI / LO), false empty
  claim, `EMPTY` test flipped, cut outside, wrong split point, Farkas weight bit flip and
  dropped term (differential against the reference), cone direction negated, `LOCAL`
  permutation swapped / duplicated, `DELEGATE` dropped / key + 1, peeled chunk dropped, root
  chunk dropped, last word dropped; core table: mask bit flip, wrong core, truncated core
  body, weakened core-body witness, dropped `CORE` word of a complete clique.
- Emulator regression: the modified `emulate.py` re-accepts the three M0 programs with
  results identical to M0 in every field except timings (3,402,562 / 16,399,358 /
  115,795,393 words). The modified `tamper.py` still gives 16 / 16 on the M0 n = 12 build and
  18 / 18 on the M0 n = 13 build (`n1{2,3}_m0bcheck_tamper.json`).

## 6. Limits and open points

1. The core-table word stream is one segment of 149,477 words; a kernel pipeline will need
   the `SEG` mechanism (or chunked streams) for it. Not built here.
2. `--split-nodes` in `coretable.py` (cores found by a small split tree at a prefix, not only
   by FBBT + LP) is implemented but was not measured; it could close more of the 21,627
   light surviving roots (1.50 M tree words, the largest remaining block).
3. Narrowing is 81 % of the n = 13 tree words. The light roots start from raw cell boxes and
   re-derive similar bounds; sharing those derivations across roots (prefix-level narrowing
   or lemma cores) is the obvious next lever, at the price of new root-layer semantics.
4. The search is not canonical: results depend on the portfolio settings recorded in each
   `*_regen.json` (`options`). The emitted programs are deterministic for fixed settings and
   pinned solver versions (the G2 sample was regenerated twice with identical word counts).
5. The free search has no guard for n = 13 under the core table: the certificate-guided
   fallback needs the certificate's root box (M0 root box), not a raw cell box. No n = 13 root
   needed it (largest regenerated root 47,691 words against 1,491,263 exact), but a version
   for raw boxes (prepend the root-sweep steps to the skeleton) would make the n = 13
   generator robust in the same way as n = 10.
6. Wall-clock figures were taken on a loaded host (load average 35 – 220, niced background
   processes) and are indicative only.

## 7. Reproduce (from the repository root)

`UVX` stands for `uv run --no-project --python 3.13 --with highspy==1.11.0 --with numpy==2.3.3 python -B`.
`build/n10`, `build/n13` are the M0 builds (`compile.py`, see `m0_report.md`).

```
python3 -B -I gen_n10_12_13/m0index.py --n 13 --timeout 1800          # root index, cells, nontrivial list
python3 -B -I gen_n10_12_13/m0index.py --n 10 --timeout 1800
UVX gen_n10_12_13/lemma_log.py --n 13 --root 122824 --timeout 3600     # G1 lemma log (49 s)

# G1: four arms on root 122824 (0.7 s / 421 s / 112 s / 498 s)
for ARM in exact collapse delete both; do
  UVX gen_n10_12_13/regen.py --n 13 --arm $ARM --roots idx:122824 --tag _g1_$ARM --jobs 1 --timeout 30000
  python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag _g1_$ARM --subset gen_n10_12_13/build/n13_g1_$ARM/subset.json --jobs 8 --timeout 3000
  python3 -B -I gen_n10_12_13/regen_check.py --n 13 --tag _g1_$ARM --jobs 8 --timeout 3000
done
python3 -B -I gen_n10_12_13/tamper.py --n 13 --tag _g1_both --subset gen_n10_12_13/build/n13_g1_both/subset.json --timeout 3000

# G3: core table (977 s) and its emulator check (1.2 s)
UVX gen_n10_12_13/coretable.py --n 13 --tag _core --timeout 7200
python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag _core --root-only --jobs 2 --timeout 3000

# G2: sample, both inputs (849 s with 14 jobs / 1,121 s with 7 jobs), reports
python3 -B -I gen_n10_12_13/g2.py sample --n 13 --timeout 1800
UVX gen_n10_12_13/regen.py --n 13 --arm both --input core --core-tag _core --roots file:gen_n10_12_13/results/n13_g2_sample.json --tag _g2_core --jobs 8 --timeout 40000
UVX gen_n10_12_13/regen.py --n 13 --arm both --input m0 --roots file:gen_n10_12_13/results/n13_g2_sample.json --tag _g2_m0 --jobs 8 --timeout 40000
for T in _g2_core _g2_m0; do
  python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag $T --subset gen_n10_12_13/build/n13$T/subset.json --jobs 4 --timeout 3000
  python3 -B -I gen_n10_12_13/regen_check.py --n 13 --tag $T --jobs 4 --timeout 3000
done
python3 -B -I gen_n10_12_13/tamper.py --n 13 --tag _g2_core --subset gen_n10_12_13/build/n13_g2_core/subset.json --timeout 3000
python3 -B -I gen_n10_12_13/g2.py report --n 13 --regen _g2_core --name _core
python3 -B -I gen_n10_12_13/g2.py report --n 13 --regen _g2_m0 --name _m0

# complete n = 13 program under the core table (1,467 s with 15 jobs) and n = 10 in full (7 jobs)
UVX gen_n10_12_13/regen.py --n 13 --arm both --input core --core-tag _core --roots all --tag _regen --jobs 8 --timeout 40000
UVX gen_n10_12_13/regen.py --n 10 --arm both --guide --roots all --tag _regen --jobs 7 --timeout 40000   # 1,792 s
for N in 13 10; do
  python3 -B -I gen_n10_12_13/emulate.py --n $N --tag _regen --jobs 4 --timeout 3000
  python3 -B -I gen_n10_12_13/regen_check.py --n $N --tag _regen --jobs 4 --timeout 3000
  python3 -B -I gen_n10_12_13/tamper.py --n $N --tag _regen --timeout 3000
done

# emulator regression on the M0 programs (build/n<N>_m0bcheck is a symlink to build/n<N>)
for N in 10 12 13; do ln -sfn n$N gen_n10_12_13/build/n${N}_m0bcheck; python3 -B -I gen_n10_12_13/emulate.py --n $N --tag _m0bcheck --jobs 8 --timeout 3000; done
python3 -B -I gen_n10_12_13/m0b_summary.py
```

Result files: `results/n13_g1_<arm>_{regen,emulate,check}.json`, `n13_g1_{both,delete}_tamper.json`,
`n13_lemma_log_root122824.json`, `n13_g2_sample.json`, `n13_g2_{core,m0}{,_regen,_emulate,_check}.json`,
`n13_g2_core_tamper.json`, `n13_core_{coretable,emulate}.json`,
`n13_regen_{regen,emulate,check,tamper}.json`, `n10_regen_{regen,emulate,check,tamper}.json`,
`n1{0,2,3}_m0bcheck_emulate.json`, `m0b_summary.json`. In `*_regen.json` runs over more than
5,000 roots store one row per root (`roots_compact`; with `--input core` the `root` column is
the index in the survivor list, i.e. the emulator's root index).
