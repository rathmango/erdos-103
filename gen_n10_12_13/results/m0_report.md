# M0 report — replay ISA, compiler, independent emulator, projections (n = 10, 12, 13)

Status: `[L-PROBE]` (Worker W1, Milestone M0 of Decision 017; not independently audited).
Branch `rathmango/m0-gen` (base `fc9e481`), everything under `gen_n10_12_13/`.
Host: Apple M5 Pro (18 cores, 48 GB), macOS 26.6, Python 3.14.6, stdlib only, `-B -I`.
No file outside `gen_n10_12_13/` was created or modified. No Lean file was written.

## 0. Verdict

| gate (acceptance text) | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| differential: 0 mismatches on 100 % of roots and leaves | **PASS** | **PASS** | **PASS** |
| every operand within its field | **PASS** | **PASS** | **PASS** |
| n = 13 root boxes bit-identical to the reference's 132,528 | — | — | **PASS** |
| tamper mutations all rejected (≥ 10 per size) | **PASS** 16/16 | **PASS** 16/16 | **PASS** 18/18 |
| `P' ≠ 0` proved on the published brackets | — (P12 also done) | **PASS** | **PASS** |
| word projections reported | done | done | done |

All acceptance gates pass. **The main finding is negative for the plan, not for the gates:**
replaying the reference verifier's boxes exactly costs 27–45 words per tree node, not the
1.64 words per node of the n = 11 calibration. Totals: **3.40 M (n = 12), 16.40 M (n = 10),
115.80 M (n = 13) words**; a dependency-closed backward slice only lowers them to 2.30 M,
13.99 M and 96.55 M. Debate 011 hoped for ≤ 4.6 M words at n = 13 and named ≈ 5.5 M as the
falsification threshold. See sections 4 and 8.

## 1. Deliverables

| file | role |
| :-- | :-- |
| `ISA.md` | the ISA: geometry and shift, environment, 60-bit word layout, tree VM ops with one real-number fact each, covering predicate, root layer, container formats, trace format, operand-width table (section 10) |
| `sweeps.py` | witness-recording re-implementation of the reference 5-sweep and 2-sweep (compile time only) |
| `compile.py` | certificate JSON → `env.json`, `root.bin`, `chunks_*.bin`, sidecars; `--slice` for the sliced projection |
| `emulate.py` | independent emulator written from `ISA.md` only (imports: stdlib; no `compile`, no `sweeps`, no reference verifier) |
| `diffgate.py` | differential gate against the unmodified reference functions of `gpu_certified/phase1/verify_exact_cert.py` |
| `tamper.py` | tamper gate (T01–T16, plus T17/T18 for the n = 13 root layer) |
| `widths.py` | operand-width table from the certificates and from the emulator's decode |
| `algebra.py` | exact algebra checks (brackets, `P' ≠ 0`, RUR quotient witnesses, n = 12 `Q(√3)` data) |
| `nogood.py` | offline nogood measurement for the n = 13 root layer |
| `minimize.py` | offline measurement: shortest depth-0 refutations with recomputed witnesses |
| `results/*.json` | machine-readable summaries of every run below |

Generated programs live in `gen_n10_12_13/build/` (2.2 GB, git-ignored, regenerable).

## 2. Differential gate

`diffgate.py` recomputes, with the reference's own `propagate_5sweep_flat`,
`enumerate_canonical_roots_exact` and the certificate JSON, two SHA-256 digests per chunk
(structure: node types and payloads; boxes: the box at the start and at the terminal of every
node) and compares them with the digests the emulator produced while executing the compiled
words. Box equality is therefore checked at **every node of every root**, trivial roots
included, not only on the nontrivial roots.

| quantity | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| emulator verdict | ACCEPT | ACCEPT | ACCEPT |
| roots replayed / reference | 75,114 / 75,114 | 61,726 / 61,726 | 132,528 / 132,528 |
| root-list SHA-256 (emulator = reference) | `fdf17441…126bb5` | `983b461b…970966` | `efcf8fc7…ee0ad3c` |
| tree nodes compared (all with box equality) | 104,534 | 594,722 | 2,581,656 |
| leaves I / C / F / L (replay = certificate) | 85,651 / 456 / 3,712 / 5 | 156,446 / 42,142 / 129,623 / 13 | 893,895 / 77,345 / 385,829 / 23 |
| splits | 14,710 | 266,498 | 1,224,564 |
| leaves = roots + splits | 89,824 ✓ | 328,224 ✓ | 1,357,092 ✓ |
| max depth (replay = certificate) | 37 | 67 | 97 |
| structure / box / depth mismatches | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| chunks, delegates, dangling or duplicate keys | 75,216, 102, 0 | 63,983, 2,257, 0 | 147,486, 14,958, 0 |
| gates G1–G7 | all true | all true | all true |

G1 emulator accepts; G2 leaf-type and split counts; G3 depth; G4 root boxes bit-identical;
G5 structure digests; G6 box digests at all nodes; G7 covering (every root-layer box and
every dependency key has a chunk, no duplicates, well founded).

n = 13 root layer: the checker-driven prefix DFS with the per-depth 2-sweep and the final
sweep reproduces the reference's 132,528 post-2-sweep boxes bit for bit (391,473 canonical
leaves reached, 258,945 killed by the final sweep, 252,095 prefixes killed earlier).

## 3. Operand widths (every operand within its field: PASS)

Full table in `ISA.md` section 10 and `results/operand_widths.json`. Summary of the binding
cases (max bits / field bits):

| field | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| `NARROW.k` witness (max = U) | 26 / 32 | 26 / 32 | 29 / 32 |
| `SPLIT.cut` shifted (raw signed cut 25 / 25 / 29 bits) | 27 / 32 | 27 / 32 | 30 / 32 |
| `FTERM.w` (max 100,000,000) | 27 / 32 | 27 / 32 | 27 / 32 |
| `FTERM.code` (max 263 / 179 / 311; structural max 337) | 9 / 9 | 8 / 9 | 9 / 9 |
| `CONE` `|h|` (max 1,000,000; offset 2^21) | 20 / 21 | 20 / 21 | 20 / 21 |
| point and slot indices (max 11 / 9 / 12), `π` entries (max 9 / 7 / 10) | 4 / 4 | 4 / 4 | 4 / 4 |
| shifted coordinate (bound 3U) | 27 / 32 | 27 / 32 | 30 / 32 |
| widest word (`CONE` 56 bits, `LOCAL` 8 + 4k = 48 / 40 / 52) | < 60 | < 60 | < 60 |

Max Farkas terms per leaf: 20 / 17 / 23. Derived magnitudes: `U²` 51 / 51 / 57 bits;
Farkas accumulator crude bound 60 / 60 / 63 bits (n = 13 may leave the 63-bit scalar range
inside `FFIN`; correctness is unaffected, cost model should assume bignum there).

## 4. Word and node projections

### 4.1 Totals (exact replay, the gated mode)

| | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| **total VM words** | **3,402,562** | **16,399,358** | **115,795,393** |
| tree words | 3,402,562 | 16,399,358 | 103,654,404 |
| root-layer words | 0 | 0 | 12,140,989 |
| tree nodes | 104,534 | 594,722 | 2,581,656 |
| words per tree node (n = 11: 1.64) | 32.5 | 27.6 | 40.2 (44.9 with root layer) |
| words per leaf (n = 11: 3.15) | 37.9 | 50.0 | 85.3 |
| Debate 011 projection at the n = 11 ratio | 0.28 M | 1.03 M | 4.27 M |
| measured / projected | 12.2× | 15.9× | 27.1× |
| chunks (budget 6,000 words), largest chunk | 75,216, 5,972 | 63,983, 6,000 | 147,486, 6,000 |

### 4.2 Words per node type (exact replay; narrowing words are charged to the node they precede)

| type | n = 12 words (per node) | n = 10 words (per node) | n = 13 words (per node) |
| :-- | :-- | :-- | :-- |
| I leaf (narrowing + `EMPTY`) | 2,597,213 (30.3) | 4,869,884 (31.1) | 39,938,244 (44.7) |
| split (narrowing + `SPLIT`) | 452,611 (30.8) | 4,323,411 (16.2) | 31,198,439 (25.5) |
| F leaf (narrowing + `FTERM` + `FFIN`) | 310,903 (83.8) | 5,416,030 (41.8) | 27,276,210 (70.7) |
| — of which `FTERM` | 48,460 | 1,299,664 | 5,293,980 |
| C leaf (narrowing + `CONE`) | 41,132 (90.2) | 1,787,122 (42.4) | 5,224,871 (67.6) |
| L leaf (narrowing + `LOCAL`) | 601 (120.2) | 654 (50.3) | 1,682 (73.1) |
| `DELEGATE` | 102 | 2,257 | 14,958 |
| sum | 3,402,562 | 16,399,358 | 103,654,404 |

Narrowing words are 95.5 % (n = 12), 88.4 % (n = 10), 92.4 % (n = 13 tree) of all tree
words. Every I leaf closes with an `EMPTY` word; the `NARROW e = 1` closing path is never
produced by the compiler on these certificates (it is exercised by the tamper gate only).

### 4.3 Distribution of words per subtree (exact replay)

| | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| trivial roots (closed by the 5-sweep alone) | 73,470 | 57,216 | 98,868 |
| their words (mean per root) | 2,014,934 (27.4) | 1,179,060 (20.6) | 3,052,386 (30.9) |
| nontrivial trees | 1,644 | 4,510 | 33,660 |
| their words | 1,387,628 | 15,220,298 | 100,602,018 |
| words per nontrivial tree: min / p50 / p90 / p99 / max | 55 / 228 / 1,395 / 10,954 / 143,956 | 24 / 316 / 4,952 / 54,442 / 671,659 | 1 / 345 / 3,067 / 43,007 / 1,801,948 |
| largest tree: words, nodes | 143,956, 2,787 | 671,659, 33,423 | 1,801,948, 51,143 |

Histograms (trivial-root words in buckets of 10, chunk words in buckets of 500, the ten
largest trees) are in `results/n*_compile_stats.json`.

### 4.4 Root layer

| | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| pool cells | 28 | 28 | 30 |
| all k-cliques / canonical (reference) | 299,728 / 75,114 | 246,246 / 61,726 | 4,534,920 / 1,133,982 |
| DFS nodes, count rule only (no symmetry rule) | 601,895 | 405,792 | 8,288,188 |
| DFS nodes, count + irreparable-symmetry rule | 170,507 | 109,012 | 2,283,125 |
| DFS nodes actually visited by the VM (sound pruning only) | 170,507 | 109,012 | **1,366,082** |
| children skipped by the symmetry rule / count rule | 49,081 / 1,202 | 37,932 / 252 | 460,012 / 252 |
| leaves of the symmetry-pruned DFS = canonical count | 75,114 ✓ | 61,726 ✓ | 1,133,982 ✓ (no-sweep DFS) |
| root-layer words | 0 | 0 | 12,140,989 |
| — row-sweep words / final-sweep words | — | — | 6,467,576 / 5,670,379 |
| — `NARROW` / `EMPTY` / `PASS` / `SEG` | — | — | 11,594,712 / 511,040 / 32,203 / 3,034 |
| segments (budget 6,000 words) | 1 | 1 | 3,035 |
| **root-layer share of total words** | 0 % | 0 % | **10.5 %** (12.6 % of the sliced total) |

n = 13 DFS nodes per depth 1…11: 8, 80, 469, 2,114, 7,574, 22,425, 53,945, 113,269,
222,223, 383,516, 560,459. The irreparable-symmetry rule (ISA 6.1) is the only symmetry
pruning; at full depth it coincides with the reference's `min_lex`, and the emulator
re-checks `min_lex` on every leaf independently. Counting the depth-0 interval roots'
tree words (3.05 M) as root-layer work as well gives 13.1 %.

### 4.5 Sliced projection (not the gated mode)

`compile.py --slice` keeps only the narrowing words in the dependency closure (by interval
end) of what each terminal reads; the emulator accepts the result and the structure digests
(node types, cuts, Farkas, cone, local payloads, depths) still equal the reference. Boxes are
supersets by design, so the box-digest gate does not apply (1,412 / 5,570 / 38,526 chunks
differ in box digest, as expected).

| | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| total words, sliced | 2,303,105 | 13,985,763 | 96,552,255 |
| reduction vs exact | −32.3 % | −14.7 % | −16.6 % |
| I leaf words (per leaf) | 1,548,705 (18.1) | 3,165,865 (20.2) | 24,558,198 (27.5) |
| split words (per node) | 424,051 (28.8) | 4,029,740 (15.1) | 29,227,946 (23.9) |
| F leaf words (per leaf) | 289,753 (78.1) | 5,071,056 (39.1) | 25,540,822 (66.2) |
| C leaf words (per leaf) | 39,946 (87.6) | 1,716,517 (40.7) | 5,070,606 (65.6) |
| emulator / structure digests | ACCEPT / equal | ACCEPT / equal | ACCEPT / equal |

### 4.6 Kernel-time arithmetic (extrapolation, not measured here)

At the n = 11 calibration of 0.21–0.31 ms per word quoted in Debate 011 (`[U]` for this
ISA): n = 12 exact 12–18 min, n = 10 exact 57–85 min, n = 13 exact 6.8–10.0 h (sliced
5.6–8.3 h). The three sizes together are ≈ 136 M words exact against a comparator budget
of ≤ 120 min.

## 5. Tamper gate

`tamper.py` applies fixed single mutations to the compiled program and requires the
emulator to reject each one. 16 mutations for n = 12 and n = 10, 18 for n = 13; all rejected.

| id | mutation | rejected with |
| :-- | :-- | :-- |
| T01 | `NARROW` HI witness `k − 1` | witness too small |
| T02 | `NARROW` LO witness `k + 1` | witness too large |
| T03 | `NARROW` claims empty (`e = 1`) on a non-empty result | e bit but box not empty |
| T04 | `EMPTY` gap test ↔ reach test | not separated / not too close |
| T05 | `SPLIT` cut + U | cut not strictly inside |
| T06 | `SPLIT` on another free point | a later witness fails |
| T07 | `FTERM` flip bit 26 of a weight | `FFIN`: not separating |
| T08 | `FTERM` one term deleted | `FFIN`: not separating |
| T09 | `CONE` direction negated | diameter separation |
| T10 | `LOCAL` two permutation entries swapped | outside frame radius |
| T11 | `LOCAL` permutation entry duplicated | not a bijection |
| T12 | `DELEGATE` word dropped | chunk not closed |
| T13 | dependency key coordinate + 1 | box differs from dependency key |
| T14 | a delegated (peeled) chunk deleted | dependency key without chunk |
| T15 | the chunk of a root-layer box deleted | root-layer box without chunk |
| T16 | last word of a chunk deleted | chunk not closed |
| T17 (n = 13) | root-layer `NARROW` witness `k − 1` | witness too small |
| T18 (n = 13) | a root-layer segment deleted | `SEG` without segment |

**Honest note on T07/T08.** A mutated Farkas certificate can still be a valid separating
certificate (redundant terms; a larger weight on a helpful term). The first targets tried
were of that kind and the emulator, correctly, still accepted them. T07/T08 are therefore
differential: targets are scanned in file order, the unmodified reference
`verify_farkas_flat` is run on the same mutated data and box, the emulator must agree with
it on every scanned target, and the reported target is the first one the reference rejects.
Scanned / still valid (both accept): T07 1/0, 1/0, 2/1 and T08 8/7, 2/1, 4/3 for
n = 12, 10, 13. No disagreement occurred.

## 6. Algebra checks (`algebra.py`, exact `int` / `Fraction`, 7 s)

(a) **Brackets.** For every published bracket of `z_n*` — the certificate's
`minimal_polynomial.z_bracket`, the RUR `z_tight_bracket` (n = 10, 13), and seal 009's
`z_bracket` (width 10⁻²), `z_exact12`, `z_exact30`, `z_lo/z_hi` — for n = 10 (deg 22),
n = 13 (deg 18) and n = 12 (deg 2): `P(lo) < 0 < P(hi)` and `P' > 0` on the whole bracket,
proved by a centred Taylor bound with exact rationals (one piece each, no bisection
needed). Worst tail/centre ratio: < 29283/10⁶ (n = 10, `[7.71, 7.72]`), < 2497/125000
(n = 13, `[9.93, 9.94]`), < 361/250000 (n = 12, `[8.46, 8.47]`); < 10⁻⁶ on all narrow
brackets. **PASS (17 brackets).**

(b) **RUR quotient witnesses.** With `M` the lcm of the RUR denominators,
`nx_i = M·NX_i`, `ny_i = M·NY_i ∈ ℤ[z]`, `A = P_n'` and
`S_M = M²A²·z^[ref edge is a diameter] − (nx_ref − nx_base)²` (so `y_ref² = S_M/(M·P')²` at
the root), each active edge identity is
`M²A²(nx_i − nx_j)² + S_M·(ny_i − ny_j)² − M⁴A⁴·z^[e is a diameter] = Q_e · P_n` with
`Q_e ∈ ℤ[z]`; every remainder is zero and every product was re-multiplied and compared.

| | n = 10 | n = 13 |
| :-- | :-- | :-- |
| active edges (unit + diameter) | 18 (13 + 5) | 25 (19 + 6) |
| `M` | 36,372 (16 bits) | 1,467,570 (21 bits) |
| max degree of `Q_e` | 63 | 51 |
| **max coefficient bits of `Q_e`** | **153** | **174** |
| max coefficient bits of the left-hand side | 180 | 200 |
| `S_M`: degree, max coefficient bits, positive on the tight bracket | 43, 89, yes | 34, 99, yes |
| witness file | `rur_quotients_n10.json` (54,478 B) | `rur_quotients_n13.json` (67,171 B) |

(c) **n = 12, `Q(√3)`.** `z = 5 + 2√3` is a root of `z² − 10z + 13`; 12 points, 24
coordinates `a + b√3` with denominators in {1, 2, 13, 26} and numerators ≤ 5 bits; all 21
unit edges have `d² = 1` exactly, all 6 diameter edges `d² = 5 + 2√3` exactly, the 39
inactive pairs are strictly between (one decimal digit of √3 suffices for those bounds).
**PASS.**

## 7. Nogood measurement for the n = 13 root layer (`nogood.py`, offline)

The literal trigger (root-layer share > 25 %) is **not** met (10.5 %). The measurement was
run anyway because Debate 011 names it the first falsifying measurement and it costs 201 s.

Population: the 1,100,322 canonical cliques refuted at depth 0. Refuter: the 5-sweep
iterated to emptiness (≤ 6 rounds) on anchors + a cell subset. Core: deletion filter in
increasing cell order (inclusion-minimal for this order and refuter, not minimum).

| | 10,000 sample | doubled (20,000) |
| :-- | :-- | :-- |
| cliques with a core | 10,000 | 20,000 |
| core size histogram over cliques (size: count) | 2: 3,968; 3: 765; 4: 2,220; 5: 1,221; 6: 847; 7: 577; 8: 301; 9: 88; 10: 13 | 2: 7,936; 3: 1,511; 4: 4,561; 5: 2,410; 6: 1,639; 7: 1,124; 8: 618; 9: 172; 10: 28; 11: 1 |
| distinct cores (raw / modulo V4) | 1,236 / 790 | 1,781 / 1,101 |
| core sizes over distinct cores mod V4 | 2: 1; 3: 4; 4: 45; 5: 78; 6: 136; 7: 222; 8: 215; 9: 76; 10: 13 | 2: 1; 3: 4; 4: 46; 5: 80; 6: 152; 7: 292; 8: 361; 9: 138; 10: 26; 11: 1 |

- **Saturation when doubled: no.** The second 10,000 add 311 new cores mod V4 (+39 %).
  Hit rate of the V4-closed table on a disjoint held-out 10,000: 98.41 % (first 2,500),
  99.00 % (5,000), 99.39 % (10,000), 99.70 % (20,000). The table converges in coverage
  but its tail of large cores keeps growing.
- **Closure over the whole population (one extra pass):** adding the cores of the 2,952
  killed cliques that survive the 20,000-sample table gives **2,034 distinct cores mod V4**
  (8,080 masks V4-closed; sizes 2: 1, 3: 4, 4: 46, 5: 81, 6: 160, 7: 352, 8: 609, 9: 486,
  10: 259, 11: 36) that prune **all** 1,100,322 killed cliques. The prefix DFS then visits
  431,539 nodes (vs 1,366,082 with exact sweeps, 2,283,125 with none).
- Refutation words (one 5-sweep trace per nogood): 304,308 for 2,031 of the 2,034 mod-V4
  representatives (median 125, p90 281, max 767); 1,213,431 for 8,055 of the 8,080 V4-closed
  masks. 3 representatives / 25 images are not refuted by this particular FBBT within 6
  rounds (the sweep order is not V4-symmetric); they would need a symmetry lemma or their
  own longer trace.
- The iterated refuter is stronger than the reference's root filter: 7,135 of the 33,660
  nontrivial roots also contain a nogood (their trees would become unnecessary); 26,525
  survive.

Projected effect: the n = 13 root layer (12.14 M words) plus the depth-0 trees (3.05 M
words) could be replaced by ≈ 0.3–1.2 M words and ≈ 0.43 M DFS nodes with table look-ups.
That removes at most ≈ 13 % of the n = 13 total and changes the root boxes (raw cells
instead of post-2-sweep boxes), so the surviving trees would need their own entry
narrowing. It does not address the dominant cost (section 8, item 1).

## 8. Open risks and findings for the Lead

1. **Word volume (decisive).** Exact replay: 115.8 M words at n = 13 (27× the 4.27 M
   projection, 21× the ≈ 5.5 M falsification threshold of Debate 011); backward slice:
   96.6 M. Cause: the reference box at each node is the result of a full 5-sweep, and each
   effective interval-end update needs one witness word (26–39 narrowing words per node on
   average). The certificate trees themselves are not larger than n = 11 (2.58 M nodes vs
   1.68 M); the words per node are.
2. **A dependency slice is far from a minimal refutation, but minimisation alone does not
   reach the n = 11 ratio.** `minimize.py`, on 2,000 sampled depth-0 interval roots per
   size, re-executes the step list sequentially with recomputed (largest valid) witnesses
   and deletes steps greedily: mean words per root 27.9 → 8.9 (n = 12), 21.1 → 7.2 (n = 10),
   31.1 → 8.8 (n = 13); medians 26 → 7, 18 → 6, 23 → 5. That is a 2.9–3.5× saving on these
   leaves (slicing gave 1.5–1.7× on I leaves), still 5–9 words per refuted box. Tree-wide
   minimisation (witnesses re-derived along whole subtrees, split cuts no longer forced
   strictly inside) was **not** measured; if the same factor held everywhere, n = 13 would
   still be ≈ 30–40 M words.
3. **Root layer.** 10.5 % of n = 13 words; nogoods could remove it (section 7) but the
   table does not saturate under sample doubling; a whole-population closure pass is needed
   (cheap offline) and 25 V4 images need a symmetry lemma or extra rounds.
4. **Root DFS primitives.** The checker-driven DFS needs popcount, lowest-set-bit and
   mask intersection on ≤ 30-bit masks, plus three V4 image masks per node; these are not
   priced in words (170,507 / 109,012 / 1,366,082 visited nodes, plus 50,283 / 38,184 /
   460,264 pruned children).
5. **LOCAL table is environment data.** `env.json` carries `T[f][sx][sy][t]` (240 / 160 /
   264 entries of 4 naturals, computed by `compile.py` from the reference header
   functions). Lean must prove two rational inequalities per interval end
   (ISA section 2) or recompute the table; the emulator trusts it.
6. **Independence is by construction, not by authorship.** `emulate.py` imports only the
   standard library and was written from `ISA.md`, but compiler, ISA and emulator have the
   same author. The oracle is the Python reference only; the C++ streaming verifier was
   read but not used as a second oracle.
7. **Farkas tamper nuance** (section 5): single-term mutations are not always invalid;
   the gate is differential against the reference there.
8. **Chunking.** 75,216 / 63,983 / 147,486 chunks at a 6,000-word budget; most are
   single trivial roots. Packing several roots per theorem and the 360-bit literal packing
   are left to the Lean side. No duplicate root keys occur in any size.
9. **`NARROW e = 1` and `r`/`SEG` paths.** The compiler never closes a tree leaf through
   `NARROW e = 1` on these certificates; the bit could be dropped from the tree VM if the
   Lean side wants a smaller step function (it is needed if minimised refutations are
   adopted).
10. **Depth.** Stack depth reaches 37 / 67 / 97; bottom-up peeling keeps every chunk
    ≤ 6,000 words but long unary paths exist.

## 9. Reproduce

From the repository root (`gen_n10_12_13/build/` is created; no network, no third-party
package; every script has `--timeout` seconds enforced by `signal.alarm`, default 3600 or
less; this host has no `timeout` binary):

```
for n in 12 10 13; do
  python3 -B -I gen_n10_12_13/compile.py  --n $n --jobs 8 --timeout 3600
  python3 -B -I gen_n10_12_13/emulate.py  --n $n --jobs 8 --timeout 3600
  python3 -B -I gen_n10_12_13/diffgate.py --n $n --jobs 8 --timeout 3600
  python3 -B -I gen_n10_12_13/tamper.py   --n $n --timeout 3600
done
python3 -B -I gen_n10_12_13/widths.py   --timeout 600
python3 -B -I gen_n10_12_13/algebra.py  --timeout 600
python3 -B -I gen_n10_12_13/nogood.py   --sample 10000 --timeout 3600
python3 -B -I gen_n10_12_13/minimize.py --sample 2000 --timeout 1800
# sliced projection
for n in 12 10 13; do
  python3 -B -I gen_n10_12_13/compile.py  --n $n --slice --tag _sliced --jobs 8 --timeout 3600
  python3 -B -I gen_n10_12_13/emulate.py  --n $n --tag _sliced --jobs 8 --timeout 3600
  python3 -B -I gen_n10_12_13/diffgate.py --n $n --tag _sliced --jobs 8 --timeout 3600
done
```

Exit status 0 means the script's own verdict is ACCEPT / PASS.

## 10. Runtimes (wall, final clean run, 8 worker processes)

| step | n = 12 | n = 10 | n = 13 |
| :-- | :-- | :-- | :-- |
| `compile.py` | 3.5 s | 31.6 s | 312.7 s (peak RSS 1.89 GB) |
| `emulate.py` | 1.4 s | 4.3 s | 32.9 s |
| `diffgate.py` | 3.2 s | 28.2 s | 302.3 s |
| `tamper.py` | 1.6 s | 1.4 s | 21.9 s |
| sliced: compile / emulate / diffgate | ≈ 5 / 1 / 3 s | 35.4 / 4 / 24 s | 331.6 / 44.7 / 297.2 s |

`algebra.py` 7 s; `widths.py` 4 s; `nogood.py` 201 s (2.3 GB RSS); `minimize.py` 189 s.
Certificate SHA-256 (gz): n = 12 `175e8867…324002`, n = 10 `696c8bcd…7f67aa`,
n = 13 `f7f7a748…5e658c` (recorded in `results/n*_compile_stats.json`).
