# Decision 018: Covering-Proof Workload for `n = 10, 12, 13` — Exact n = 12 Pilot, Regenerated n = 10/13 Trees

- **Date (UTC):** 2026-12-11
- **Source Debate:** [012-lean4-n10-12-13-word-volume-abduction.md](../debates/012-lean4-n10-12-13-word-volume-abduction.md) (Round 2, converged after Stage 2)
- **Amends:** [Decision 017](017-lean4-n10-12-13-formalization-architecture.md) items 2.5–2.6 (replay VM, root layer) and milestones M1, M4, M5. Everything else in Decision 017 stands.
- **Lead:** Claude Code Opus 5.5 `xhigh`
- **Pinned base:** `40775c5` on `research/n10-12-13-lean4`
- **Status of all execution outputs:** `[L-PROBE]` until built, measured and independently audited (debate-isolated `L3 xhigh`).

---

## 1. Facts this decision rests on

- M0 exact replay (ledger C074, emulator totals re-run by the Lead): 3,402,562 / 16,399,358 / 115,795,393 words; 27–45 words per replayed node; narrowing words 88–96 % of tree words.
- The Decision 017 projection divided n = 11 Lean words by n = 11 *paper-certificate* nodes. The n = 11 Lean replay executes ≈ 42 K split words in total, fewer than the single largest n = 11 paper tree (147,369 splits); its words per replayed node were of the same order as M0's (Debate 012 §4.2).
- n = 13 heavy tail: the 337 roots above p99 hold 52.4 % of tree words (Debate 012 §4.2).
- At the n = 11 kernel rate, n = 10 exact replay needs ≈ 245 min of comparator time and n = 13 ≈ 29 h; n = 12 ≈ 51 min.

## 2. Decision

1. **n = 12: exact replay.** The M0 ISA and compiled program (3,402,562 words, root boxes = raw cell boxes) are used unchanged. n = 12 is the first kernel measurement of the new ISA.
2. **n = 10 and n = 13: regenerated covering trees.** The covering hypothesis is discharged by trees re-derived with a kernel-word objective instead of the paper trees. The generator may only emit terminals covered by the proved leaf rules (interval/FBBT witness steps, one-pair emptiness, split, Farkas, cone, local). Mechanisms: (a) lazy narrowing: keep a witness step only if removing it breaks a descendant terminal, with downstream witnesses recomputed, and hoist kept steps to the highest valid ancestor; (b) terminal-first collapse: try to close a node outright (FBBT to fixpoint, re-optimised Farkas, cone) before splitting, with cuts chosen by word lookahead.
3. **n = 13 root layer: core table.** Depth-0 refutations come from a table of cell-subset cores (iterated FBBT), each proved once, reused by box inclusion and V4 transport. The prefix walk checks containment only.
4. **Reuse is restricted to infeasibility.** Partial-configuration reuse (cores, any subsumption opcode) is allowed only for interval/Farkas infeasibility. Cone and local leaves are checked on complete labelled configurations.
5. **Accounting rules.** Every budget counts shared bodies once and every call site, and prices prefix/mask work in matched kernel time. No n = 10/13 design may re-emit every original Farkas term (5.29 M at n = 13), cone word (5.23 M) or split-node word (31.2 M).
6. **Soundness evidence for regenerated trees** (node-by-node comparison with the reference no longer applies): independent-emulator acceptance; root-box cover conservation (every root-layer box has a chunk; leaves = roots + splits); every regenerated Farkas, cone and local leaf re-accepted by the unmodified reference leaf functions on its own box; at least 10 tamper mutations rejected per size.
7. **Dropped:** n = 10 direct replay; replay-derived in-tree projection as a node-count lever (kept only if G1 shows entry-bound hits or a median lemma support of at most 6 points); the multiplicative savings forecast.

## 3. Milestones and Pre-Registered Gates (supersede Decision 017 M1, M4, M5)

| ID | Scope | Owner | Gate |
| :--- | :--- | :--- | :--- |
| **M0b** | Offline regenerator + core table in `gen_n10_12_13/` (no Lean). Measured arms on identical inputs: collapse alone, deletion alone, both, and (if any lemma reuse is used) reuse vs inline | Fable 5.2 high (W1) | **G1** heaviest n = 13 root (1,801,948 exact words): regenerated and emulator-accepted at **≤ 90,000 words → pass**; **≥ 360,000 → stop: n = 13 needs a human reframe**; in between → G2 decides. Also log lemma entry-bound / post-pass hits and median support. **G2** stratified n = 13 projection (all 337 roots above p99, 300 from p90–p99, 300 below p90, stratum-weighted, 95 % interval): tree words **≤ 3.8 M → GO**; 3.8–6.8 M → GO only with core/in-tree reuse; **> 6.8 M → reframe**. n = 10 fully regenerated: **≤ 4.0 M words**. **G3** n = 13 core table: one emulator-checked refutation per referenced core (or a V4 transport lemma); core bodies + prefix walk **≤ 1.2 M word-equivalents**, using the prefix-visit price measured in M1 |
| **M1** | n = 12 exact-replay kernel pilot: Lean VM for the M0 ISA (Nat-only, recursor dispatch, balanced literal tree, word-budgeted chunk theorems, covering predicate), n = 12 shards, acceptance theorem; no soundness proof yet; plus a prefix-walk micro-benchmark on the n = 12 28-cell pool | Fable 5.2 high (new worker) | leanchecker-paranoid j=1 **≤ 0.62 ms/word**; `lake comparator --paranoid` (6 kernels) **≤ 120 min, peak RSS ≤ 5.5 GiB**; report the comparator-RSS-vs-words slope (with the n = 11 point), `.ndjson` size, cold build time, per-theorem RSS, and the kernel time of one prefix visit in word-equivalents |
| **M3** | n = 12 vertical slice: M3a (in flight: n = 12 algebra, 6 frames, M2 advisories) + VM soundness + V4 root cover + M1 shards + Challenge/Solution | Fable 5.2 high | as Decision 017 M3 |
| **M4** | n = 10 with regenerated trees | Fable 5.2 high | as M3; total ≤ 4.0 M words unless M1's measured rate allows more within 120 min / 5.5 GiB |
| **M5** | n = 13 with core-table root layer and regenerated trees | Fable 5.2 high | as M3; total ≤ 5.0 M words (root ≤ 1.2 M + trees ≤ 3.8 M), comparator ≤ 120 min, peak RSS ≤ 5.5 GiB |

The gates (120 min, 5.5 GiB, per-word ≤ 2×) are project gates. Registry ceilings and per-size vs combined registry entries remain **user decisions** before M6. A G1 or G2 failure is escalated to the user as a reframe decision (for example relaxed n = 13 gates, or a separate later n = 13 entry); it is not resolved by the Lead alone.

## 4. Execution Declaration

Execution owner: Fable 5.2 high (workers) — M0b regenerator and gates G1–G3 (W1, worktree `m0-gen`, `gen_n10_12_13/`) and M1 n = 12 kernel pilot (new worker in a new isolated worktree: new Lean VM + n = 12 shards); M3a continues on W2. Lead integrates; each milestone goes to a separate debate-isolated Opus 5.5 `xhigh` L3 audit.
