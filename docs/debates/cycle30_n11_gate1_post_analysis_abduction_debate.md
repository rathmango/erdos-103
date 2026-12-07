# Cycle 30 — Gate 1 Post-Benchmark Abduction Debate (`n = 11` Lean 4 Real-Kernel Scaling)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1`
- **Protocol:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` Rule 1)
- **Partner:** Fresh uncontaminated Carbon High (`antigravity / gemini-4-carbon-high`, `keptOpen=true`)
  - Stage 1 Dispatch ID: `ctx_5fdb77e95068` (`task_6fe3496c63af`)
  - Stage 2 Follow-up Dispatch ID: `ctx_ceda95ee3580` (`task_136d01943620`)
- **Independent `L3` Audit (strictly separate, unexposed to this debate):** `Claude Code Opus xhigh` (`ctx_7b8059d70e0f`, logged in `docs/verifications/gate1_n11_lean4_benchmark.md`)

---

## 1. Stage 1 — Raw-Facts-Only Unanchored Prompt Sent to Carbon High (`ctx_5fdb77e95068`)

Only verified raw measurements from Gate 1 (`P0a`, `P0bInit`, `P0bMathlib`, `M1`, `M2`, `M3_A3_QtrChunked4` vs `QtrMono`, `M3_A3_Chunked16`, `M3_A2_005pct`, `M3RootsSample`, official `lake comparator --paranoid`, `T1–T7` + `#print axioms`) and the pre-registered Debate 2 Two-Tier thresholds were provided. Zero Lead verdicts, zero proposed pivots, and zero mechanism hints were included.

## 2. Stage 1 — Partner-Originated Unanchored Forensics & Competing Hypotheses (`H0–H5`)

Carbon High independently derived four quantitative diagnoses and six competing hypotheses from first principles:

1. **Stratified Sample Skew:** `M3_A3_Chunked16` (`16,813` nodes) over-sampled cheap interval leaves (`1.41x`) and under-sampled Farkas leaves (`1.109x`), Cone leaves (`2.041x`), and `A3` steps (`1.095x`), pushing composition-adjusted verbatim `M3_A3` projections to `~705 MiB` `.lean`, `~1,730 MiB` (`31.5M` DAG lines) `.ndjson`, `~395 min` `leanchecker-paranoid` (`+roots`), and `~350 min` `lean4lean`. *(Note: independent full-tree replay by `L3` Opus `xhigh` subsequently measured exact full-tree `A3` emission at `600.2 MiB` `.lean`, `~1.41 GiB` `.ndjson`, and `38.95M` live steps; both agree unambiguously on `NO-GO`.)*
2. **Two-Term Peak-RSS Physical Law:**
   $$\mathrm{RSS}_{\mathrm{peak}} \approx \mathrm{RSS}_{\mathrm{static\_DAG}}(\text{full } .ndjson) + N_{\mathrm{active\_threads}} \times \mathrm{RSS}_{\mathrm{arena}}(\text{single theorem work})$$
   Explains why official `lake comparator --paranoid` (which invokes `con-leche` without `--jobs`, defaulting to all `14+` hardware threads) succeeded on 4 chunks (`23.17 GiB`) but swap-thrashed past `48 GiB` on 16 chunks of `1,051` nodes each.
3. **Single-Core Additive Lower-Bound Proof:** Even with `0.0s` tree/state overhead, isolated `M1+M2+Roots` components on the unpruned frozen certificate establish a **`130.3 min`** single-core floor on `leanchecker-paranoid` (with `467,159` Farkas leaves alone requiring `31.0 min > 25 min` GO cap).
4. **Six Competing Hypotheses (`H0–H5`):**
   - **`H0` (Null / Skeptical):** Full end-to-end 6-kernel `rfl` of the $n=11$ proof tree is infeasible within Gate 1 GO (`<= 25 min` `leanchecker`) and high-risk on `16 GiB` hosted CI.
   - **`H1` (AST-Free Flat Bytecode Stack-VM + `(3×4×4)` `State11` + `50`-Node Micro-Chunks + Streaming Roots):** Fixes `.ndjson` DAG explosion (`>20x` line reduction) and `comparator` RSS (`<= 5.5 GiB`), but lands only in borderline `PIVOT` (`~105–125 min` `leanchecker`) on the unpruned tree.
   - **`H2` (Offline Slack-Aware Unsat-Core Slicing + Clamped Splits + Delta Witnesses + Quantized Shared Farkas Rays):** Exploits leaf slack (`>= 1`) instead of bit-exact intermediate box parity; predicts `3x–5x` step cut (`-> ~65–110 MiB` `.lean`, `~40–52 min` `leanchecker`).
   - **`H3` (Offline Geometric Tree Surgery & Heavy-Tail Collar Collapse):** Predicts the `1.68M`-node tree is dominated by deep non-convex collars around the 6 rigid frames, collapsible `4x–8x` via ancestor ray hoisting, midpoint vertex-aggregated Farkas, and widened Lemma 3.1 basins -> **Full 6-Kernel `GO`**.
   - **`H4` (Certificate-Level DAG Sharing / Pre-Verified Vertex Functionals):** Deduplicates shared quantized Farkas rays into 11-vertex unboxed linear functionals (`3x–5x` faster Farkas evaluation).
   - **`H5` (Two-Layer Conditional / Sharded Contingency):** Analytic Reduction Core (`Artifact A`) + `K` sharded certificates (`Artifact B`), honestly noting Palomar classifies conditional theorems separately from unconditional solutions.

---

## 3. New Read-Only Measurement (`F1` Lorenz Curve & Depth Histogram on `n11_certificate.json.gz`)

Executed strictly read-only on `proofs/n11_exact/n11_certificate.json.gz` between Stage 1 and Stage 2:

| Top-$K$ Nontrivial Roots (of `3,949`) | Cumulative Nontrivial Nodes (`1,606,449` total) | Share of Nodes | Cumulative Farkas Leaves (`467,159` total) | Share of Farkas |
|---:|---:|---:|---:|---:|
| Top `1` (root `23791`, 8 local leaves) | `294,739` | `18.3%` | `97,840` | `20.9%` |
| Top `5` (4 of 5 are local-rigidity roots) | `674,275` | `42.0%` | `225,299` | `48.2%` |
| Top `10` | `856,642` | `53.3%` | `282,128` | `60.4%` |
| Top `25` | `1,135,209` | `70.7%` | `363,300` | `77.8%` |
| Top `50` | `1,277,304` | `79.5%` | `399,792` | `85.6%` |
| Top `100` | `1,400,650` | `87.2%` | `430,896` | `92.2%` |
| Top `200` | `1,494,212` | `93.0%` | `451,404` | `96.6%` |

Depth distribution of nontrivial nodes: `d = 0..10` (`9.5%` nodes, `3.4%` Farkas), `d = 11..20` (`28.0%` nodes, `20.4%` Farkas), **`d = 21..30` (`40.0%` nodes, `42.8%` Farkas)**, **`d = 31..45` (`22.2%` nodes, `32.6%` Farkas)**, `d = 46..66` (`0.4%` nodes, `0.7%` Farkas, `49/52` Local leaves). Combined `d >= 21` accounts for **`62.6%` of all nontrivial nodes and `76.1%` of all Farkas leaves**.

---

## 4. Stage 2 — Lead Cross-Challenges & Carbon High Synthesis (`ctx_ceda95ee3580`)

### Four Lead Cross-Challenges & Converged Resolutions
1. **Challenge 1 (`Word960` vs `Word240`/`Word60-blk16` BigNat division penalty):**
   - *Resolution:* Challenge 1 accepted. Once `H2+H3` compresses the binary payload, `Word960`'s multi-limb `Nat.div`/`Nat.mod` penalty (`2.3x` slower in `M1`) is strictly dominated by `Word240` (`4×60b`, only 3 small splits) or `Word60-blk16` (zero BigNat splits). All three widths should be tested head-to-head in `G1.5-D`.
2. **Challenge 2 (`28`-Cell Prefix-Tree Root Exclusion vs Enumerating All `75,790` Roots):**
   - *Resolution:* Adopted as `G1.5-A`. Unassigned points hold `[-U, U]`, so refuting an infeasible `k`-cell prefix (`k = 2..7`) by `A3 + Empty/Cone1/Farkas` is unconditionally sound and prunes thousands of depth-0 tuples at once. Adding a `3`-bit symmetry witness `OP_NONCANON g` avoids $8$-way symmetry checks inside Lean.
3. **Challenge 3 (Strict Artifact Firewall, Amdahl Cap on Top `100–200` Roots, and Zero-Calculus TCB Red Line):**
   - *Resolution:* `paper_n11/`, `proofs/n11_exact/`, Zenodo `24939551`, and DCG `DCGE-S-26-00602` remain 100% bit-frozen. By Amdahl's Law, targeting Top `100–200` roots caps whole-tree compression at `~6x–12x` (not `50x`), which is already sufficient for Full 6-Kernel `GO`. **Hard TCB Red Line:** Do NOT formalize multivariate Krawczyk/calculus (`2,000–4,000` LOC); allow ONLY two zero-calculus elementary algebraic upgrades (`<= 100` LOC `ring` / `Finset.sum` total):
     - **Upgrade A (Midpoint Vertex-Aggregated Farkas):** Sum linear gradients $C_i = 2\sum_j \pm(w_{ij}-u_{ij})(m_i-m_j)$ per vertex $i \in \{1..11\}$ before applying box radii, drop $-u_{ij}\|\delta_i-\delta_j\|^2 \le 0$ via `sq_nonneg`, bound $+w_{ij}\|\delta_i-\delta_j\|^2$ via radii sums. Cancels opposite edge gradients at KKT frames ($O(w) \to O(w^2)$) and evaluates in 11 vertex steps.
     - **Upgrade B (Componentwise Integer-Matrix Widened Lemma 3.1 `R_f` + Adjacent-Cell Inclusion):** Replace scalar norm bounds in Lemma 3.1 with row-by-row precomputed integer approximate inverse $M \approx J(p^*)^{-1}$ applied to any $B \subset B(p^*, R_f)$ regardless of whether $p^* \in B$ (collapsing both the 10 local roots AND Type-I Grid-B cell-boundary neighbor roots).
4. **Challenge 4 (Gate 1 Verdict & Opportunity Cost: Immediate `H0` vs 1-Day Gate 1.5 Kill-Switch):**
   - *Converged Gate 1 Verdict:* **Unambiguous `NO-GO` on verbatim replay of the frozen `1.68M`-node trace.**
   - *Converged Strategic Recommendation:* Present the user with an honest choice between **(a) Immediate Hard Stop (`H0`)** (pivot to Palomar Analytic Reduction Core / $n=10$ / $n=12$) and **(b) Strictly Timeboxed 1-Day Gate 1.5 Kill-Switch (`G1.5-A..D`)** testing whether zero-calculus collar collapse + unsat-core slicing + prefix-tree root exclusion + micro-chunked Stack-VM hits Full 6-Kernel `GO` (`Farkas <= 80k`, `A3 steps <= 5M`, `.lean <= 120 MiB`, `leanchecker <= 25 min`, `comparator` RSS `<= 4.0 GiB`), with a hard automatic kill trigger back to `H0` if `Farkas > 120k`, `A3 steps > 12M`, `leanchecker > 40 min`, or `> 300` LOC new analysis TCB is required.
