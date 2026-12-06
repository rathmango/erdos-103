# Debate 003: Post-Cycle 29 & Huang (2026) Re-Evaluation — Blind Two-Stage Abduction (`I3`)

- Date (UTC): 2026-12-06T12:40Z
- Trigger: `I3.a` — Research resumption after Cycle 29 pause (`fd6a7d8`) triggered by new external paper Huang (2026, `hexagon:2612.00404v1`, `doi:10.5281/zenodo.24814202`) independently audited by `L3` (`research/audits/004-huang2026-l3-audit.md`, `C026`–`C028`).
- Roles (`I2.b`, `I3.b`):
  - Proposer: `roles.proposer` (blind Round-1 slate frozen in `scratch/cycle30_r1_proposer.md`, SHA-256 `17681ab19c3599e7a3fe55d6705522399d762e469b1336524d7ade5a34389d7a`, BEFORE launching Abductor).
  - Abductor: `roles.abductor` (fresh, uncontaminated `L2` session; zero prior Cycle 28–29 debate history; zero Palomar editorial framing; strictly raw-facts-only brief `scratch/cycle30_r1_brief.md`, SHA-256 `a4140474a2f925d9da8b881a6bf7019397fd280302ee463d1d83625a7bd0ca20`).
  - Verifier (`L3` — `roles.verifier`): **100% excluded** from this debate (`I2.b`).

## 1. Raw Facts Provided in Stage 1 (Zero Anchoring, Zero Option Menu)

- Ultimate mathematical goal: genuine substantial progress on Erdős Problem #103 itself (`h(n) -> ∞`, `limsup h(n) = ∞`, `∃^∞ n, h(n) >= 2`, certifying a single `n >= 9` with `h(n) >= 2`, exact `D(n)` for `n >= 10`, or sharp unconditional `c_n` asymptotics) — explicitly ruling out conditional-theorem counting, Lean code volume, and heuristic numerical records as goals.
- Complete ledger inventory `C001`–`C028`: 58 `sorry`-free Lean 4 modules (`C001`, `C002`, `C007`, `C009`, `C016`), killed empirical dead-ends (`0/153` `π_0 >= 2` `C012`, `0/124` `m in {2,3}` `C014`, `0/42` chain glides `C006`, `-cos` Bragg fail `C013`, `506` vacancy increasing `n_mob` `13 -> 16` `C018`, `n >= 1165` Stiemke `t* = 0` `C020`), verified empirical observations & deductive–empirical disconnect (`C017`–`C019`, `C023`), holdout isolation (`N_CONFIRM` spent `confirm_peeks = 1`), and `L3`-audited Huang (2026) facts strictly split into `[V]` (`C026`) vs `[L]`/`[U]` (`C027`–`C028`).
- Explicit permission to abandon all prior approaches, propose radically new paradigms, or issue a negative continuation verdict.

## 2. Blind Round-1 Slates (Generated Independently)

### 2.1 Proposer Frozen Blind Round-1 Slate (`17681ab1...`)
- **`M1` (Exact Finite-`n` Breakthrough — `h(11) = ∞`):** Abandon large-`n` heuristics; attack `n = 11` (`Eleven.lean` `5 <= |ext| <= 8` + movable 11th point) via exact global B&B + 10-point core rigidity cylinder to prove the first certified `n >= 9` with `h(n) = ∞`. Risk: 18D combinatorial explosion (`1/D_11 < √2/4`).
- **`M2` (Indirect Asymptotic Existential Multiplicity):** Seek an unconditional counting / plateau / Morse / Maxwell–Laman paradox proving `∃^∞ n, h(n) >= 2` without exhibiting explicit minimisers. Risk: `D(n)` may be strictly increasing for all `n >= 9`; Maxwell window `[2n-3, 3n-c√n]` leaves `O(n)` slack.
- **`M3` (Asymptotic `c_n` Gap Closing):** Either push `liminf c_n` far above `1/250` via Reuleaux Bragg-parity constructions, or prove unconditional `limsup c_n < √3/2` via curved-boundary Oler excess. Risk: advances `D(n)` rather than `h(n)` directly.
- **`M4` (Skeptical / Negative Continuation Verdict):** Acknowledge fundamental algebraic/rigidity impasse on `h(n) -> ∞` + curse of dimensionality at `n >= 11`; avoid low-yield Cycle 30 unless a concrete breakthrough clears a sharp kill-test.

### 2.2 Abductor Unanchored Round-1 Slate (`H1`–`H5`)
- **First-Principles Structural Diagnosis:** For any rattler-free minimally stressed tensegrity circuit (`|E_1| + |E_D| = 2n - 2`, `d_f = 0`), `D^2` is an isolated root of an irreducible integer polynomial `P_G(z) ∈ Z[z]` (already degree 13 at `n = 9`, `C026`). Non-accidental equal-diameter ties require either (1) a proper subcore determining `D(n)` (rattler continuum, `h(n) = ∞`) or (2) exact zero-strain separator symmetry `ρ(∂K) = ∂K` locked to `A_2` by exact unit triangles (at least as hard as unsolved Erdős #99).
- **`H1` (Skeptical / Oscillation Diagnosis — `75–85%`):** Dual Algebraic-Transversality + Erdős-#99 Barrier blocks asymptotic `h(n) -> ∞`; uniform `lim h(n) = ∞` is plausibly **false** (`liminf h(n) = 1` at shell-commensurate jammed sizes vs `limsup h(n) = ∞` at rattler transition sizes, consistent with `h(1..9) = 1..1, ∞, 1` `[V]`/`[L]`). Terminate all large-`n` `N_DEV` optimization and conditional lemma-building immediately.
- **`H2` (Subcore-Projected Compiled B&B for `D(11)` & `h(11) = ∞` — `35–45%` initial):** Bypass failure of 11-point Lemma 3.1 (rattler `d_f >= 2`) via monotone projection `diam(B_10 ∪ {p_11}) >= diam(B_10)`, pruning the entire cylinder `B_{R_10}(B_10*) × R^2` using 10-point positive-spanning rigidity alone, plus `Eleven.lean` hull bounds.
- **`H3` (Unconditional Strict Sharpening `limsup c_n <= √3/2 - κ_0`, `κ_0 > 0` — `50–65%`):** Nye–Burgers curvature-vs-staircase tradeoff on Oler's deficit using Hurwitz–Blaschke annular circularity and bulk hexagonal crystallinity.
- **`H4` (Reuleaux `m = 3` Bragg-Parity Theory — `60–75%`):** Upgrade `liminf c_n >= 0.10` (`>= 25x` jump over `1/250`), analytically derive the period-`√3` Bragg law (`C019`), and refute open LG / twin candidates at `n ∈ {37, 48, 55, 61, 91}`.
- **`H5` (2-Sorted Cyclic-Hull + `S_{n-b}`-Symmetrized Cayley–Menger Moment-SOS — `10–20%`):** Non-spatial SDP lower bounds for `n ∈ [10, 19]`.

## 3. Stage 2 Cross-Examination & Synthesis

1. **Critique of `H2`/`M1` (`n = 11` B&B):**
   - Because `1/D_11 ≈ 0.34874 < √2/4 ≈ 0.35355`, Huang's `4×8` grid fails at `n = 11`; `5×10` inflates initial boxes `160x–470x` in 18D, and non-local 10-point subconfigurations drop to `D(10) ≈ 2.7773 < D(11)`.
   - Crucially, standard-axiom Lean 4 kernel reduction (without `native_decide`) hits practical limits around `~10^5` leaves (even Huang's `27,132`-leaf `n = 9` proof used Python rather than end-to-end Lean).
   - Both sides converged: downgrade `H2` to `10–15%` (standard-axiom Lean) / `20–30%` (external C/Rust B&B), and **kill** any standalone from-scratch `n = 9` rebuild (wait for Zenodo recovery to audit `ppl083_verify.py`).
2. **Critique of `H3` (`limsup c_n <= √3/2 - κ_0`):**
   - Using Groemer/Molnár truncated Voronoi cells (`Area(V_x) - √3/2 >= 0` with quadratic stability around regular hexagons), all four adversarial geometric loopholes close: (i) `O(1)` non-triangular skin pays `Θ(D)` orientation mismatch; (ii) concentric unit-spaced rings suffer monotonic tangential phase drift `π√3 ≈ 5.44`, pushing Ring-1 radial separation `>= 0.968 > √3/2` on half the perimeter (`Θ(D)` loss in Ring 1 alone); (iii) dilated shells to depth `W <= R/2` pay `Θ(W^2)` or `Θ(R - W)` interface mismatch; (iv) `6M` radial flat grains of tilt `π/(3M)` obey the **Read–Shockley conservation invariant** `6M · Θ(W/M) = 2π W = Θ(D)` independent of `M`.
   - **Honest scope boundary:** `H3` is a high-value unconditional theorem on `D(n)` (`55–65%` Lean-tractable), **not** a theorem on `h(n)`. Pursuing it requires explicit PI approval as a scope pivot.
3. **Explicit Stage 2 KILL List:**
   - **KILLED:** All large-`n` `N_DEV` heuristic optimization & conditional multiplicity lemma-building.
   - **KILLED:** `M2` (indirect asymptotic multiplicity — Morse counts all critical levels, integer steps jump phase crossings, `(60°+ε)`-rhombic meshes & 6-sector packings block local degree/stress contradictions, Stiemke fold roots have multiplicity 1).
   - **KILLED:** `H5` (Cayley–Menger SOS — `S_{n-b}` moment averaging + dropping rank-2 guarantees strict lower-bound relaxation gaps).
   - **KILLED:** `H4` (`liminf c_n >= 0.10` & LG/twin refutations — incremental constant improvement / negative cleanup below PI's substantial-progress bar).
   - **KILLED:** Standalone from-scratch `n = 9` B&B rebuild (wait for Zenodo recovery).

## 4. Converged Strategic Ranking & Recommended Next Gate

1. **Rank 1 — `H1`/`M4` (`80–85%`):** Dual Algebraic-Transversality + Erdős-#99 Barrier & plausible oscillation (`liminf h(n) = 1`, `limsup h(n) = ∞`). Default recommendation under strict Erdős #103 mandate: halt/pause active cycles cleanly once any cheap `H2` falsification finishes (and replay Huang's Zenodo supplement when Zenodo recovers).
2. **Rank 2 — `H3` (`55–65%`, conditional on explicit PI scope pivot):** Unconditional standard-axiom Lean 4 proof of `limsup c_n <= √3/2 - κ_0` (`κ_0 > 0`), breaking Oler's 1961 ceiling.
3. **Rank 3 — `H2`/`M1` (`10–15%` Lean / `20–30%` external):** Only remaining direct shot at proving a new `h(n) >= 2` (`n = 11`, `h(11) = ∞`); recommended ONLY as a strictly capped `< 45 min` kill-test (Gate 1A: 10-point subcore `R_10 > 0`, `B_ε(p_11*) ⊂ F_1`, plus `n = 10, 12` rigidity oscillation check; Gate 1B: hull-constrained Knuth tree-size estimate `<= 10^5` leaves for Lean, hard KILL above).
