# Decision 017: Lean 4 Formalization Architecture & Milestones for `n = 10, 12, 13`

- **Date (UTC):** 2026-12-11
- **Source Debate:** [011-lean4-n10-12-13-formalization-abduction.md](../debates/011-lean4-n10-12-13-formalization-abduction.md) (Round 1, converged after Stage 2)
- **Lead:** Claude Code Opus 5.5 `xhigh`
- **Pinned base:** `b5a3672` on `research/n10-12-13-lean4`
- **Status of all execution outputs:** `[L-PROBE]` until `lake build` (0 `sorry`, 0 `native_decide`, axioms ⊆ `{propext, Quot.sound, Classical.choice}`) + independent debate-isolated `L3 xhigh` audit.

---

## 1. Target Statements (headline only)

Over the canonical `Erdos103` definitions (`Plane`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`, `minDiam`), restated verbatim in pure-Mathlib Challenge files:

- `n = 12`: `minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3)` and `h 12 = 1`.
- `n = 10`, `n = 13`: `∃ z, P_n z = 0 ∧ lo ≤ z ∧ z ≤ hi ∧ (∀ w ∈ [lo, hi], P_n w = 0 → w = z) ∧ minDiam n = Real.sqrt z`, and `h n = 1`, with `P_n` written out as an explicit integer polynomial and `[lo, hi]` the published rational bracket.
- Out of scope for the headline entries (optional addenda only): irreducibility of `P_n`, real-root counts, symmetry groups, chirality, `#K_3` counts.

## 2. Converged Architecture

1. **Library layout:** a shared core library `N101213Core/` (size-generic real-side theory, VM definition and soundness, algebra helpers) plus per-size instance libraries `N12Cert/`, `N10Cert/`, `N13Cert/` (generated data shards, size-specific algebra, Challenge/Solution). Python generator, emulator and measurements in `gen_n10_12_13/`. All frozen paths stay byte-identical (`N11Gate2/`, `Erdos103/`, `paper_n11/`, `paper_n10_12_13/`, `proofs/n1{0,1,2,3}_exact/`, `research/seals/007..009`). Reading or importing the frozen libraries is allowed; editing them is not.
2. **Real-side global theorem (size-generic):** every minimiser normalizes (diameter pair → `(0,0)`, `(U,0)`, integer-scaled coordinates, pair distances² in `[s*, U²]` with `s* ≥ L_n` once `D(n)² ≤ z_n*` is known from the explicit candidate). Synthesis by **maximising the rattler count `z0`** over minimisers, using an isometry/relabeling-invariant definition. Three branches at a `"C"` box: (a) another minimiser with strictly larger `z0`; (b) the moved anchor was the only diameter pair → the diameter drops → contradiction with minimality; (c) reaching an `"L"` box → equality to the frame. `"I"`/`"F"` boxes are empty. The cone candidate rule is box-only (`S_max(B) = min reach²`; verified in the reference verifier).
3. **Lemma 3.1 (equality-forcing, generic):** one parametric theorem over `(k, edge list, q_e ∈ {8,2,0}, integer weights, W, rational enclosures Q_f*, R_f)`; conclusion `q = q_f*` **and** `u* = u_n*` (scale recovery, giving `D(n)² = z_n*` and congruence). The per-frame rational inequality `E_v + (R_f/W)·Σ q_e w_{v,e} < 1` is discharged by kernel computation (6 + 5 + 6 = 17 frames).
4. **Exact algebra without fixed-point theorems:** `n = 12` via explicit `a + b√3` coordinates. `n = 10, 13` via the explicit RUR realization at the real root `z_n*`, with root existence from a rational sign change (IVT) and uniqueness in the bracket from `P_n' ≠ 0` on the bracket, active-edge identities checked as integer polynomial identities with generator-supplied quotient witnesses, inactive-pair bounds and `q_f* ∈ Q_f*` by rational interval evaluation on the tight bracket. Krawczyk boxes are used only as rational enclosure data.
5. **Replay VM:** Nat-only, witness-carrying (no in-kernel square roots or division), recursor dispatch on hot paths, balanced code trees, chunks budgeted by **words** per theorem, inductive covering predicate for delegation, and an operand layout widened for `n = 13` (`|cut|` up to 29 bits; shifted coordinates need ≥ 30 bits). The VM is generic in `n` unless the M1 paired measurement shows generic/specialized > 2×.
6. **Root layer:** a kernel-checked prefix DFS that reproduces the certificate's exact root boxes (raw cell boxes for n = 10, 12; per-depth witnessed 2-sweep for n = 13), so every frozen certificate subtree transfers unchanged. Only sound pruning: dead prefixes, symmetry pruning only when irreparable, full-clique `min_lex` check at the leaves. Nogood sharing is optional and gated on M0(c).
7. **Order:** n = 12 vertical slice → n = 10 → n = 13. M0 and M1 measurements run first, in parallel with the generic real-side core (M2).

## 3. Milestones and Pre-Registered Acceptance Gates

| ID | Scope | Owner | Acceptance gate |
| :--- | :--- | :--- | :--- |
| **M0** | Generator + independent Python emulator of the new VM; operand-width table; `P_n'` sign on published brackets; RUR quotient witnesses; n = 13 root-layer DFS node and word projection; projected words per size | Fable 5.2 high (W1) | 0 leaf-decision mismatches vs the reference verifier on 100 % of n = 12, 10, 13; n = 13 root boxes bit-identical (132,528); every encoded operand within its field; `P_n' ≠ 0` proved by interval on both brackets; word projections reported |
| **M1** | Kernel cost spike (VM without soundness): n = 12 full, 2 % stratified n = 13, paired generic-vs-specialized on one word-heavy n = 13 fragment, n = 11 calibration | Fable 5.2 high | leanchecker-paranoid j=1 per-word time ≤ 2× the n = 11 baseline (0.21–0.31 ms/word); per-theorem RSS within 1.5× the 111–248 KiB/word law; projected n = 13 comparator ≤ 120 min and peak RSS ≤ 5.5 GiB |
| **M2** | Generic real-side core: normalization, `z0` synthesis (three branches), Lemma 3.1 equality form with scale recovery, interval/FBBT narrowing, Farkas and cone soundness, V4 transport, `h = 1` closure from "every minimiser ≅ S*" + "S* is a minimiser" | Fable 5.2 high (W2) | `lake build` clean; 0 `sorry`; axioms exactly the three standard ones; L3 statement-fidelity audit |
| **M3** | n = 12 vertical slice: Q(√3) realization, 6 frames, shards, `N12Cert` Challenge/Solution | Fable 5.2 high | `lake comparator --paranoid` (6 kernels) PASS; `#print axioms` clean; L3 PASS |
| **M4** | n = 10: P10 isolation, RUR realization, 5 frames, shards | Fable 5.2 high | as M3 |
| **M5** | n = 13: 4×9 grid, `U = 9·2^25`, 2-sweep root layer, 6 frames, shards | Fable 5.2 high | as M3; comparator ≤ 120 min, peak RSS ≤ 5.5 GiB |
| **M6** | Packaging: `palomar-preflight` Stage A + Stage B; Zenodo | Lead + L3 | per-size vs combined registry entry and the registry resource ceilings are **user decisions** before M6 |

## 4. Execution Declaration

**Execution owner: Fable 5.2 high (workers) — M0 (generator/emulator/measurements, `gen_n10_12_13/`) and M2 (generic real-side core, `N101213Core/` + `lakefile.toml` entry), in two isolated child worktrees; Lead integrates; every milestone goes to a physically separate, debate-isolated Opus 5.5 `xhigh` L3 verifier.**
