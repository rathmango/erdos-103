# Decision 015 — CPU-Direct Exact Global Optimality & Uniqueness Track (`n = 12`, `n = 10`, and Gate 0 for `n = 13`)

- **Date:** 2026-12-09
- **Branch:** `research/103-gpu`
- **Basis:** Verified Phase 0 CPU Gates (`C063`–`C066` `[V]`, `research/audits/021-phase0-cpu-l3-closure-audit.md`), Colab `T4` real-CUDA run (`C067` `[L-PROBE]`), User Directive (prioritize CPU-direct `n = 12` & `n = 10` breakthroughs while Colab A100/H100 is regionally unavailable), and converged Two-Stage Abduction `research/debates/009-post-phase0-cpu-direct-n12-n10-abduction.md`.

## Decision

1. **Execute Gate 0 (`~3 min` local 18-core M5 Pro CPU, `0` Colab CUs) before sealing `Spec 008`:**
   - Independently verify full-orbit $V_4$ `min_lex` canonical root counts vs. `75,114` (`n = 12`) and `61,726` (`n = 10`), ruling out any even-$k$ (`ucnt == k/2`) discrepancy.
   - Run full un-capped `n = 10` (closing all `99` hard roots) and full un-capped `n = 12` at $U = 2^{25}$, verifying `0` unresolved unit-width boxes and confirming every surviving local leaf sits strictly inside its certified Lemma 3.1 radius $R_f$.
   - Run a 1-shot `500`-leaf Layer-1 B&B census on `n = 13`'s `132,528` `4x9` post-2-sweep $V_4$ roots (`< 5M` leaves -> include `n = 13` in CPU-direct certification batch; `>= 20M` leaves -> defer `n = 13`).
   - Run a time-boxed (`<= 5 min`) high-precision Newton + LLL/PSLQ minimal-polynomial probe for $D(10)^2$ ($\deg \le 24$).
2. **Seal `Spec 008` & Execute Milestone 1 (`n = 12` First, `n = 10` Second):**
   - Lock all four Stage 2 soundness/completeness invariants: normalization-by-$\operatorname{diam}(A)$ reduction, single-root square-root-free frame congruence (`\mathbb{Q}(\sqrt{3})` for `n = 12`; quadratic unit-vector propagation from frame `0` Krawczyk box for `n = 10`), interval-tolerant Lemma 3.1 (`qf \in \{8, 2, 0\}` + outward $Q_f^*$ endpoint containment + explicit `(f, g, pi)`), and full-orbit $V_4$ `min_lex` canonicality.
   - Independently audit every certificate with both a zero-dependency Python Layer-1 verifier and `L3 xhigh` (`claude:opus-xhigh` or `codex:gpt-6.2-sol-xhigh` fallback).
3. **Proceed to Milestone 2 (Lean 4 Formalization in `Erdos103/`)** once Milestone 1 passes `L3 xhigh` `[V]`, keeping all frozen `n = 11` files and `Spec 007 v11` sealed files strictly untouched.
4. **Defer Colab GPU Shootout (`Probe 0.4a` 1-line CUDA init fix + Audit `021` 3 GPU-launcher items)** until off-peak `A100/H100` stock recovers after Milestone 1 is locked `[V]`.
