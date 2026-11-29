# Project 103 — Erdős Problem #103

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research on **Erdős Problem #103** (multiplicity of incongruent diameter-minimizing unit-separated point sets in $\mathbb{R}^2$), combining computational optimization (Python / SciPy / OR-Tools / SymPy) and formal verification (**Lean 4 `v4.33.1` + Mathlib**).

## Problem Statement

Let $A \subset \mathbb{R}^2$ be a set of $n$ points with minimum pairwise distance $\ge 1$, and let $D(n)$ be the minimum possible diameter $\operatorname{diam}(A)$ over all such $n$-point sets.

Let $h(n)$ count the number of pairwise **incongruent** (not related by a planar isometry) $n$-point sets $A \subset \mathbb{R}^2$ achieving minimum diameter $D(n)$ with pairwise distance $\ge 1$.

- **Main conjecture (`erdos_103`):** Is it true that $h(n) \to \infty$ as $n \to \infty$?
- **Weaker open question (`erdos_103.variants.two_le`):** Is $h(n) \ge 2$ for all sufficiently large $n$?

Formalization matches Google DeepMind's [`FormalConjectures/ErdosProblems/103.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/103.lean) (`leanprover/lean4:v4.33.1`).

## Repository Layout

- `AGENTS.md` & `docs/RESEARCH_PROTOCOL.md` — Mandatory research operating protocol (Abduction-First debates via Carbon High, Independent Numerical Verification via Opus 5.5)
- `Erdos103/` — Lean 4 definitions and verified (`sorry`-free) proofs matching DeepMind `103.lean`
- `experiments/` — Python (`uv`) optimization, circle-packing / minimum-diameter search, and exact congruence/diameter verifiers
- `docs/` — Literature review, live status snapshots, abduction debate logs, and verification audits

## Getting Started (Lean 4)

```bash
# Fetch pre-built Mathlib cache
lake exe cache get

# Verify all Lean 4 modules compile without errors
lake build
```

## Getting Started (Python Experiments)

```bash
cd experiments
uv sync
uv run pytest
```
