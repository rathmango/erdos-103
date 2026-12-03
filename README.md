# Erdős Problem #103 — Flagship Release (`flagship-v1.0.0`)

**Author:** Mingyu Jeong (Independent Researcher, South Korea)  
**ORCID:** `0009-0004-7781-2004` | **Email:** `rathmango9@gmail.com`  
**License:** Apache-2.0 | **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0`

This sanitized public release packages the consolidated 42-page *Discrete & Computational Geometry* flagship manuscript and curated 16-theorem Lean 4 formalization covering Cycles 13–27 (39 post-Paper-1 modules, 62,277 lines; 56 sorry-free `Erdos103/*.lean` modules total; 0/25 overlap with publicly live Companion Paper 1 [`PALOMAR-2026-11-30-000030`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=2)).

> **Open-Problem Status:** Erdős Problem #103 ($h(n) \to \infty$), $\limsup h(n) \ge 2$, eventual $h(n) \ge 2$, and exact values of $D(n)$ for $n \ge 9$ remain **open**.

## Key Artifacts

- **Manuscript (42 pp., 0 warnings, 93 references):** `flagship/erdos103_flagship_dcg.pdf`, `flagship/erdos103_flagship_dcg.tex`, `flagship/references.bib`
- **arXiv Upload Bundle (`math.MG`):** `flagship/erdos103_flagship_dcg_arxiv.tar.gz`
- **Curated Palomar Specification & Proof (`299` lines, 16 theorems):** `ChallengeFlagship.lean`, `SolutionFlagship.lean`, `comparator_flagship.json`, `flagship/formalization.yaml`
- **Reproducibility Bundle & Checksums:** `flagship/erdos103_flagship_repro_bundle.tar.gz`, `flagship/SHA256SUMS.txt`

## Local Verification

```bash
lake build ChallengeFlagship SolutionFlagship
lake comparator --config comparator_flagship.json --paranoid
```

All 16 compared theorems compile without `sorry` and depend strictly on standard Lean axioms (`[propext, Quot.sound, Classical.choice]`).

## Lineage

- **Companion Paper 1 (Small-$n$ Onset, 25 theorems):** `v1.2.0` (Zenodo `10.5281/zenodo.24679838`; Palomar `PALOMAR-2026-11-30-000030` v2)
- **Superseded Milestone Preprints:** `paper2-v2.0.1` (`10.5281/zenodo.24768938`), `paper3-v3.0.0` (`10.5281/zenodo.24767406`)
