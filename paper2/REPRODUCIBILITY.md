# Reproducibility Guide — Project 103, Paper 2 (Cycles 13–20)

This document provides exact, self-contained instructions to reproduce all machine-checked Lean 4 theorems, 6-kernel Palomar `comparator --paranoid` checks, LaTeX manuscript builds, and pre-registered Cycle 18–20 empirical audits reported in **Paper 2** (*Second-order packing bounds, macroscopic Steiner circularity, curved-hexagonal classification, and microscopic tensegrity rigidity for Erdős Problem #103*).

## 1. Frozen Corpus & Environment Pinning

- **Audited Lean 4 Corpus Base Commit:** `71e6677e0ecb749b61ad8199fa227bb5e0e873b8`
- **Paper 1 Frozen Baseline (`main` / `v1.2.0`):** `86b1e4d3` (`PALOMAR-2026-11-30-000030`, DOI `10.5281/zenodo.24679838`, 17 modules, 25 theorems in `Challenge.lean` / `Solution.lean`)
- **Paper 2 Lean Delta (`86b1e4d3..71e6677`):** 17 new `sorry`-free modules under `Erdos103/*.lean` (`39,317` lines; 34 modules total in `Erdos103/`), **54 flagship comparator targets** in `ChallengePaper2.lean` / `SolutionPaper2.lean` (no repeated comparator targets from Paper 1: `minDiam_curvedHex_lt_of_six_le` and `Paper2.not_isMinimiser_curvedHex_of_six_le` extend Paper 1's `k ≥ 8` refutation via `CurvedHex.lean:2503` alongside new rigorous `n = 127, 169` certificates; 17 theorems independently proving or adapting classical results and 37 quantitative/structural/certificate theorems of Paper 2; `h n = ⊤` in `ℕ∞` denotes infinitely many pairwise incongruent `n`-minimisers and `h n < ⊤` denotes finitely many congruence classes)
- **Metadata Mirror (`paper2/formalization.yaml` & `formalization_paper2.yaml`):** Byte-identical Palomar `v0.4` source-based provenance manifests (`cmp -s formalization_paper2.yaml paper2/formalization.yaml`)
- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.36.0`
- **Mathlib Revision (`lake-manifest.json`):** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **Permitted Axioms (`comparator_paper2.json`):** strictly `[propext, Quot.sound, Classical.choice]` (zero `sorry`, zero `native_decide`, zero `set_option maxHeartbeats`)

Verify immutability of the frozen Lean 4 corpus and Paper 1 files against the audited Cycle 20 commit `71e6677`, and of all protected paths (including public-sanitized `docs/` and `experiments/` from `c11888b`) against `e293d70`:

```bash
git diff 71e6677 -- Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/
git diff e293d70 -- Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/ SolutionPaper2.lean comparator_paper2.json docs/ experiments/
```

Both outputs must be completely empty.

---

## 2. Lean 4 Build & Axiom Verification (54 Flagship Theorems)

Install [`elan`](https://github.com/leanprover/elan) so `leanprover/lean4:v4.36.0` is selected automatically from `lean-toolchain`, fetch the Mathlib build cache, and run the zero-warning proof-target build separately from the Mathlib-only specification target:

```bash
lake exe cache get
lake build Erdos103 Solution SolutionPaper2
lake build ChallengePaper2
```

Expected outcome:
- `lake build Erdos103 Solution SolutionPaper2` compiles with **exit code 0** and **strictly 0 warnings**.
- `lake build ChallengePaper2` compiles with **exit code 0** and strictly the **54 expected `declaration uses 'sorry'` warnings** (one per specification stub in `ChallengePaper2.lean`).

To inspect the foundational axioms of all 54 theorems directly via Lean's kernel, run:

```bash
python3 - <<'PY'
import json, re, subprocess, tempfile

cfg = json.load(open("comparator_paper2.json"))
names = cfg["theorem_names"]
lines = ["import SolutionPaper2\n"] + [f"#print axioms {n}\n" for n in names]
with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=".", delete=True) as f:
    f.write("".join(lines))
    f.flush()
    out = subprocess.check_output(["lake", "env", "lean", f.name], text=True)
print(re.sub(r"\n\s+", " ", out).strip())
PY
```

Every single theorem prints strictly `depends on axioms: [propext, Classical.choice, Quot.sound]`.

---

## 3. Six-Kernel `lake comparator --paranoid` Verification

Install [`comparator`](https://github.com/leanprover/comparator) (along with `lean4lean`, `nanoda_lib`, `con-leche`, and `con-ron` on `PATH`) and run:

```bash
# On Linux with bubblewrap / landlock sandboxing available:
lake comparator --config comparator_paper2.json --paranoid

# On macOS (where Linux bubblewrap sandboxing is unavailable):
lake comparator --config comparator_paper2.json --paranoid --inadvisably-no-sandbox
```

Expected terminal output (exit code `0`):
- `Lean paranoid kernel accepts the solution`
- `lean4lean kernel accepts the solution` (`checked 56672 declarations`)
- `nanoda kernel accepts the solution`
- `con-leche kernel accepts the solution` (`accepted 56671 declarations (--verified)`)
- `con-ron kernel accepts the solution` (`accepted 56671 declarations (--verified)`)
- `Lean default kernel accepts the solution`
- `Your solution is okay!`

---

## 4. Manuscript & Standalone arXiv Source Compilation

The manuscript `paper2/erdos103_paper2.tex` is a single self-contained LaTeX file (inline `thebibliography` and TikZ vector figures; no BibTeX or external image files required). Compile with three passes of `pdflatex`:

```bash
cd paper2
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
```

The final pass completes with **exit code 0**, **0 LaTeX warnings**, **0 undefined references**, **0 overfull boxes**, and **0 underfull boxes**.

To verify standalone compilation of the deterministic arXiv tarball `paper2/erdos103_paper2_arxiv.tar.gz` in a clean temporary directory:

```bash
mkdir -p /tmp/arxiv_verify
tar -xzf paper2/erdos103_paper2_arxiv.tar.gz -C /tmp/arxiv_verify
cd /tmp/arxiv_verify
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper2.tex
```

---

## 5. Quarantined Empirical Audits (Cycles 18–20, Outside Lean)

Section 6 of the manuscript reports pre-registered numerical experiments stored in `experiments/` and independently audited in `docs/verifications/cycle{18,19,20}_*` (epistemically quarantined from the Lean 4 corpus under `[E]`, `[E-hp]`, and `[U]` tags).

Using Python `>= 3.11` (managed via `uv` with `experiments/pyproject.toml` and `experiments/uv.lock`, plus `mpmath` for Cycle 20 100-digit polishing):

- **Cycle 18 (`experiments/results/cycle18_h5_h4_audit.json`):** Rattler-lifted core rigidity, empirical `6k`-gon crossover scan (`k <= 5` vs. `k >= 6`), and quadratic-arc diagnostic scripts in `experiments/audit_c18_rattler_lifted_and_crossover.py`.
- **Cycle 19 (`experiments/results/cycle19_peak_cliff_jamming_u8.json`, `cycle19_witnesses_and_coords.json.gz`):** Unexposed holdout `N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`0/160` jammed cores, `Gate C-H4-Penalty`), shell-persistence peak-vs.-cliff audit across the 5 `N_confirm` peak/cliff pairs (`n in [247, 928]`) (`Gate A-ShellPersist`), and rationalized witness exports in `experiments/audit_c19_peak_cliff_jamming_u8.py`.
- **Cycle 20 (`experiments/results/cycle20_u8_highprec.json`, `cycle20_u8_highprec_coords.json.gz`):** 100-digit `mpmath` damped Gauss–Newton KKT polishing and exact `Q = 10^85` all-pairs rationalized certificate verification on `n = 217` (`c0`: `rigid_core [E-hp]`, 208-vertex core + 9 rattlers) and `n = 697` (`c2`: four `4.43804940370649588339e-8` core–core micro-gaps refuting `H7`; Stage 2 `[U]` due to `~1.7e-10` positive-stress floor) in `experiments/audit_c20_u8_highprec.py`.

---

## 6. Checksum Verification & Full Source Archive Generation

Verify the integrity of all Paper 2 package artifacts from the repository root:

```bash
shasum -a 256 -c paper2/SHA256SUMS.txt
```

Note on bundle scope: `paper2/erdos103_paper2_repro_bundle.tar.gz` is a compact 14-file Paper 2 package snapshot (manuscript TeX/PDF/arXiv tarball, submission and reproducibility guides, `ChallengePaper2.lean`, `SolutionPaper2.lean`, `comparator_paper2.json`, `formalization_paper2.yaml`, `paper2/formalization.yaml`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and `CITATION.cff` — excluding `Erdos103/*.lean` and `experiments/`) and is therefore not self-sufficient to rebuild `SolutionPaper2` on its own. Full standalone Lean 4 (`SolutionPaper2`) and empirical reproduction uses the repository checkout on `release/paper2-c20` (anchored at base `71e6677`) or the full-repository archive generated below.

To export a clean, full-repository source archive (including all 34 `Erdos103/*.lean` modules and `experiments/`) for archival deposition after release approval:

```bash
git archive --format=tar.gz --prefix=erdos-103-paper2/ HEAD -o erdos-103-paper2-full-source.tar.gz
```
