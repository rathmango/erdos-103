# Reproducibility Guide — Project 103, Paper 3 (Cycles 21–25)

This document provides exact instructions to reproduce all 110 machine-checked Lean 4 theorems, the six `lake comparator --paranoid` kernel checks, the self-contained LaTeX manuscript build, and inspection/smoke-replay of the frozen Cycles 21–25 empirical artifacts reported in **Paper 3** (*Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune Contact Planarity, Symmetry and Topological Rigidity Obstructions, and Exponential Pocket-Switch Multiplicity for Erdős Problem #103*).

## 1. Frozen Corpus, Firewall, and Environment Pinning

- **Audited Lean 4 Corpus Base Commit (Cycle 25):** `e7c36b6105aa24f94154033eb0f5fb4ac41b06e4`
- **Paper 1 Frozen Baseline (`main` / `v1.2.0`):** `86b1e4d3` (`PALOMAR-2026-11-30-000030`, DOI `10.5281/zenodo.24679838`, 17 modules, 25 theorems in `Challenge.lean` / `Solution.lean`)
- **Paper 2 Frozen Baseline (`release/paper2-c20` / `paper2-v2.0.0`):** anchored at `71e6677` (DOI `10.5281/zenodo.24742542`, 17 modules, 54 theorems in `ChallengePaper2.lean` / `SolutionPaper2.lean`)
- **Paper 3 Lean Delta (`71e6677..e7c36b6`, Cycles 21–25):** 15 new `sorry`-free modules under `Erdos103/*.lean` (`15,720` new lines; `49` `sorry`-free modules total in `Erdos103/`), **110 distinct comparator targets and statements** in `ChallengePaper3.lean` / `SolutionPaper3.lean` (`0` exact-name, basename, or kernel-transparency type matches against Paper 1's 25 theorems and Paper 2's 54 theorems, while building on verified lemmas from both companion packages)
- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.36.0`
- **Mathlib Revision (`lake-manifest.json`):** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **Permitted Axioms (`comparator_paper3.json`):** strictly `[propext, Quot.sound, Classical.choice]` (zero `sorry`, zero `native_decide`, zero `set_option maxHeartbeats`; every `h n = ⊤` theorem in `ChallengePaper3.lean` asserts infinitely many pairwise incongruent diameter minimisers in `ℕ∞`)
- **Holdout Firewall:** Across Cycles 21–25 and Paper 3 packaging, the Cycle 19 confirmation holdout set `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` and `experiments/results/cycle19_witnesses_and_coords.json.gz` were not read or incorporated (`confirm_peeks = 1` preserved).

Verify committed boundary immutability between audited Cycle 25 commit `e7c36b6` and `HEAD`:

```bash
git diff --exit-code e7c36b6105aa24f94154033eb0f5fb4ac41b06e4 HEAD -- \
  Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/ docs/ experiments/
```

The command must exit `0` with `0` lines of output.

---

## 2. Lean 4 Build & Exact Axiom Verification (110 Flagship Theorems)

With [`elan`](https://github.com/leanprover/elan) selecting `leanprover/lean4:v4.36.0` from `lean-toolchain`, fetch the Mathlib build cache and compile the Paper 1 and Paper 3 targets:

```bash
lake exe cache get
lake build Erdos103 Solution ChallengePaper3 SolutionPaper3
```

Expected outcome:
- `Erdos103`, `Solution`, and `SolutionPaper3` compile with **exit code 0** and **0 warnings**.
- `ChallengePaper3` compiles with **exit code 0** and **110 `declaration uses 'sorry'` warnings** (one per open theorem stub in the self-contained Mathlib-only specification file).

To verify that all 110 targets in `SolutionPaper3` match `comparator_paper3.json` in exact order and depend on the **exact** three-axiom set `{propext, Classical.choice, Quot.sound}`:

```bash
python3 - <<'PY'
import json, re, subprocess, tempfile

cfg = json.load(open("comparator_paper3.json"))
names = cfg["theorem_names"]
lines = ["import SolutionPaper3\n"] + [f"#print axioms {n}\n" for n in names]
with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=".", delete=True) as f:
    f.write("".join(lines))
    f.flush()
    out = subprocess.check_output(["lake", "env", "lean", f.name], text=True)
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
assert [n for n, _ in matches] == names, "Mismatch in theorem list coverage"
expected = {"propext", "Classical.choice", "Quot.sound"}
for name, axs in matches:
    ax_set = {a.strip() for a in axs.split(",") if a.strip()}
    assert ax_set == expected, (name, ax_set)
print(f"Verified {len(matches)}/110 theorems with exact axiom set {sorted(expected)}")
PY
```

---

## 3. Six-Kernel-Check `lake comparator --paranoid` Verification

In the `leanprover/lean4:v4.36.0` toolchain (whose bundled Lake `5.0.0` provides `lake comparator`), Lake resolves the bundled external checkers (`lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) directly from the active toolchain directory (even when those binaries are absent from the invoking shell's `PATH`):

```bash
# On Linux (default sandbox requires bubblewrap `bwrap`):
lake comparator --config comparator_paper3.json --paranoid

# On macOS or Linux hosts without bubblewrap:
lake comparator --config comparator_paper3.json --paranoid --inadvisably-no-sandbox
```

Expected terminal output (exit code `0`, passing all six kernel checks):
- `Lean paranoid kernel accepts the solution`
- `lean4lean kernel accepts the solution` (`checked 57451 declarations`)
- `nanoda kernel accepts the solution`
- `con-leche kernel accepts the solution` (`accepted 57450 declarations (--verified)`)
- `con-ron kernel accepts the solution` (`accepted 57450 declarations (--verified)`)
- `Lean default kernel accepts the solution`
- `Your solution is okay!`

---

## 4. Manuscript & Standalone arXiv Source Compilation

The manuscript `paper3/erdos103_paper3.tex` is a single self-contained LaTeX file (inline `thebibliography` with 25 primary-source entries, 100% cited, `hyperref` PDF metadata populated, and TikZ vector figures; no BibTeX or external image files required). Compile with three passes of `pdflatex`:

```bash
cd paper3
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
```

Expected final-pass output: `15` pages (`paper3/erdos103_paper3.pdf`), `0` LaTeX/package warnings, `0` undefined references or citations, `0` Overfull `\hbox`, and `0` Underfull `\hbox`.

To verify standalone compilation of the deterministic arXiv tarball `paper3/erdos103_paper3_arxiv.tar.gz` in a clean temporary directory:

```bash
mkdir -p /tmp/arxiv_check_paper3
tar -xzf paper3/erdos103_paper3_arxiv.tar.gz -C /tmp/arxiv_check_paper3
cd /tmp/arxiv_check_paper3
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos103_paper3.tex
```

---

## 5. Quarantined Empirical Artifacts & Audit Verification (Cycles 21–25, Outside Lean)

Section 6 of `paper3/erdos103_paper3.tex` reports pre-registered numerical experiments stored in `experiments/` and independently audited in `docs/verifications/cycle2[1-5]_phase2*` (epistemically quarantined from the Lean 4 corpus under `[V]`, `[V/E]`, `[E]`, `[E-hp]`, and `[U]` tags; zero claim of global minimality on near-minimiser realizations at `n >= 9`). Full multi-hour historical solver sweeps were executed and sealed during Cycles 21–25; from a repository checkout with Python `>= 3.11` (`uv sync --project experiments`), each script declares a fast `--smoke-test` verification mode (e.g., `uv run --project experiments python experiments/audit_c25_postgn_chiral_pockets.py --smoke-test`), and the frozen outputs are recorded in:

- **Cycle 21 (`experiments/audit_c21_u8_697_exact_stage2.py`, `experiments/results/cycle21_u8_697_exact_stage2.json`, `cycle21_u8_697_exact_stage2_certs.json.gz`):** Exact `Q = 10^85` frozen-tensegrity Stage-2 closure of `n = 697` (`c2`, `first_order_rigid_core_H3a [E-hp]`, linear Weyl/Fraction sub-certificates `[V]`: `sigma_1365 >= 0.00346114415`, `delta_cert = 1.7467715686554e-10`), `823` active-graph triangles (`17` `K_3` domains) translational stacking-fault anatomy, and suboptimality comparison.
- **Cycle 22 (`experiments/audit_c22_vacancy_d6_cliff.py`, `experiments/results/cycle22_vacancy_d6_cliff.json`, `cycle22_vacancy_d6_cliff_coords.json.gz`):** Vacancy-surgery refutation (`0/32` surgical gains `>= 10^-5`, `KILL_H_C22_7 [E]`) and initial `D_6` vs. unconstrained circularization (`c_{697} >= 0.3028714546` `[V]`).
- **Cycle 23 (`experiments/audit_c23_converged_kkt_arch.py`, `experiments/results/cycle23_converged_kkt_arch.json`, `cycle23_converged_kkt_arch_coords.json.gz`):** Clamping refutation (`0/14` zero-rattler runs, `ClampIneffective [E]`), straight-chain peeling hypersensitivity discovery, and outward-rounded certified records at `n = 506` (`>= 0.319137991636299`), `1261` (`>= 0.281193446103713`), and `1395` (`>= 0.255109062348555`).
- **Cycle 24 (`experiments/audit_c24_stiemke_buckle_cap.py`, `experiments/results/cycle24_stiemke_buckle_cap.json`, `cycle24_stiemke_buckle_cap_coords.json.gz`):** Matched-seed comparison surpassing all seven tested `D_6` runs at `n = 1483` (`c >= 0.324972374347839` vs. `<= 0.3158100704`, `Gate 24B [V]`), outward-rounded `n = 1165` record (`>= 0.269154787984564 [V]`), `54/54` exact `(1 + eta)` degree-cap passes across `9` sampled tolerances `[V]` plus `48/48` applicable passes of exploratory `satisfies_harborth_diag_E [E]` over `eta in [0, 1/10]`, and `0/8` fixed-hull interior repacks `[V/E]`.
- **Cycle 25 (`experiments/audit_c25_postgn_chiral_pockets.py`, `experiments/results/cycle25_postgn_chiral_pockets.json`, `cycle25_postgn_chiral_pockets_coords.json.gz`, and `docs/verifications/cycle25_phase2b_track2_codex_audit.md`):** Unit-normalized `E^+` stripping (`0/7` LP failures; 20-pass strip cap hit on `697, 1261, 1483`), outward-rounded 3-DOF pinned SLTP records at `n = 697` (`>= 0.305900817633649 [V]`) and `n = 1573` (`>= 0.2357749198 [V]`), exact closed-form normal-arc support Fourier spectra (`[98.835%, 99.996%]` odd-harmonic power share vs. `< 10^-93` on `D_6` `[V]`), and exact big-integer realizations of `IsPocketSwitchFamily` (each choice preserving original integer squared extrema `(s_0, b_0)` and hull `E`, hence minimum distance `1`, diameter `sqrt(b_0/s_0)`, and hull `E/sqrt(s_0)` after `x -> x/sqrt(s_0)`): `cycle25_postgn_chiral_pockets.json` brute-forces `8/8` (`217_c0`, `k = 3`) and the `m_bf = 5` (`32`-configuration) prefix on `506_freshwin`, while `docs/verifications/cycle25_phase2b_track2_codex_audit.md` certifies the full exhaustive `64/64` (`2^6 = 64`) pairwise non-congruence check on `506_freshwin` `[V]`.

---

## 6. Checksum Verification, Archive Scope, and Holdout-Safe Export

Verify the SHA-256 checksums of all Paper 3 package deliverables from the repository root:

```bash
cmp -s formalization_paper3.yaml paper3/formalization.yaml
shasum -a 256 -c paper3/SHA256SUMS.txt
```

Note on bundle scope: `paper3/erdos103_paper3_repro_bundle.tar.gz` is a compact deterministic 18-file Paper 3 package snapshot containing `ChallengePaper3.lean`, `SolutionPaper3.lean`, `comparator_paper3.json`, `formalization_paper3.yaml`, `CITATION.cff`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and `paper3/*` (excluding `Erdos103/*.lean` and `experiments/`).

**Holdout- & Hygiene-Safe Public Source Archive Rule:** Because `experiments/results/cycle19_witnesses_and_coords.json.gz` is tracked in local git history from Cycle 19 as a sealed confirmation holdout (`confirm_peeks = 1`) and internal `docs/` ledgers contain session orchestration metadata, **never** publish an unfiltered `git archive ... HEAD`, a single-path denylist over `git ls-files`, or an unsanitized git history while `N_CONFIRM` remains sealed. Instead, export public source tarballs strictly from a committed `<SANITIZED_PUBLIC_COMMIT>` via an explicit reviewed inclusion allowlist:

```bash
git archive --format=tar.gz --output=erdos-103-paper3-public-source.tar.gz \
  <SANITIZED_PUBLIC_COMMIT> \
  LICENSE Erdos103 Erdos103.lean Challenge.lean Solution.lean \
  ChallengePaper3.lean SolutionPaper3.lean \
  comparator_paper3.json formalization_paper3.yaml \
  lakefile.toml lake-manifest.json lean-toolchain CITATION.cff paper3
```

(If exporting non-holdout Cycle 21–25 scripts/results as well, enumerate only the reviewed Cycle 21–25 paths `experiments/pyproject.toml`, `experiments/uv.lock`, `experiments/audit_c2[1-5]_*.py`, and `experiments/results/cycle2[1-5]_*` on a sanitized commit object.)
