# Cycle 7 Abduction Debate — `Challenge.lean` Curation (`Option P2`), Adversarial Editorial Remediation (`E1–E12`), and Commit-Safe Registration Roadmap

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (Gemini 4 Neon XHigh) & Abduction Debate Partner (Gemini 4 Carbon High, `ctx_b5552469e8d9`, follow-up of `ctx_3d354da39188`)
- **Input Audited Evidence:** [Cycle 7 Independent Verification Audit](../verifications/cycle07_opus_audit.md) (Claude Code Opus `xhigh`, `ctx_bf5b9145e6cf`):
  - `tableA`/`tableB` in `Erdos103/Twins48.lean` independently evaluated at 110 digits match Cycle 6 Twin A & Twin B to `6.4e-80` and `6.1e-80` (`93` struts, `12` cables, `1,023` inactive pairs, irreducible sextic uniquely isolated in `(44.97, 44.99)`, `sqSum = 32726.64 / 32700.04`).
  - Complete Lean `v4.36.0` `module`-system suite builds with 0 errors / 0 warnings (outside Challenge's deliberate `sorry`s); 217/217 public declarations use strictly `[propext, Quot.sound, Classical.choice]`; all **6 independent kernels** (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) accept the Comparator export (`48,354` declarations, `Your solution is okay!`).
  - Palomar's pinned `PalomarSubmission@351a8fde` mechanical validators all pass locally; **1 mechanical blocker** (`rathmango/erdos-103` is currently `private: true`) and **4 high + 8 medium/low editorial findings (`E1–E12`)** plus **1 minor pocket-inradius formula omission (`A3`)** identified.

---

## 1. Debate Summary

### 1.1 Palomar `Challenge.lean` / `comparator.json` Selection (`Option P1` vs. `P2` vs. `P3`)
- **Option P3 (Split into two separate Palomar submissions) — Rejected:** Splitting the $n = 48$ exact algebraic twins from the planar lattice dichotomy destroys their editorial synergy and risks "salami-slicing" pushback. Together, they pair a complete asymptotic classification of all planar lattices with an unconditional exact algebraic equal-diameter non-congruent pair at $n = 48$.
- **Option P1 (Keep all 6 theorems with explicit E6 caveats) — Rejected:** Palomar's automated editorial review inspects every declaration in `comparator.json` against the research-interest bar (`CONTRIBUTING.md` §1 & §3.4). Including `step_saturation_or_multiplicity` (trivial plateau bound for $n \le 2639$, no plateau known for $n \ge 4$) and `eventually_strict_step_and_saturated_of_bounded_h` (large-$n$ antecedent satisfiable only if Erdős #103 is false) dilutes the submission and invites unnecessary editorial markdowns.
- **Option P2 (Focused 4-Theorem `Challenge.lean` & `comparator.json`, Leading with `Twins48` and `covolume > √3/2` Exclusion) — Converged Winner:**
  1. `Erdos103.exists_noncongruent_48_equal_diam_and_two_le_h` (unconditional exact algebraic $n = 48$ non-congruent pair + $D(48) \le D$ + conditional $2 \le h(48)$).
  2. `Erdos103.eventually_not_isMinimiser_of_covolume_gt` (unconditional & genuinely non-vacuous strict covolume obstruction).
  3. `Erdos103.eventually_h_eq_top_of_triangularLattice_minimiser` (Triangular-Lattice Minimiser Bridge Theorem via polygon-free Route $\Omega$).
  4. `Erdos103.eventually_h_eq_top_of_lattice_minimiser` (General Unit-Separated Planar Lattice Dichotomy, full rank via Dirichlet pigeonhole).
  - `Erdos103/Plateau.lean`, `Erdos103/SmallN.lean`, `Erdos103/Minimiser.lean`, and `Erdos103/Release.lean` remain 100% intact and `sorry`-free in `Erdos103.lean`, `README.md`, and the companion manuscript.

### 1.2 Full Editorial & Technical Remediation (`E1–E12` + `A3`)
All findings from Opus's audit are adopted without exception:
- **E1:** Rename `"Erdős [Er94b] Bridge Theorem"` everywhere to **"Triangular-Lattice Minimiser Bridge Theorem"** (motivated by Erdős's `[Er94b]` discussion recorded at `erdosproblems.com/99` and `/103`, accurately crediting the implication to this project).
- **E2:** Correct Bezdek–Fodor (1999) to *"Minimal diameter of certain sets in the plane"*, *J. Combin. Theory Ser. A* 85(1), 105–111 (1999), `doi:10.1006/jcta.1998.2889`; state accurately that $h(8) = \infty$ is our conditional corollary (`SmallN.h_eight_eq_top_of_minDiam_eq`).
- **E3:** Correct Friedman URL to `https://erich-friedman.github.io/packing/maxmin/` and title to *"Minimizing the Ratio of Maximum to Minimum Distance"*.
- **E4:** Disclose `PALOMAR-2026-10-16-000010` (`Naveen18888/Erdos-99-Partial`, commit `d2bab08b0fbd5537310ec2e859107bbc042dd64d`) in `related_formalizations` (`formalization.yaml`) and `README.md`, transparently documenting the shared lattice-averaging bound $D(n)^2 \le \frac{2\sqrt{3}}{\pi} n$ (`pi_div_four_mul_minDiam_sq_le`).
- **E5–E11 & Upstream Wording:** Drop unformalized `"rigid"` from formal theorem titles (explicitly distinguishing numerical Krawczyk/LP rigidity from formal Lean statements); qualify novelty claims honestly; note `config48B` matches `mm48.gif` to image precision (`0.011` RMS); fix `status.scope` (`Solution` vs `Challenge` sorrys); distinguish `18` free rattlers + `4` releasable zero-stress passengers in the `n = 2..50` census; qualify upstream `FormalConjectures` alignment ("up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace").
- **A3:** Add explicit rattler-pair diameter check `|z_i - z_j| + ρ_i + ρ_j ≤ D` to `experiments/pocket_inradius.py` and regenerate `cycle06_pocket_inradius_n8_50.json`.

### 1.3 Commit-Safe 3-Phase Registration Roadmap
Because Palomar binds `submission.yml` (`mode: full`) to the **exact commit SHA `S*`**, all repository content — including the companion manuscript (`paper/erdos103_paper.tex` + vector figure `paper/fig_n48_twins.pdf`) and outreach drafts (`docs/OUTREACH_DRAFTS.md`) — is finalized and locally audited BEFORE flipping repository visibility or running Palomar CI:
1. **Phase 1 (Local Preparation & Final Delta Audit):** Apply `Option P2` + `E1–E12` + `A3`, write companion paper & figure + outreach drafts, re-run `lake build`, 6-kernel `lake comparator --paranoid`, Palomar pinned Python validators, and obtain Opus `xhigh` final delta sign-off.
2. **Phase 2 (User Gate #1 — Public Repo + Push + Authoritative Palomar Preflight CI):** Request explicit user approval to make `rathmango/erdos-103` public, commit & push to `main`, and run `.github/workflows/palomar-preflight.yml` (`mode: full`) until `status: pass` on SHA `S*`.
3. **Phase 3 (User Gate #2 — Palomar / Zenodo / arXiv / Community Outreach on Locked SHA `S*`):** Open `https://submit.palomar-registry.org` in Aside for user-authenticated submission, tag `v1.0.0` (Zenodo DOI), prepare `paper/erdos103_arxiv.tar.gz` for arXiv upload, and present finalized outreach drafts for Erich Friedman / Matt Van Horn and `erdosproblems.com/forum/thread/103`.

---

## 2. Final Decision

**Adopt `Option P2` (4-Theorem `Challenge.lean` & `comparator.json`) + full `E1–E12` & `A3` remediation + Phase 1 companion manuscript & Opus delta audit, then pause at User Confirmation Gate #1 before any GitHub visibility change, remote push, or external registration.**
