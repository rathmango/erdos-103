# Gate 2B Metadata & Public Abstract Editorial Abduction Debate (`N11Gate2/formalization.yaml`)

- **Date:** 2026-12-09 (KST)
- **Abduction Partner (`L2`, fresh uncontaminated):** `antigravity / gemini-4-carbon-high` (Stage 1 `ctx_9ac319c00ce9`, Stage 2 `ctx_7c0a96f80f63`, `run_6b3f303c5db9`)
- **Trigger:** External editorial feedback on `N11Gate2/formalization.yaml` (Points 1–5 targeted precision fixes + Point 6 shortened public abstract draft).
- **Firewall:** Zero private Palomar Stage B pre-flight review scores or outputs were passed into Stage 1.

---

## 1. Raw Verified Facts Sent to Stage 1

1. Exact compared Lean statements (`N11Gate2/N11FullChallenge.lean`: pure Mathlib, 8 core definitions byte-identical to `PALOMAR-2026-11-30-000030` `Challenge.lean` and mathematically equivalent to `google-deepmind/formal-conjectures` up to `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace; `N11Gate2.erdos103_minDiam_11` with 16-decimal rational bracket on `z ≥ 8`; `N11Gate2.erdos103_h_11 : Erdos103.h 11 = ⊤` in `ℕ∞`).
2. Grid B facts (`paper_n11/main.tex:272-280`, `N11Gate2/N11Root.lean`): 28 valid closed Grid B cells (excluding 4 anchor-adjacent cells out of 32), 75,790 canonical 9-cell Grid B roots; Lean's `prefix_root_covered` builds a depth-0 prefix tree over the 28 valid cells covering all 75,790 canonical root regions.
3. Comparator facts (`docs/verifications/gate2b_n11_comparator_paranoid.json`): local macOS `lake comparator --paranoid --inadvisably-no-sandbox` ran 6 verification checks across 5 distinct implementations (Lean paranoid + Lean default + `lean4lean` + `nanoda` + `con-leche` + `con-ron`), distinct from official Palomar Linux `bwrap` CI.
4. Manuscript vs Lean scope differences (`paper_n11/main.tex` Theorems 1.1–1.3 and Corollary 1.4).
5. Schema & live ORCID check: `submission_contract.py` supports `{name, github, orcid}`; live `https://pub.orcid.org/v3.0/0009-0004-7781-2004/record` returned HTTP `200`.
6. Verbatim external reviewer feedback (Points 1–6).

---

## 2. Stage 1 Unanchored Divergence (`ctx_9ac319c00ce9` — Carbon High Originated)

Carbon High independently audited every external point against primary sources and generated four competing hypotheses (`H0` skeptical/null, `H1` minimal-diff single-paragraph, `H2` verbatim adoption of external shortened abstract, `H3` calibrated hybrid multi-paragraph abstract + full-file propagation), identifying **five concrete hazards in verbatim adoption of Point 6 (`H2`)**:
- **Hazard A (Critical — `PalomarPolicy/prompts/05-proof-account.md:19-20`):** Unqualified *"passed all six Comparator verification checks"* in public prose collides with Palomar's explicit reviewer instruction *"Do not claim that a checker accepted unless the mechanical report records its acceptance"*, because official Palomar Linux CI runs `leanchecker`, `nanoda`, and advisory `con-ron` (not `lean4lean`/`con-leche` or `--paranoid`).
- **Hazard B (Cantrell attribution nuance):** Cantrell's Feb 2009 record in Friedman's archive is the specific 15-unit-edge corner placement $p_H = (1/2, \sqrt{3}/2)$, whereas Lean proves optimality via the 12-unit-edge vertical interior segment. Phrasing as *"confirming global optimality of the candidate diameter bound (D approx. 2.8674545) attributed to David Cantrell in 2009"* is strictly accurate.
- **Hazard C (Dropped proved conjuncts & symmetry group):** Point 6 dropped the proved 16-decimal rational isolation interval on `z`, `modulo planar isometries including reflections`, and the 1-clause definition of Erdős Problem #103 (`h(n) -> infinity`).
- **Hazard D (Dropped definition correspondence & incomplete exclusions):** Point 6 dropped the `Formal Conjectures` / Mathlib-only note recommended by Point 1 and omitted Theorem 1.3 symmetry/continuum exclusions and `n = 10` optimality.
- **Hazard E (YAML block-scalar folding):** Under `description: >-`, single blank lines fold to `\n` rather than `\n\n`; `description: |-` with single-line paragraphs yields clean `\n\n` breaks cleanly preserved in JSON `"abstract"`.

Carbon High also caught required propagation to `project.responsible_maintainers`, `sources[0].note`, `sources[7].note`, `related_formalizations[1].note`, `status.scope`, `automation.methods[0].tool_setup`, `fidelity.divergences`, `review`, and `README.md:102,121-126` with **zero `.lean` edits**.

---

## 3. Stage 2 Cross-Challenge & Converged Decision (`ctx_7c0a96f80f63`)

- **Cross-challenge focus:** (1) Abstract length & `description: |-` 3-paragraph rendering on Palomar Registry, (2) extending Hazard A local-qualification across `status.scope`, `automation.tool_setup`, and `review.notes`, (3) matching structured `{name, github, orcid}` on both `project.authors` and `project.responsible_maintainers` while keeping `sources[0].authors` as `["Mingyu Jeong"]`, and (4) zero-`.lean`-edit boundary optimality.
- **Converged Decision (`H3`):**
  1. Adopt the crisp 3-paragraph `description: |-` public abstract (~185 prose words, zero `.lean` filenames / VM word counts, omitting unqualified 6-check claims while preserving all 5 mathematical & fidelity guardrails).
  2. Apply Points 1–5 across all metadata sections (`authors`, `responsible_maintainers`, `sources[0,7].note`, `related_formalizations[1].note`, `status.scope`, `automation.tool_setup`, `fidelity.divergences`, `review`) and `README.md`, qualifying local macOS 6-check `--paranoid` runs explicitly as local pre-submission pipeline testing distinct from official Palomar Linux `bwrap` CI.
  3. Keep **zero `.lean` edits** (preserving `N11FullChallenge.lean` / `N11FullSolution.lean` hashes and the 41.15-min 6-check Comparator receipt intact).
