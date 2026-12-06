# Research Oracle — Erdős Problem #103 (Project 103)

- Regime: `deductive` (primary: Lean 4 kernel + Comparator) with auxiliary `empirical` development/holdout splits for numerical discovery and certificate hunting (`I5.a`)
- Domain adapter: `domains-math.md` (skill `assay`)
- Certification: Lean `v4.36.0` + Mathlib `v4.36.0` (`lake build Erdos103 Solution`, `lake comparator --paranoid`, standard axioms `[propext, Classical.choice, Quot.sound]`; Paper 1 registered as `PALOMAR-2026-11-30-000030` v2, Flagship registered as `PALOMAR-2026-12-04-000005` v1, ledger `C001`–`C002`). Numerical certificates use exact big-integer squared-distance ratios `(s, b)` (`D <= sqrt(b/s)`) and interval arithmetic (`mpmath` outward intervals), verified zero-import by an unexposed `L3` Verifier (`C003`).

## Deductive: Statement Lock (`I5.b`)

| statement_id | file | statement_sha256 | allowed_axioms | statement_amendments |
|---|---|---|---|---:|
| S1-Paper1 | `Challenge.lean` | `3804210d8fe20724df7750c831f3eb0c96c3b96bc0f27c8c81f601a8424a2326` | `propext, Quot.sound, Classical.choice` | 0 |
| S2-Flagship | `flagship-v1.0.0:ChallengeFlagship.lean` | `630a49a397ebb8477e675833d50602ac7a4a03c72d9e3d12f6ac0c4e1bcc651a` | `propext, Quot.sound, Classical.choice` | 0 |
| S3-Cycle28-PocketSwitch | `research/specs/001-cycle28-lean-blueprint.spec.md` | `f7a330668e14e98039aa56913bc6c2fd7059e249f87f3e5ee49fac396e2249e3` | `propext, Quot.sound, Classical.choice` | 0 |
| S4-Cycle29-SectorPatch | `research/specs/003-cycle29-lean-blueprint.spec.md` | `8c596c8f527bc725bdf073415b079aa614a90b4d18fe52962edcea80e7cbf3c6` | `propext, Quot.sound, Classical.choice` | 0 |

## Empirical: Splits and Exposure (`I5.c`)

| split_id | role | boundary / construction | explore_trials | confirm_peeks | max_peeks | inherited from |
|---|---|---|---:|---:|---:|---|
| `N_DEV` | `explore` | Development sizes disjoint from `N_CONFIRM` (e.g. `{11, 48, 53, 55, 61, 91, 127, 169, 217, 506, 546..713, 720..901, 1165, 1395, 1483, 1573, ...}`) | 29 cycles (cumulative) | 0 | n/a | Cycles 1–29 |
| `N_CONFIRM` | `confirm` | Sealed holdout set `{247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`experiments/results/cycle19_witnesses_and_coords.json.gz`, never read/opened/stat-probed since Cycle 19; procedural `git status` metadata-only disclosure in `research/audits/002-cycle29-l3-audit.md` §4) | 0 | 1 | 1 | Cycle 19 (`spent` — strictly untouched across Cycles 20–29) |

Counters only go up. A re-spec never resets them. A spent confirm split (`confirm_peeks = 1`) stays untouched/quarantined unless explicitly re-declared as explore data by user decision.

## External Literature Baseline (Audited Reference — Non-Internal Oracle)

- **Huang (2026)** (`hexagon:2612.00404v1`, dated 2026-12-04; supplement DOI `10.5281/zenodo.24814202` of concept DOI `10.5281/zenodo.24812564`): independently audited in `research/audits/004-huang2026-l3-audit.md` (`C026`–`C028`).
  - **Independently verified `[V]`:** Exact algebraic 9-point configuration `S*` establishing `D(9) <= sqrt(z*) = 2.56923697995140583463...` (`11` unit edges, `5` diameter edges, `0` unit equilateral triangles, `|Sym(S*)| = 2`, `d_f = 0`, unique strictly proper self-stress, interior degrees `3` at `p5, p8`), Lemma 3.1 5-frame local rigidity radii, exact `15,873`-region initial domain decomposition, `L = floor(2^50 / z*)`, eq. (3) quadratic-linear relaxation, `n = 12/15/19` closed forms, Theorem 1.3 (`n >= 179` triangle-free `A_2` lattice threshold), Proposition 5.1, and `Q^2` triangle barrier.
  - **External claim `[L]` / unretrieved `[U]` (NOT promoted to `[V]`):** Global lower bound `D(9) >= sqrt(z*)`, uniqueness `h(9) = 1`, `n_0 >= 10` for Erdős #99, `27,132`-leaf B&B certificate replay (`ppl083_results.json` / `ppl083_verify.py`), `n = 10..20` Newton contraction boxes (`[L]`), and `lean_ppl083.zip` (`[U]`; not listed in DataCite metadata, not mentioned in TeX/PDF, and Zenodo was globally down `3/3` monitors at `2026-12-06T11:40Z–11:59Z`). By the author's own provenance disclosure, Theorem 1.1 is Python-replayed rather than Lean-checked end-to-end.
  - **Impact on Project 103 locks/splits:** Zero conflict with `S1`–`S4`, `N_DEV`, `N_CONFIRM`, or any `[V]` ledger entry. Premise `C008` is annotated via `C027`/`C028` without overwriting historical rows (`I7.b`).
