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
| S5-N11-Gate2B | `N11Gate2/N11FullChallenge.lean` | `01b2fc6e713070d12a73f0a156e3c1f720f90725982461c8ad051dd269afb80d` | `propext, Quot.sound, Classical.choice` | 0 |

## Empirical: Splits and Exposure (`I5.c`)

| split_id | role | boundary / construction | explore_trials | confirm_peeks | max_peeks | inherited from |
|---|---|---|---:|---:|---:|---|
| `N_DEV` | `explore` | Development sizes disjoint from `N_CONFIRM` (e.g. `{9, 10, 11, 12, 48, 53, 55, 61, 91, 127, 169, 217, 506, 546..713, 720..901, 1165, 1395, 1483, 1573, ...}`) | 31 cycles (cumulative; incl. Cycle 30 `Spec 005 v3` & `Spec 006` `n = 11` exact proof) | 0 | n/a | Cycles 1–30 |
| `N_CONFIRM` | `confirm` | Sealed holdout set `{247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`experiments/results/cycle19_witnesses_and_coords.json.gz`, never read/opened/stat-probed since Cycle 19; procedural `git status` metadata-only disclosure in `research/audits/002-cycle29-l3-audit.md` §4) | 0 | 1 | 1 | Cycle 19 (`spent` — strictly untouched across Cycles 20–29) |

Counters only go up. A re-spec never resets them. A spent confirm split (`confirm_peeks = 1`) stays untouched/quarantined unless explicitly re-declared as explore data by user decision.

## External Literature Baseline (Audited Reference — Non-Internal Oracle)

- **Huang (2026)** (`hexagon:2612.00404v1`, dated 2026-12-04; Zenodo concept DOI `10.5281/zenodo.24812564`, split across v1 `10.5281/zenodo.24812565` [`supplement.zip`] and v2 `10.5281/zenodo.24814202` [`lean_ppl083.zip`]): independently audited in `research/audits/004-huang2026-l3-audit.md` (`C026`–`C028`) and `research/audits/005-huang2026-zenodo-l3-audit.md` (`C029`–`C031`).
  - **Independently verified `[V]` (computer-assisted, NOT Lean end-to-end):**
    - Exact algebraic 9-point configuration `S*` (`11` unit edges, `5` diameter edges, `0` unit equilateral triangles, `|Sym(S*)| = 2` achiral, `d_f = 0`, unique strictly proper self-stress, interior unit degrees `3` at `p5, p8`), Lemma 3.1 5-frame local rigidity radii, `15,873`-region domain decomposition, `L = floor(2^50 / z*)`, eq. (3) relaxation, `n = 12/15/19` closed forms, Theorem 1.3 (`n >= 179` triangle-free `A_2` lattice threshold), Proposition 5.1, and `Q^2` triangle barrier (`C026`).
    - **Theorem 1.1 (`D(9) = sqrt(z*) = 2.56923697995140583463...` and `h(9) = 1`) and Corollary 1.2 (`n_0 >= 10` for Erdős #99) (`C029`):** upgraded `[L] -> [V]` via byte-identical replay of `ppl083_verify.py` (`PASS`, `input_sha256 = d4a1cf9a...`) and `ppl083_experiments.py`, line-by-line soundness audit (0 defects), independent clean-room re-verification of all `15,873` roots and `27,132` leaves (`21,032` interval / `6,087` Farkas / `13` rigidity certified against true algebraic `S*` with tightest margin `2.2%`), `S*` non-exclusion (including exact frame-0 `x = U/2` boundary points), `5,974` propagate property tests, `3,040` LP Farkas attacks, and `14` tamper controls. Trusted base: CPython big-integer/`Fraction` arithmetic + hand-verified inference rules; **not formally verified in Lean**. Combined with Paper 1 `[V]` (`h(7) = 1, h(8) = ∞`), this establishes non-monotonicity **`h(7) = 1, h(8) = ∞, h(9) = 1`** (`[V]`, computer-assisted).
    - **`n = 10..20` upper-bound configurations (`C029`):** all 10 Newton boxes (`n = 10..14, 16..20`), 3 figure reconstructions, and exact `Q(t)` quintic (`n = 15`) pass independent Krawczyk/exact checks as **local existence / upper bounds `D(n) <= D_box` only**. Numerical rigidity/rattler facts at certified centers: `n = 10` (`d_f = 0`, 0 rattlers), `n = 11` (`d_f = 2`, 10-point core `d_f = 0`, vertex 2 zero-contact rattler, Newton dim `5`), `n = 12` (`d_f = 0`, `D^2 = 5 + 2*sqrt(3)`), plus unremarked zero-contact rattlers at `n = 18` (vertex 9) and `n = 20` (vertex 12).
    - **`lean_ppl083.zip` (`10.5281/zenodo.24814202`, `C030`):** builds offline (`v4.36.0` + Mathlib `fc4f59e5...`, 0 errors under `warningAsError = true`), standard axioms only (`0` `sorry`/`axiom`/`native_decide`), `#print axioms` identical to `audit.txt`. Scope `[V]`: proves 19 abstract engine lemmas + scalar/combinatorial facts; **none states Theorem 1.1, `h(9) = 1`, Corollary 1.2, any `n <= 20` bound, Theorem 1.3, or Prop. 5.1**.
  - **Remaining `[L]` / `[U]`:** Global optimality, `D(n)`, and `h(n)` remain **`[U]`** for `n = 10` and all `n >= 12` (`n = 11` is now independently proved `[V]` in `C035`–`C036` below); C# heuristic `Search.cs` ("no improvement for `10 <= n <= 15`") and small-`n <= 8` citations in Table 3 remain **`[L]`** (`C031`).
  - **Impact on Project 103 locks/splits:** Zero conflict with `S1`–`S4`, `N_DEV`, `N_CONFIRM`, or any `[V]` ledger entry. Premise `C008` is now unconditionally annotated for `n = 9` via `C029` and for `n = 11` via `C035`–`C036` without overwriting historical rows (`I7.b`).

## Cycle 30 Verified Computer-Assisted Breakthrough (`Spec 006` / `Audits 007–008`)

- **Theorem (`C035`–`C040` `[V]`, `research/audits/007-cycle30-n11-proof-l3-audit.md` & `research/audits/008-cycle30-n11-bonus-theorems-l3-audit.md`):**
  - **`D(11) = sqrt(z_11*) = 2.86745450036900335944849276482504976378...`**, where `z_11*` is the unique root in `(8.22, 8.23)` of the irreducible quartic `P_11(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19`.
  - **Global Core Structure (`C039` `[V]`):** **Every** optimal 11-point unit-separated planar set `A ∈ Ω(D(11))` (no `m`-minimality assumption) is isometric to `B_10* ∪ {p}` for some `p ∈ P̄(B_10*)`, and therefore contains the unit equilateral triangle `(v_7, v_8, v_9)` (exact verified `n = 11` every-minimiser instance of Erdős #99, contrasting with triangle-free `n = 9`).
  - **`h(11) = ∞` (`C036`, `C038` `[V]`):** `p ↦ [B_10* ∪ {p}]` is surjective onto `Ω(D(11))/E(2)` and injective at active degree `<= 2` (in particular on `B_{1/20}(p_11^cert)`) by the 3-line contact-graph proof of `|Sym(B_10*)| = 1` and active core degrees `[3,4,3,3,4,3,3,5,4,4]`. First certified `n >= 9` with `h(n) = ∞`, proving alternating non-monotonicity `h(7) = 1, h(8) = ∞, h(9) = 1, ..., h(11) = ∞`. (Informational note only, not claimed: `deg >= 3` boundary injectivity holds numerically with `0.31` 9-subcore margin; 2-disk topology of `P̄(B_10*)` is unclaimed.)
  - **Artifacts & Trusted Base:** Bit-frozen `proofs/n11_exact/n11_certificate.json.gz` (`7daa2ece...`, `75,790` Grid B roots, `877,040` leaves, `n_unknown = 0`, strict JSON integer type cleanliness `0` floats/`0` bools `C040`), zero-dependency pure-Python stdlib verifier `proofs/n11_exact/verify_n11_certificate.py` (`d856fec6...`, `-B -I -S` `PASS`), independently replayed `100%` clean-room by unexposed `L3` Verifier + `138/138` non-exclusion + `10/10` arc descent + `371`-config (`2,317`-leaf) whole-pocket stress test + `39/39` tamper rejections. Trusted base: CPython big-int/`Fraction` arithmetic + short pen-and-paper reductions (not yet formalized in Lean 4).
