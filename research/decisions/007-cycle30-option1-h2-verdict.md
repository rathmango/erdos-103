# Decision 007: Cycle 30 Option 1 (`H2` `n = 11` Kill-Test) Independent `L3` Verdict & Post-Gate Branch

- Status: accepted (gate record; next branch pending PI selection + mandatory `I3` blind abduction before any `Spec 005 v3`)
- Date (UTC): 2026-12-06T15:55Z
- Trigger: Completion of Cycle 30 Option 1 (`research/specs/005-cycle30-h2-killtest.spec.md`, `research/specs/005-cycle30-h2-killtest-v2.spec.md`) and independent zero-import `L3` audit (`research/audits/006-cycle30-h2-killtest-l3-audit.md`).
- Facts used: `C029`–`C034` (`research/ledger.md`), `research/oracle.md`, `research/audits/006-cycle30-h2-killtest-l3-audit.md`.
- Artifact hashes preserved (`I7.a`):
  - `experiments/cycle30_h2_killtest.py`: SHA-256 `0b8f0d5eb953e18d...`
  - `experiments/results/cycle30_h2_killtest.json`: SHA-256 `865766f95f0b5c26...`
  - `research/seals/005-cycle30-h2-killtest.seal.json` (`3c19749`) & `research/seals/005-cycle30-h2-killtest-v2.seal.json` (`6de5686`): both `assay verify` PASS (`[V]`).

## Verified Gate Outcome (Accepting `L3` Audit 006 in Full)

1. **Gate 1A (`B_10*` Exact Algebra, Lemma 3.1 Rigidity, Rattler Disk, `n = 10, 12` Rigidity): `PASS [V]`** (`C032`).
   - Exact irreducible quartic `P_11(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19`, `sqrt(z_11*) = 2.86745450036900335944849276483...`, `L_11 = 136,932,555,224,861`.
   - All `6` core diameter frames have `d_f = 0`, unique positive self-stress (`min/max = 0.114734`), and interval-rigorous Lemma 3.1 radii `R_10_grid >= 55,411` (`16.5×` margin above `1e-4`).
   - Rattler open disk at `(451103/10^6, 950717/10^6)` has interval clearance `eps >= 0.052310187` (`52×` margin), proving the implication `D(11) = sqrt(z_11*) => h(11) = ∞` `[V]` (global optimality premise `[U]`).
   - `n = 10` (`min R_grid >= 64,001`) and `n = 12` (`min R_grid >= 322,256`) are both locally rigid (`d_f = 0`, 0 rattlers).
2. **Gate 1B-v2 Standard-Axiom Lean 4 Route: `KILL_LEAN [V]`** (`C033`).
   - Grid B (`4×8` rectangular `dx = 1/4, dy = 7/32`) is zero-loss `[V]` and cuts canonical `n = 11` roots `67.6×` (`5,126,956 -> 75,790`, ordered list SHA `fb41485f...`).
   - Deterministic lower bound `EXACT_LB = 229,596 > 10^5` at `B_cap = 500` (`519,051` at diagnostic `B_cap = 5,000`, where `75,753 / 75,790 = 99.951%` of all roots close in `334,014` leaves and `37` remain open). Standard-axiom Lean 4 end-to-end B&B is decisively killed.
3. **Gate 1B-v2 External Compiled B&B Route: `BLOCKED / [U]` (Proposer's `PASS_EXTERNAL_ONLY_KILL_LEAN` NOT Upheld)** (`C033`, `C034`).
   - The engine is sound (`[V]`, 0 false exclusions across 41 adversarial descents) but **structurally incomplete (`[V]`)**: the rattler pocket is bounded by a `0.106748 rad` arc of vertex 4's diameter circle, producing a 1-parameter rotational continuum of rattler-anchored `(p_11, v_4)` placements hitting `7` Grid B roots (`23791, 23817, 23840, 23909, 24347, 29776, 34045`). Core-anchored rigidity templates can never close them (`41/41` descents hit `w <= 1` at depth `253–298`; `>= ~3.3 × 10^6` unresolved unit boxes `[E]`).
   - The `5.71 × 10^5` Knuth estimate (`CI95 [3.33e5, 9.97e5]`) is `[E]` low-biased (hard-stratum Knuth underestimated `n = 9` by `-57.8%`, `887` vs `2,101`, and `0/4,000` depth-capped walks cannot detect thin 1D tubes) and is **not** a valid certificate size for a non-terminating engine.
   - Four spec-compliance defects recorded transparently (`C033`): `n = 9` true engine tree is `27,126` (not `27,005`), `1B-v2.4` figure check silently skipped (`row["packing"]` nesting; figure rattler has 3 unit / 0 diam contacts), v1 hull diagnostic dropped, and `n_unknown` mislabelled in JSON.

## Decision & Protocol Guard (`I3` Triggered)

- **Immediate action:** Record the verified outcome (`KILL_LEAN [V]`; `External H2 BLOCKED / [U]`; `Gate 1A PASS [V]`), preserve all artifacts on `research/cycle30`, and **halt before any re-spec or solver engineering**.
- Because Gate 1B-v2 produced a verifier disagreement + structural incompleteness finding, **`assay I3` / `AGENTS.md` Rule 1 mandates a fresh uncontaminated blind abduction BEFORE any `Spec 005 v3`** (e.g. evaluating rotation-invariant / re-normalized 10-point subcore rigidity closure or proved WLOG non-rattler anchor rules against the remaining `37` hard roots).
- **Pending PI Selection Among Three Clean Branches:**
  - **Branch 1 (New Blind `I3` Abduction → `Spec 005 v3` External `H2` Fix Test):** Feed ONLY the verified raw facts (`C029`–`C034`, incl. `75,753/75,790` closed in `334,014` leaves, `37` open, `7` rattler-anchored continuum roots) to a fresh uncontaminated Carbon High session to assess whether a sound rattler-aware closure rule (re-normalized 10-point subcore rigidity / WLOG anchor rule) makes a finite compiled `D(11) & h(11) = ∞` certificate genuinely tractable, vs killing external `H2` cleanly.
  - **Branch 2 (Scope Pivot to `H3`):** Pivot explicitly to unconditional `limsup_{n->∞} c_n <= √3/2 - κ_0` in Lean 4 (starting with adversarial hybrid packing kill-test).
  - **Branch 3 (`H1` Clean Halt):** Stop active Erdős #103 cycles cleanly with all verified artifacts preserved (`C001`–`C034`).
- **Exposure impact:** `N_DEV` `explore_trials = 30` (updated in `research/oracle.md`); `N_CONFIRM` untouched (`confirm_peeks = 1/1`, `evaluated_confirm_sizes = []`); zero edits to any frozen Lean module (`S1`–`S4` intact).
- **Exact `n_unknown` (`I6.c`):** Gate 1A = `0`; `n = 11` Grid B roots without exact leaf count = `156` (`B_cap = 500`), `37` (`B_cap = 5,000`), `7` proven unresolvable by current engine; `n = 9` = `0` (`27,126` exact).
