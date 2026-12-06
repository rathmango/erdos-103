# Decision 006: Post-Huang (2026) Re-Evaluation & Converged Strategic Options (Pending PI Selection)

- Status: accepted (PI selected Option 1: `H2` `< 45 min` `n = 11` diagnostic kill-test; sealed in `research/specs/005-cycle30-h2-killtest.spec.md`)
- Date (UTC): 2026-12-06T12:42Z
- Trigger: Completion of independent `L3` audit of Huang (2026, `research/audits/004-huang2026-l3-audit.md`) and converged blind two-stage `L2` abduction (`research/debates/003-cycle30-reassessment-abduction.md`).
- Facts used: `C001`–`C028` (`research/ledger.md`), `research/oracle.md`, `research/audits/004-huang2026-l3-audit.md`. Non-`[V]` inputs explicitly demarcated: Huang Theorem 1.1 (`D(9) = √z*`, `h(9) = 1`) and `n = 10..20` Newton boxes remain `[L]` pending Zenodo recovery; `lean_ppl083.zip` remains `[U]` (`C027`–`C028`).
- Mechanisms evaluated (`>= 3`, incl. null/negative-viability): Proposer frozen blind slate `M1`–`M4` (`17681ab1...`) × Abductor unanchored slate `H1`–`H5` (`a4140474...`).
- Explicitly Killed (immediate effect):
  - All large-`n` `N_DEV` heuristic optimization cycles and conditional multiplicity lemma-building.
  - `M2` (indirect asymptotic existential multiplicity via Morse/plateau/Maxwell counting).
  - `H5` (2-sorted `S_{n-b}`-symmetrized Cayley–Menger Moment-SOS).
  - `H4` (`liminf c_n >= 0.10` constant tightening & LG/twin refutations as an active cycle).
  - Standalone from-scratch `n = 9` B&B rebuild (deferred to direct Zenodo replay once Zenodo recovers).
- Decision (Three Clean PI Choices from Converged Debate 003 — Zero Unilateral Scope Pivot):
  1. **Option 1 (`H2` Strictly Capped `< 45 min` Diagnostic Kill-Test on `n = 11` + `n = 10, 12` Oscillation Check):** Pre-register and execute Gate 1A (exact 10-point subcore `B_10*` minimal polynomial `P_11(z)`, Lemma 3.1 radius `R_10 > 0`, positive open-ball slack `B_ε(p_11*) ⊂ F_1`, plus `d_f`/rattler check at `n = 10, 12`) and Gate 1B (hull-constrained Knuth tree-size estimate at `n = 11`, hard KILL if `> 10^5` leaves for standard-axiom Lean / `> 10^7` leaves external). Only if BOTH gates pass would full `h(11) = ∞` certification proceed; otherwise transition cleanly to Option 2 or 3.
  2. **Option 2 (`H1` Default — Honest Strategic Halt on Erdős #103):** Accept the Dual Algebraic-Transversality + Erdős-#99 Barrier and plausible oscillation of `h(n)`, stop active Erdős #103 cycles with zero forced continuation, and retain only a passive verification check to independently replay Huang's `10.5281/zenodo.24814202` deposit once Zenodo restores service.
  3. **Option 3 (`H3` Explicit Scope Pivot — Unconditional `limsup c_n <= √3/2 - κ_0` in Lean 4):** Explicitly pivot from `h(n)` to foundational `D(n)` asymptotics to formalize the Groemer–Voronoi + Read–Shockley + Ring-1 phase-drift proof breaking Oler's 1961 `√3/2` ceiling unconditionally in standard-axiom Lean 4 (first passing a pre-registered adversarial hybrid packing kill-test).
- Exposure impact: Zero `N_DEV` trials added (`29 cycles` unchanged); zero `N_CONFIRM` access (`confirm_peeks = 1`, spent, strictly untouched); zero edits to any frozen Lean module (`S1`–`S4` intact).
- Verification: Independent `L3` audit completed on Huang (2026) (`research/audits/004-huang2026-l3-audit.md`); blind `L2` abduction converged (`research/debates/003-cycle30-reassessment-abduction.md`).
- Open `[U]`:
  - Exact algebraic slack `ε > 0`, `R_10 > 0`, and realistic B&B leaf count at `n = 11` (Option 1 kill-test; `n = 10, 11, 12` certified center `d_f` and rattler facts already resolved in `Audit 005` §5).
  - Global optimality, `D(n)`, and `h(n)` for all `n >= 10` (`C031`).
  - Whether PI authorizes Option 1 (`H2` kill-test), Option 2 (`H1` halt), or Option 3 (`H3` scope pivot).

## Addendum (2026-12-06T14:28Z — Post-Zenodo Recovery `L3` Audit 005)

- Zenodo recovered (`HTTP 200 OK`) and both versions under concept DOI `10.5281/zenodo.24812564` were retrieved, hash-verified, and independently audited in `research/audits/005-huang2026-zenodo-l3-audit.md` (`C029`–`C031`).
- **Resolved items previously blocked in `Decision 006`:**
  1. **`C027 -> C029 [V]`:** Huang Theorem 1.1 (`D(9) = sqrt(z*)`, `h(9) = 1`), Corollary 1.2 (`n_0 >= 10`), and all `n = 10..20` upper-bound Newton/quintic certificates are independently verified (`[V]`, computer-assisted for Thm 1.1; upper bounds only for `n = 10..20`). Non-monotonicity `h(7) = 1, h(8) = ∞, h(9) = 1` is now `[V]` (computer-assisted).
  2. **`C028 -> C030 [V]`:** `lean_ppl083.zip` (`10.5281/zenodo.24814202`) builds offline cleanly (`0` errors, standard axioms only), and its exact boundary is `[V]`: 19 abstract engine/scalar/combinatorial lemmas; none states Theorem 1.1, `h(9) = 1`, Corollary 1.2, or any `n <= 20` bound.
  3. **Impact on Options 1–3:** The passive Zenodo replay previously deferred inside **Option 2** is now complete. For **Option 1 (`H2` kill-test)**, `Audit 005` §5 already verifies numerical rigidity/rattler structure at the certified upper-bound centers: `n = 10` (`d_f = 0`, 0 rattlers), `n = 11` (`d_f = 2`, 10-point core `d_f = 0`, vertex 2 zero-contact rattler, Newton dim `5`), `n = 12` (`d_f = 0`, `D^2 = 5 + 2*sqrt(3)`), plus additional zero-contact rattlers at `n = 18` and `n = 20`. All three options remain pending PI selection without unilateral scope pivot.
