# Decision 002: Cycle 28 Audited Gate Verdicts & Cycle 29 Handoff

- Status: accepted
- Date (UTC): 2026-12-06T03:52Z
- Trigger: Completion of Track 28-1 Lean 4 build, Track 28-2 sealed `N_DEV` execution, and independent `L3` zero-import audit (`research/audits/001-cycle28-l3-audit.md`).
- Facts used: `C009` `[V]`, `C010` `[V]`, `C011` `[V]`, `C012` `[V]`, `C013` `[V]`, `C014` `[L]`, `C015` `[E]` (`research/ledger.md`).
- Mechanisms evaluated (against pre-registered `Spec 001` & `Spec 002` seals):
  - **Track 28-1 (`H2` Deductive Lean 4 — `Erdos103/PocketSwitchObstructions.lean`):** **PASS `[V]`**. All 7 locked theorems + `singleVertexFreeSpace` match `Spec 001` verbatim (`statement_amendments = 0`), 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, 0-line diff on all 56 frozen `Erdos103/*.lean` modules + `Challenge.lean` + `Solution.lean`.
  - **Gate 28A-1 (`H1(a)` Passive-Rattler Re-Centering):** **FAIL (`3/4 >= 500`) `[V]`** under strict pre-registered threshold (`506_c22win` has `|T₁(V_core_ids)| = 496`, `|T₁(K₀)| = 186`, vs `|T₁(all n)| = 500`; operational definition explicitly fixed to `V_core_ids` / `K₀`, zero post-hoc rescoring per C1/`I4.b`). Mechanistically, `H1(a)` is confirmed: `4/4` large cores jumped from `-10^{-11}` to `>= 1 - 10^{-60}` with `V_core_gn` bit-for-bit frozen and `|T₁(V_core_ids)|` rising from `0` to `{496, 827, 2212, 2242}`.
  - **Gate 28A-2a (`H1(b)` Contact-Activated Jamming):** **FAIL (`0/4`) `[L]`** (`26C_n1165`, `26C_n1395`, `26C_n1573`, `27B_win_n1573` all persisted in `failed_zero_cables`; `27B_win_n697` converged `[V]` at `res = 1.54e-78`).
  - **Gate 28A-2b (`P4/P3b` Mobility-Collapse Null):** **WEAKEN (`WEAKEN_NULL_MOBILITY_PERSISTS`) `[V]`** with explicit `n_unknown = 2` (D2/D3): `28A2_g2_506_c22win_final` achieves an infinitesimally rigid (`d_f = 0`), strictly proper Stiemke-prestressed, asymmetric (`|Sym(A)| = 1`) core at `D = 23.29651196` while STILL retaining `n_mob = 13 > 0` mobile vertices; `1483_uncon_c24win` (`d_f = 6`, 6 degree-2 collinear-strut flexes, `β* = 0` structurally `≤ 0`) and `c25_winner_1573` (re-jam LP fail) are classified `[U]`.
  - **Gate 28B (`H2` vs `H4` Pocket Topology):** **`H2` PASS `[V]`** (strengthened by `L3` D1 correction: **0/153** mobile sites across 7 cores have `π₀ ≥ 2`, `0` vacancies, `k_disc^(m=1) = 0`; every obstructed straight chord connects continuously via certified 110-digit circular boundary arcs inside `F(A \ {v})`); **`H4` KILL `[L]`** (`0/124` tested `m ∈ {2, 3}` clusters produced a barrier-separated locally jammed switch).
  - **Gate 28C (`H3` Zero-Phase Cosine Bragg Commensurability):** **FAIL `[V]`** (`corr(Δc_n, -cos(π φ_B)) = 0.1986 < 0.50`; `max |a₃| = 0.2311 ≤ 0.30` satisfied; `n ∈ {61, 91}` did not beat `1 / sin(π / 6k)`).
- Killed:
  - Single-vertex (`m = 1`) discrete pocket switching on current `N_DEV` heuristic optima (`H2` confirmed at `0/153` `π₀ ≥ 2` `[V]`).
  - Simple SLTP-only contact activation as sufficient to cure `failed_zero_cables` at `n >= 1165` (`H1(b)` `0/4` FAIL `[L]`).
  - Zero-phase `-cos(π φ_B)` Bragg modulation (`H3` zero-phase FAIL `[V]`).
  - Naive `m ∈ {2, 3}` localized pocket switching inside current `N_DEV` rattler clusters (`H4` `0/124` `[L]`).
- Decision: Close Cycle 28 cleanly and enter Cycle 29 via fresh blind `I3` abduction armed with four verified Cycle 28 facts:
  1. Single-vertex free spaces under `h(n) < ⊤` are proved finite/path-disconnected (`PocketSwitchObstructions.lean`, `[V]`), while all `153/153` empirical mobile sites on `N_DEV` cores (including the infinitesimally rigid `d_f = 0`, `|Sym| = 1`, `n_mob = 13` `506-final` core) are connected positive-area rattle slivers (`π₀ = 1`, `[V]`).
  2. Structural degree-2 collinear-strut chains (`1483-final` `d_f = 6`, D2) prevent `β* > 0` without breaking the chain — explaining why `d_f > 0` cores stall at `β* = 0`.
  3. Why large `n >= 1165` micro-odd winners still trigger `failed_zero_cables` under `tol = 1e-6` Stiemke confirmation remains open `[U]`.
  4. Exploratory post-hoc `[E]` signal `C015` (`corr(Δc_n, -sin(π φ_B)) = +0.6836`, `R = 0.7119`) warrants independent evaluation in a fresh Cycle 29 blind abduction and (if selected) pre-registered test on disjoint `N_DEV` sizes with persisted coordinates.
- Exposure impact: `N_DEV` `explore_trials` incremented `27 -> 28`; `N_CONFIRM` `confirm_peeks` unchanged at `1` (`evaluated_confirm_sizes = []`; procedural `ls` `lstat` disclosure recorded in `research/audits/001-cycle28-l3-audit.md` §4 with zero bytes read and zero metadata displayed).
- Verification: `L3` independent verification completed (`research/audits/001-cycle28-l3-audit.md`).
- Open `[U]`:
  - Group II `n_unknown = 2` (`1483_uncon_c24win` degenerate `β* = 0` chain flexes; `c25_winner_1573` re-jam LP failure).
  - Exact mechanism causing `failed_zero_cables` on `n >= 1165` micro-odd winners (`26C_*`, `27B_*`).
  - Whether true global minimisers at `n = 506` (and large `n`) retain `n_mob > 0` (which by `PocketSwitchObstructions.lean` would immediately force `h(n) = ⊤`!) or collapse to `n_mob = 0` at strictly smaller global `D(n)`.
  - Whether the post-hoc `π/2`-shifted Bragg phase oscillation (`C015`, `[E]`) replicates out-of-sample on fresh `N_DEV` sizes.
