# Decision 003: Cycle 29 Dual-Track Direction (Collective Free Spaces, Chiral Sector Switches, Certification Repair, Vacancy Surgery & Out-of-Sample Bragg Test)

- Status: accepted
- Date (UTC): 2026-12-06T04:29Z
- Trigger: `I3.a` — launch of Cycle 29 following `L3`-verified Cycle 28 outcomes (`C009`–`C015`).
- Facts used: `C001`–`C015` (`research/ledger.md`, `research/audits/001-cycle28-l3-audit.md`).
- Mechanisms considered (`>= 3`, incl. null + artifact): `P1` (collective `F_k(B)` + collinear deg-2), `P2` (out-of-sample `-sin πφ_B`), `P3` (`failed_zero_cables` forensics + `506` basin search), `P4` (null suboptimal mirage + look-elsewhere artifact), `H1` (null self-braced vacancy-arch annihilation), `H2` (artifact rank-2 conical peeling + cable-pinned outward activation), `H3` (Maslov-Bessel dual-Wyckoff Bragg physics with `|a₃*| = √3/12`), `H4` (small-$n$ rattler BnB), `H5` (`D_3` antipodally decoupled chiral mantle-sector isomers).
- Killed / Deferred:
  - `P1_collinear`: killed (already proved in `DegreeTwoContractionAndStressDuality.lean`).
  - `H4` (`n ∈ [9, 20]` exact spatial BnB): deferred (already mapped to `{11, 18, 20, 21}` in Cycle 6 + 2,968-line `Eleven.lean`; its deductive contrapositive engine is proved directly in Track 29-1).
- Decision: Execute Cycle 29 under pre-registered seals (`Spec 003` & `Spec 004`, zero `N_CONFIRM` exposure):
  1. **Track 29-1 (Deductive Lean 4 — `Erdos103/SectorPatchSwitch.lean`):** Lock `Spec 003` and prove 7 theorems combining `P1_collective_FS` (`finite_collectiveFreeSpace_of_h_lt_top`, `not_joinedIn_collectiveFreeSpace_of_h_lt_top`, `h_eq_top_of_strict_collective_clearance`) and `H5` (`isMinimiser_of_sectorPatchSwitch`, `patchState_injective`, `two_le_h_of_orderThree_chiral_sectorSwitch`, `pow_two_le_mul_h_of_scaffold_stabilizer_bound`), `sorry`-free, zero `native_decide`, standard axioms only, 0-line diff on all 57 frozen modules.
  2. **Track 29-2 (Sealed `N_DEV` Empirical Campaign — `Spec 004`, ALL winning coordinates persisted for `L3` `[V]` audit):**
     - **Arm 29A (`P3 + H2`):** (29A-1) Zero-motion rank-2 conical peeling on `1483-final` (`1459 -> 1453`); (29A-2) Pre/post-peel boundary gap & `z_drop` forensics + cable-pinned outward contact activation + rank-2 conical peeling on `{26C_n1165, 26C_n1395, 26C_n1573, 27B_win_n1573}`.
     - **Arm 29B (`H1/P4 + H5`):** (29B-1) Non-local boundary-to-rattler vacancy annihilation surgery on `506-final` (`D = 23.29651196`, `n_mob = 13`); (29B-2) Symmetry-constrained `C_3` `(L,L,L)` vs `D_3` `(M,M,M)` vs scaffold-pinned & relaxed `(L,L,R)` test on `n ∈ {609, 678, 697}`.
     - **Arm 29C (`P2 + H3` vs `P4`):** Out-of-sample 12-size Bragg scan strictly inside the `N_CONFIRM`-free corridor `704 < n < 913` (`N_BRAGG_29 = [720, 735, 751, 767, 783, 799, 816, 832, 849, 866, 883, 901]`, `D/h_B ∈ [32.20, 36.05]`), comparing matched `4 D_6 (1a)` + `4 D_3 (1a/2b, incl. |a₃*| = √3/12)` + `4 unbiased random-disk` starts, persisting all 36 `Q = 2^40` winners, with sole primary gate `corr(Δc_n, -sin(π φ_B)) ≥ 0.55`.
- Exposure impact: `N_CONFIRM` `confirm_peeks` unchanged at `1` (`evaluated_confirm_sizes = []`); `N_DEV` `explore_trials` increments `28 -> 29` upon completion of `Spec 004`.
- Verification: `L2` fresh blind abduction completed (`research/debates/002-cycle29-abduction.md`); independent unexposed `L3` verification (`research/audits/002-cycle29-l3-audit.md`) scheduled after Track 29-1 and Track 29-2 complete.
- Open `[U]`:
  - Whether rank-2 conical peeling promotes `1483-final` (`1459 -> 1453`) directly to `d_f = 0` `[V]`.
  - Whether cable-pinned outward activation resolves `failed_zero_cables` on `n ≥ 1165`.
  - Whether boundary-to-rattler vacancy annihilation strictly beats `D = 23.29651196` and lowers `n_mob < 13` on `n = 506`.
  - Whether `C_3` `(L,L,L)` beats `D_3` `(M,M,M)` and preserves `D(LLR) = D(LLL)` on `n ∈ {609, 678, 697}`.
  - Whether `-sin(π φ_B)` replicates out-of-sample (`r ≥ 0.55`) on `N_BRAGG_29` (`n ∈ [720, 901]`).
