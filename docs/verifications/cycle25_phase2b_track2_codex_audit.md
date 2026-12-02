# Cycle 25 Track 2 Phase 2B Independent Audit (Codex `gpt-6.2-sol xhigh`)

**Verdict: PASS WITH CAVEATS.** The exact certificates, coordinate oracles, pocket families, and all four pre-registered verdicts reproduced independently. The requested zero-warning metadata check failed because the sealed artifact records **19,892** captured SciPy/HiGHS option-forwarding warnings (verified independently on SciPy 1.18.1 to be harmless option-forwarding diagnostics from successful solves).

## Seal and Provenance

- [V] Scope as of 2026-12-02 22:26 UTC. HEAD was `f97b6bf803055a5cee1814208b1c5e1e6db2ef82` on `research/cycle25`. The diff from seal `6f2318df38b652777e37446004049e0cf6727b3e` adds strictly the two declared result artifacts (`experiments/results/cycle25_postgn_chiral_pockets.json` and `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`). Both name the seal commit. Start time was `2026-12-02T22:05:11.303463Z`, `14.303463` seconds after the seal commit. There were no staged or audited-artifact worktree changes.
- [V] Both artifacts parsed with strict rejection of non-finite JSON literals. All six input SHA-256 digests matched the sealed source literals, result metadata, and live bytes. Both Cycle 24 references matched their source records (`winner_c40_lo_str`). The manifest reports `holdout_confirm_peeks = 1`. A recursive scan found zero forbidden-size experiment records (`N_CONFIRM` appears only as policy metadata). The verifier performed zero holdout file accesses and zero repository writes.
- [V] The warning count reconciles as `326` baseline, `454` upgrade, `332` buckle-slot, `18,779` Arm 25B counts, and `1` parent-process count (`= 19,892`). The sealed wrapper increments cumulative worker counters for SciPy option-forwarding diagnostics and the collector sums those counters. A standalone SciPy 1.18.1 LP reproduced the forwarding warning with a successful solve. All exact certificate and gate checks below passed independently.

## Exact Coordinates and Arm 25A

- [V] Recomputed every pairwise squared distance with exact Python integers for all **15** persisted coordinate sets. All cardinalities, positive minima, and exact extrema matched. Independent 170-digit interval arithmetic certified strict enclosure by every reported diameter and quality interval associated with those sets. All 11 `Q = 10^{85}` retention bounds passed, with maximum drift below `1.952e-75` against the `1e-7` limit. The seven baselines were checked against the pinned coordinates; the four control upgrades were checked against their recorded `Q = 2^{40}` integer extrema.
- [V] `217_c0` has `208` core vertices, `456` struts, and `22` cables. Exact modular elimination at prime `1,000,000,007` gave rank `413` (`= 2 * 208 - 3`). Exact maximum activity residuals were below `4.399e-85` for struts and `5.335e-84` for cables. An independent 30-bit integer-compression bound with outward interval arithmetic yielded `sigma_low > 0.03444023`, residual norm upper bound below `1.178e-85`, and `delta_cert > 2.17653e-5`, validating the published directed bounds and certifying `E_+ = ∅ [V]` on the labelled core (`first_order_rigid_full_Vstress`).
- [V] Exact `Fraction` checks minimized each squared-distance quadratic on its full closed ray segment and bounded the maximum at endpoints, independently verifying all `9` mobile witnesses on `217_c0` and all `14` on Branch Ia `506_freshwin` (probe set size `16`, with `2` zero witnesses), including dyadic segment lengths and normalized displacement bounds.
- [V] All five probe/peel records (`probe_legacy_pre`, `probe_norm_pre`, `probe_norm_post`, `peel_post`, `peel_pre`) were present for each of the 11 Arm 25A certificates. Terminal LP failure flags (`any_norm_lp_failure`) were all `False`. The sole `extra_stage_lp_failure = True` matched a failed first normalized pre-strip attempt on the `1483_uncon_c24win` control, followed by a retry ending at the strip cap (`failed_eplus_cap`). Classifier telemetry and 20-slot dispatch reconciled exactly: 4 controls dispatched and upgraded, 4 `506_freshwin` kicks skipped (`n_geom_open = 0`), and 12 kicks skipped across 3 unavailable classifiers.

## Arm 25B and Normal-Arc Support Fourier Spectra

- [V] All 56 run IDs, 20 shared seed groups, both eligibility flags (`eligible_d1_radius`, `eligible_d0_stopcode`), selection flags, and 4 factorial cells matched. Each shared group had identical recorded entry and seed SHA-256 hashes. Recomputed all 56 oracle intervals from recorded integer extrema and verified deterministic winner selection by `(c_lo, c_hi, run_id)`. The four winners' extrema and active cable counts were also checked directly from coordinates:

| Size | Exact `Q = 2^{40}` Lower Endpoint (`c_lo`) | Exact `Q = 2^{40}` Upper Endpoint (`c_hi`) |
| ---: | --- | --- |
| `697` | `0.305900817633649303051472559261116238850517067` | `0.305900817633649303051472559261116238850517068` |
| `1573` | `0.235774919850346497810073546927488383736069467` | `0.235774919850346497810073546927488383736069468` |

- [V] Recomputed all 11 support Fourier spectra (`k = 2..12`) independently from the exact integer convex hull using an equivalent closed form via the edge-length measure of `h'' + h`. All 10 unconstrained configurations matched and exceeded `odd_fraction > 0.988` (minimum `≈ 0.9883567357100085` on `1261_uncon_win`; maximum `≈ 0.9999572201628558` on `c25_winner_697`). The `1483_d6_c22win` configuration is exactly centrally symmetric (`odd_fraction = 0`, reported `4.6746e-94` numerical residue below threshold).

## Arm 25C and Sealed Decision Gates

- [V] Exact hull sizes were `37`, `61`, and `72` for `217_c0`, `506_freshwin`, and `697_c22win` respectively. Enumerating all cyclic and reversed hull distance-preserving permutations proved `|Aut_int(E)| = 1` on each. Both `217_c0` (`k = 3`, `quotient_lb = 8`) and `506_freshwin` (`k = 6`, `quotient_lb = 64`) passed all 6 `IsPocketSwitchFamily` clauses, exact shell extrema `(s_B == s_0, b_B == b_0)`, strict interior membership, and exact squared `2.2`-separation (`25 * d2 >= 121 * s_0`). `697_c22win` had an empty probe set (`no_probe_set`), null `quotient_lb`, and exploratory `[E]` tag.
- [V] Independently enumerated ALL **`8`** full 217-site configurations and ALL **`64`** full 506-site configurations. Every configuration preserved the exact baseline separation `s_0`, exact baseline diameter `b_0`, and exact convex hull `E`, and exact full all-pairs squared-distance multiset multiplicities proved **all 8 (`n = 217`) and all 64 (`n = 506`) configurations pairwise non-congruent**!

| Gate | Branch | Reproduced Verdict |
| --- | ---: | --- |
| `Gate 25A-Diag` | 4 | `MIXED_25A_Diag_PartialRecoveryOrResidualFailure [V/E]` |
| `Gate 25A-Buckle` | 1 | `UNRESOLVED_25A_Buckle_MissingRunOracleOrStraddle [E]` |
| `Gate 25B` | 4 | `CLIFF_NARROWED_1573_0230_to_0250 [V/E]` |
| `Gate 25C` | 2 | `VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]` |

All numerical checks used independently written in-memory verifiers with zero imports of any repository experiment or audit script.
