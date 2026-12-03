# Cycle 26 Phase 2B Independent Zero-Import Track 2 Audit

**Branch:** `research/cycle26`  
**Pre-Execution Seal:** `fc9037597330a3f4aa461101912f04fe792e5ce4`  
**Sealed Result Commit:** `4addfbe27bbf0d9c2ae6a88e987b8e91d84e7edc`  
**Independent Verifier:** Codex `gpt-6.2-sol` (`xhigh`) — strictly read-only, zero imports from repository experiment or prior audit scripts, zero access/stat to the sealed Cycle 19 holdout file.

**Overall Disposition:** **ALL NUMERICAL RESULTS, CERTIFICATES, POCKET FAMILIES, WINNERS, AND ALL 3 PRE-REGISTERED GATES INDEPENDENTLY VERIFIED (`[V]`)**, with two non-blocking artifact/sign-off caveats logged below (strictly preserving sealed results without post-hoc modification):
1. **Declared holdout manifest (`meta.n_confirm_holdout`):** The JSON metadata intentionally lists the 10 forbidden holdout sizes under `meta.n_confirm_holdout`. Zero holdout sizes appear in any evaluated run, target, roster, or coordinate record (`confirm_peeks = 1` strictly preserved).
2. **`506_c22win` exploratory buckling kick coordinate frame:** `arm_26a.certs.506_c22win.prestress_diag.kick_q40` logs an improving kick (`c_40 ≈ 0.31693354`, `+1.51044e-5` above base) without saving its final `Q = 2^40` coordinate frame in `coords.json.gz`. Accordingly, that archived kick value is treated strictly as `[E]` unpersisted telemetry, while the verifier's own independent kick-and-refine from the exact `d_f = 1` mode independently produced a strictly stronger `[V]` certified `Q = 2^40` witness (`c_40 > 0.31693510995256`, `+1.66771e-5` above base).

---

## 1. Provenance and Integrity (`[V]`)

- `git diff fc90375..4addfbe` modifies strictly the two Cycle 26 result files; worktree and index checks clean.
- Both JSON documents passed strict finite-number (`allow_nan=False`) and duplicate-key checks.
- `meta.git_head == fc9037597330a3f4aa461101912f04fe792e5ce4`, `meta.unexpected_warnings_captured == 0`, `meta.confirm_peeks == 1`.
- All 7 pinned SHA-256 hashes match `meta.tracked_inputs_sha256` and the allowlisted input bytes; `coords_gz_sha256 == 53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9` matches `cycle26_stiemke_connelly_pockets_coords.json.gz` (23 coordinate entries).

---

## 2. Arm 26A Verification (`[V]`)

- All 9 `Q = 10^{85}` bases matched independent all-pairs Python-integer extrema and 155-digit outward `mpmath.iv` enclosures, with maximum retention drift `~1.952e-75 <= 1e-7`.

| Target | Verified defect (`c_85`, rounded) | GN drops | Recorded final GN residual | Verified Step-7 mobile/probed |
| --- | ---: | ---: | ---: | ---: |
| `217_c0` | 0.36919551451037 | 0 | 1.13e-88 | 9/9 |
| `506_c22win` | 0.31691843279678 | 2 | 4.00e-81 | 16/21 |
| `506_freshwin` | 0.31913799163630 | 45 | 5.65e-23 | 0/0 |
| `697_c22win` | 0.30287145467342 | 45 | 1.98e-10 | 0/0 |
| `c25_winner_697` | 0.30590081763365 | 45 | 1.82e-23 | 0/0 |
| `1261_uncon_win` | 0.28119344610371 | 45 | 6.53e-23 | 0/0 |
| `1483_d6_c22win` | 0.31580993421201 | 45 | 1.13e-22 | 0/0 |
| `1483_uncon_c24win` | 0.32497237434784 | 45 | 6.52e-22 | 0/0 |
| `c25_winner_1573` | 0.23577491985035 | 45 | 1.59e-22 | 0/0 |

- **Branch Ib `217_c0` (`[V]`):** 208 vertices, 456 struts, 22 cables; max squared-activity deviations `3.922e-85` (struts) and `5.526e-84` (cables) `< 10^{-70}`; exact mod-`1000000007` rank `413 = 2*208 - 3`; independent 30-bit exact integer Gershgorin + 165-digit outward residual certified `sigma_low > 0.03444023`, `||M omega||_2 < 1.369e-85`, and `delta_cert > 2.17653e-5`; all 9 complement Step-7 rays verified.
- **`506_c22win` Connelly prestress (`[V/E]`):** 485-vertex candidate core (`confirm = ok_below_1e7`, `max_z = 2.123e-9`), SVD rank `966`, left nullity `4`, `d_f = 1` nonrigid mode. Independent replay confirmed Virial rotational residual `5.65e-18` (archived `2.27e-17`), `min_eig_Q_ipm = -0.0105096067636814` (archived `-0.0105096067636721`), `beta_star = -0.0105096067636815` (archived `-0.0105096067636799`), and `accel_delta2_opt = -0.00525480338176211` (archived `-0.00525480338188360`). Independent kick-and-refine along either sign of the mode yielded full-cloud `Q = 2^{40}` witnesses with outward-certified `c_40 > 0.31693510995256` (`+1.66771e-5` above base).
- Remaining 7 targets cleanly hit `gn_pre_strip_failed` after 45 drops (`Branch Ia`, `oracle85_ok = True`).

---

## 3. Arm 26B Verification (`[V]`)

- **Matched `det2 > 0` strict-interior baselines:** `25A_base_217_c0` (`180` strict interior, `3` certified mobile rays, `ok`) and `25A_base_506_freshwin` (`445` strict interior, `11` certified mobile rays, `ok`) independently verified via exact `Fraction` segment checks.
- **42 Expulsion Slots & 7 Qualifying Follow-Ups:** `217_c0` (`18` planned: `12` dispatched, `6` skipped cavities, `3` qualifying, all `3 -> 3` mobility); `506_freshwin` (`24` planned: `16` dispatched, `8` skipped cavities, `4` qualifying, all `11 -> 11` mobility). All 7 qualifying `Q = 2^{40}` frames and all stored Step-7 rays independently matched with `mob_reduced = False`.
- **Detached-`371` (`506_freshwin`):** exact `Q = 10^{85}` `(s_0, b_0)` preservation confirmed; post-SLTP `Q = 2^{40}` frame verified `c_40 ≈ 0.31913799164047` (`+4.17e-12` vs base).
- **Exact `IsPocketSwitchFamily` + `hullIsoCard = 1` (`[V]`):** Both `217_c0` (`k = 3`, `|Aut_int(E)| = 1`) and `506_c22win` (`k = 6`, `|Aut_int(E)| = 1`) satisfy all 6 exact clauses, `(s_B, b_B) == (s_0, b_0)`, and stronger `25 d^2 >= 121 s_0` cross-pocket separation. Exhaustive enumeration of all `8` (`217_c0`) and all `64` (`506_c22win`) configurations preserved exact `(s_0, b_0)` and convex hull and produced `8` and `64` pairwise distinct exact squared-distance multisets!

---

## 4. Arm 26C Verification (`[V]`)

- All 40/40 required runs present and eligible, all shared `seed_sha256 == init_array_sha256` match across paired gauges, all 40 exact cross-multiplied monotonic polish records verified (`38` accepted, `2` pre-polish retained).
- All 4 winners independently re-verified via exact big-int extrema, outward `mpmath.iv`, and independent discrete hull-curvature Fourier modes `k = 2..400`:

| Size | Winning seed (`G1_pinned3dof`) | Certified defect lower endpoint (`c_40_lo`) | `|h_hat(3)|` | Hurwitz–Blaschke gap (`K = 400`) |
| ---: | :--- | ---: | ---: | ---: |
| 697 | `s_micro3_h025_bow` | `0.274236689355465610` | `0.0952089488742338` | `0.00715559188068045` |
| 1165 | `s2_unbowed` | `0.262208350563875647` | `0.0160331582528622` | `0.00992330366507006` |
| 1395 | `s_micro3_h025_bow` | `0.247255077303556085` | `0.0248552399410686` | `0.01078698189695281` |
| 1573 | `s_micro3_h025_bow` | `0.251604254134197917` | `0.0480521179024924` | `0.0112952088359094` |

- Full outward-certified lower endpoint at `n = 1573`: `0.251604254134197917207057989949564539426409856` (`> 0.251604`).

---

## 5. Pre-Registered Gate Replay (`[V]`)

| Gate | Branch | Exact Verdict | Decisive Facts |
| :--- | :---: | :--- | :--- |
| **`Gate 26A-Core`** | **4** | `MIXED_OR_RESIDUAL_INSTABILITY [V/E]` | `N_f1 = 1` (`217_c0`), `N_f2 = 0`; Virial check passes and sole prestress eigenvalue (`506_c22win`) is negative (`-0.01051`). |
| **`Gate 26B-PocketsAndQuotient`** | **4** | `RETAINED_PARTIAL_POCKETS_OR_DIAGNOSTIC [V/E]` | `0` qualifying mobility reductions on both baselines; `2` verified asymmetric pocket targets (`217_c0`, `506_c22win`), below the `3`-target threshold. |
| **`Gate 26C-CliffAndMicroOdd`** | **2** | `INCONCLUSIVE_26C_Control697Below0295 [E]` | Zero triggered straddles, all subgroups populated; `c_697 < 0.295` (`0.27424`), while `c_1573 >= 0.251604 > 0.250`. |
