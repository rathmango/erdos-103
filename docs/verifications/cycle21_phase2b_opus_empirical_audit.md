# Cycle 21 Phase 2B — Independent Track 2 Empirical & Exact-Certificate Audit (`697 c2`)

- **Commits:** seal `72d95098` (spec v2 + script), results `be9fccba` (HEAD, branch `research/cycle21`).
- **Audited files** (read-only):
  - `docs/specs/cycle21_u8_697_exact_stage2_spec.md`
  - `experiments/audit_c21_u8_697_exact_stage2.py`
  - `experiments/results/cycle21_u8_697_exact_stage2.json`
  - `experiments/results/cycle21_u8_697_exact_stage2_certs.json.gz`
- **Role:** independent, read-only verifier.
  - No repository file was modified, and `git status` is clean.
  - No solver was run on `697 c2`, and N_confirm was never accessed.
  - My verifier does **not** import the audited script. The scripts and logs are in `scratch/c21_phase2b_opus_scripts/`:
    - `p2b_verify_cert.py`
    - `p2b_verify_h3.py`
    - `p2b_iv_fraction.py`
    - `p2b_lattice.py`
    - `p2b_extra.py`
- **Environment:** Python 3.9.6, NumPy 1.26.4 (OpenBLAS, single thread), SciPy 1.13.1, mpmath 1.3.0.
  - Every certification inequality was re-derived with Python integers, `fractions.Fraction` and `math.isqrt`, using explicit outward rounding.
  - mpmath is used only for a second-method `mpmath.iv` cross-check, for descriptive angles, and for display.

## Verdict: **PASS**

- Every persisted exact certificate on the frozen rational tensegrity `(P_rat, A_s ∪ A_c)` re-verifies independently, and the margins match the claimed values:
  - Weyl rank / σ_low;
  - unit-normalised positive self-stress;
  - exact raw `Fraction` self-stress.
- An independent exact modular rank computation, which does not use the SVD/Weyl chain, gives **rank = 1365 = 2k − 3 over ℚ**.
- The H3 symmetry and rigid-A₂ anatomy reproduce exactly.
- Hygiene and provenance checks pass.
- The notes in §5 are non-blocking (provenance literals, spec-vs-plumbing wording, descriptive refinements).
- Classification `first_order_rigid_core_H3a` is confirmed with the correct T2-B5 tagging:
  - **[V]** covers exact rank 1365, an exact strictly positive self-stress, and E⁺ = ∅ on the frozen `P_rat`;
  - **[E-hp]** covers local minimality and the `[U]` #8 closure.

---

## 1. Hygiene & provenance ✅

**Diff scope**
- `git diff --name-status 72d9509 be9fccb` shows exactly two added files: `cycle21_u8_697_exact_stage2.json` and `cycle21_u8_697_exact_stage2_certs.json.gz`.
- Both files first appear in `be9fccb`.
- The script exists only from the seal commit `72d9509` onward.
- The Cycle 20 inputs are untouched since Cycle 20.

**SHA-256 hashes**

| `meta` key | File | Match |
|---|---|---|
| `sha256_spec` `9259fcf4…3d7` | spec (live, and identical at `72d9509`) | ✅ |
| `sha256_script` `a3ae4e9a…387` | script (live, and identical at `72d9509`) | ✅ |
| `sha256_c20_json` `12cd385a…014` | `cycle20_u8_highprec.json` | ✅ |
| `sha256_c20_coords` `daceac01…080` | `cycle20_u8_highprec_coords.json.gz` | ✅ |
| `sha256_c21_certs` `d3ed9e1d…26e` | `cycle21_u8_697_exact_stage2_certs.json.gz` | ✅ |

**Timing and counters**
- Seal commit time: `2026-12-02T07:13:59Z`.
- `timestamp_utc_start` is `07:14:12.757Z`, **13.8 s after the seal** (strictly after).
- The run ended at `07:14:23.563Z` (elapsed 10.8 s), and the results commit is at `07:15:01Z`.
- `run_counter = 1`, `confirm_peeks = 1`, `N_confirm_file_opened = false`, and `mode = sealed_target_697_c2`. These three values are written as literals by the script (see N1).

**N_confirm isolation**
- In the full script, the only file opens are:
  - SHA-256 hashing (spec, script, both C20 files, certs);
  - `gzip.open(C20_COORDS)`;
  - the two output writes.
- `cycle19` appears only in the module docstring.
- There is no `subprocess`, `exec`/`eval`, `glob`, `listdir` or `importlib`.
- `N_CONFIRM_FORBIDDEN` is used only as a guard (`n = 697 ∉`).
- The C20 coords archive contains only `{spec_id, C15_n217_a2_reul3_1, C16_n697_a2_disk_02}`.

**Archive consistency**
- In the certs archive, `weyl` and `h3_diagnostic` are identical (`==`) to the summary JSON's `weyl_rank_certificate` and `h3_micro_gap_diagnostic`.
- The `spec_id`, target and candidate (`c2`) match.

## 2. Exact certificates on persisted `697 c2` ✅

### 2.1 Canonical realisation and operators

**P_hp = P_rat and edge tightness**
- `pts_hp_str` equals `xs_int/10^85, ys_int/10^85` **for all 1394 coordinates**, rattlers included (0 mismatches).
- `k = 684`, with 13 rattlers.
- There are 1671 struts and 53 cables, so m = 1724. All edges lie in S₁, are distinct and are not loops.
- Every strut has d² − 1 = +2.0·10⁻⁷⁵ exactly (to 6 digits). So **d_min ≥ 1 holds rigorously**, and σ_low,raw = σ_low·d_min ≥ σ_low.
- Cable d² spread is 8.4·10⁻⁸⁴.
- D_max = 27.43310413198763999551245704572069043516…, matching the JSON to 40 digits.

**se(2)**
- The triple (0, 1, 2) has an exact nonzero determinant.
- The exact integer pairing of the rotation field (−y, x) with every column of Q·M_raw is **0**. Translations cancel identically.
- Hence se(2) ⊆ ker M^T exactly, and rank ≤ 2k − 3 = 1365.

**Sign convention (T2-B1)**
- Columns are built as −s_e·u_e at i and +s_e·u_e at j, so G = −M^T. This is identical to C19's `build_neg_G_sparse`: `s = −sign`, `+s·u` at i, `−s·u` at j.
- Physical reading: (Gv)_e = s_e·ḋ_e ≥ 0 means struts do not shorten and cables do not lengthen.
- Control: if the cables are given strut signs, the persisted ω leaves a residual of **0.52** (‖·‖∞). With the T2-B1 sign it leaves 10⁻¹¹¹, so the archived stress belongs to the pinned convention.

### 2.2 Independent exact rank (Weyl-free)

- I ran Gaussian elimination of the integer matrix Q·M_raw over 𝔽_p for p = 2³¹−1 and p = 2147483629. **Both give rank 1365.**
- Since rank_𝔽p ≤ rank_ℚ ≤ 2k − 3 (by the exact se(2) argument above), **rank_ℚ(M_raw) = rank(M_unit) = 1365 exactly**, and the bilateral nullity beyond se(2) is 0.
- The routine was validated in two ways:
  - Random integer matrices of known rank (25, 117, 249) were reproduced.
  - Negative controls drop the rank as expected: struts only give 1315, and the first 1300 struts give 970.

### 2.3 Weyl / Horn / Fan–Hoffman / Gershgorin lower bound σ_low (T2-B2, P3)

My implementation is independent of the script's:
- I built M_f64 from my own fixed-point unit-vector enclosures (F = 10¹⁵⁰), asserting that both enclosure ends round to the same double.
- I reproduced the float64 SVD and its sign normalisation (0 flips needed), then quantised at Q₀ = 2²⁶.
- The exact integer products use a **different exact method** from the script's limb splitting: **CRT over six primes ≈ 2.2·10⁶**.
  - Each residue matmul is float64-exact: n_in·(p−1)² < 2⁵³, with integrality asserted.
  - Reconstruction uses Garner's method. The CRT range is 2¹²⁷, against a rigorous bound |Â| < 2⁸⁴. A 7th prime cross-checks the diagonal.
  - I also used a **different association**, Â = Û^T(M̂V̂) instead of (Û^TM̂)V̂.
- η_M is computed from exact integer enclosures of u_e over the 4m nonzeros.
- ε_U, ε_V, u_max, v_max and d_min use exact integer sums with outward `isqrt` rounding.

| Quantity | Claimed | Independent |
|---|---|---|
| α_Gersh (lower endpoint) | 0.00346153308605423433137907318126738013403 | 0.00346153308605423433137907318126738013402965 (rel. Δ 1e−40) |
| argmin j / min A_jj | 1364 / 0.0034664625987044797 | 1364 / 0.0034664625987044798725 |
| ε_U, ε_V (upper) | 8.31345634747921e−6, 8.301714133789024e−6 | 8.31345634747921e−6, 8.30171413378902e−6 |
| u_max, v_max (upper) | 1.0000041567195346, 1.000004150848452 | 1.0000041567195345810, 1.0000041508484521231 |
| η_M (upper) | 3.601786951099232e−7 | 3.6017869510992317809e−7 |
| **σ_low** | 0.003461144150616847884741467334500989435713 | **0.00346114415061684788474146733450098943571291** (rel. Δ 2.5e−41) |
| σ_low,raw (d_min ≥ 1) | same | same |
| max\|B̂\| bits | 53 | 53 |

- **Limb-split premises (P3) hold:**
  - |Û|, |V̂| and |û| are all ≤ 2²⁶, so three 13-bit limbs suffice.
  - max|B̂| < 2⁵³ < 2⁶⁵, so five limbs suffice.
  - 1724·2²⁶ < 2⁵³.
- Because my CRT/Garner Â reproduces α to 40 digits, the script's limb-split integer arithmetic was exact for every bound-determining entry.
- **Interval endpoints are correct:**
  - lower endpoint for α;
  - upper endpoints for u_max, v_max and η_M;
  - lower endpoints for d_min and for σ_low = (α − u·η·v)/(u·v).
- The Fan–Hoffman step σ_min(A) ≥ λ_min(½(A + Aᵀ)) and Gershgorin with signed A_jj and ½Σ|A_ij + A_ji| are both used correctly.
- Float SVD: s₁₃₆₅ = 3.4665e−3 and s₁₃₆₆ = 2.54e−15, so σ_low < s₁₃₆₅, as it should be.

### 2.4 Branch A unit certificate on the **persisted** 120-digit `omega_cert_unit_str`

- All 1724 entries are strictly positive.
- **min ω = 1.746771568655412230249405232114449853312…e−10**, on strut (436, 473).
- Cable sum: Σ_c ω = 1 − 1.03·10⁻¹²¹ (decimal-string rounding; the certificate is scale-invariant).
- **R_hi ≥ ‖M_unit(P_rat)·ω‖₂:**
  - From exact integer enclosures (width ~10⁻¹⁵⁰): **1.48579676666e−111**.
  - Second method, `mpmath.iv` at dps = 120: 1.48579676746e−111 (interval width 1.6e−120).
  - Claimed: 1.4857967731e−111, computed on the binary vector before string rounding.
  - All three are far below 10⁻⁹⁰.
- **Projection bound:** R_hi/σ_low = 4.29279e−109, using min(my σ_low, claimed σ_low).
- **δ_cert = 1.7467715686554122302…e−10 > 0**, a margin of **98.61 orders of magnitude** (claimed: 98.609).

### 2.5 Branch A exact raw `Fraction` certificate (P2)

- I evaluated M_raw(P_rat)·ω_raw,ℚ on the persisted `omega_raw_ints_str` (denominator 10¹⁰⁰) in pure `fractions.Fraction` for all 1368 rows. An integer common-denominator path gives the identical result.
- R²_raw is exact, with a numerator of **575 bits**, as claimed.
- **R_raw_hi = 8.5782611121442591710e−99**, identical to the claimed value to 20 digits and well below 10⁻⁸⁸.
- **δ_cert,raw = min ω_raw − R_raw_hi/σ_low,raw = 1.74677…e−10 > 0.**
- Consistency: max_e |ω_raw,e·d_e − ω_unit,e| / ω_unit,e = 3.3e−42.

### 2.6 Gordan implication ✅

The ingredients:
- exact rank 1365 (both by modular rank and by Weyl);
- ker G = se(2) exactly, so the bilateral nullity is 0;
- d_ker = 359;
- an exact strictly positive ω_true ∈ ker M (two independent certificates, unit and raw).

For any v with Gv ≥ 0, ω_trueᵀ(Gv) = −(Mω_true)ᵀv = 0, and ω_true > 0, so Gv = 0. Hence **E⁺(P_rat, A_s ∪ A_c) = ∅ [V]**.

The classification `first_order_rigid_core_H3a` is evidence-tagged as required by T2-B5:
- `evidence_tag: [E-hp]`;
- `linear_subcertificate_tag: [V] on frozen rational tensegrity P_rat`;
- the JSON and commit message contain no "closed [V]" claim.

Branch routing is correct. δ* = 1.7468e−10 > δ_branch = 10⁻²⁵, so the run takes Branch A, and Outcome 1 requires both the unit and the raw certificate to pass. Both do.

## 3. H3 micro-gap symmetry & rigid-A₂ patch diagnostic ✅

**Core symmetry group G(S₁) = C₁ (exact proof, different from the script's search)**
- All 684 exact squared centroid radii (computed in integers at scale (kQ)²) are **pairwise distinct**. The minimum radius gap is 4.46e−5.
- Any isometry permuting S₁ fixes the centroid and preserves these radii, so it fixes every vertex. It is therefore the identity, since the core is non-collinear.
- Consequently, no near-symmetry with residual below about 2·10⁻⁵ exists.
- A float cross-check enumerated all O(2) maps sending the farthest vertex 682 to vertices within 0.05 in radius (682 and 671, 4 maps). The best non-identity map has a residual of 0.885 and is not bijective.
- The claimed result (`C1`, order 1, anchor 682, no non-identity candidate) is confirmed.

**K₃ domains**
- The core struts form 823 triangles, cross-checked as tr(A³)/6 = 823. All are equilateral to |d² − 1| = 2·10⁻⁷⁵, and each edge lies in at most 2 triangles.
- Union-find over edge-sharing gives **17 domains**:
  - 314 vertices / 555 triangles;
  - 151 / 242;
  - 12 / 10;
  - 5 / 3;
  - 13 × (3 / 1).
  - Σ = 823 triangles. All of this is exactly as claimed.
- New, descriptive finding: the three largest domains share **one lattice orientation**, 59.32109923087843896…° mod 60°. Pairwise orientation differences are below 3·10⁻⁷⁹°.

**Quartet 1 {(340,392), (361,411), (395,439), (432,470)}**
- All four pairs are inactive.
- Each has u in Domain 0 (314 vertices) and v in Domain 2 (12 vertices).
- The displacement vectors p_v − p_u are **identical to within 1 unit of 10⁻⁸⁵** in each coordinate: (0.9999298454653412171985028, −0.01184875135399828410145855).
- The gaps are all **4.43804940370649588338553543663e−8**, matching the claimed values to at least 28 digits.
- Since the orientations are identical, this is a pure translation of Domain 2 relative to Domain 0's lattice. The offset is 5.1246e−8, with components 4.438e−8 parallel and 2.562e−8 perpendicular to the bridging lattice vector (ratio √3, i.e. exactly 30°).

**Quartet 2**
- The gaps reproduce the claimed values:
  - 1.58940338868213243862770074260e−7 for (359,436), (362,408) and (396,441);
  - 1.58940355709565672377578984182e−7 for (403,436).
- The vectors are not a common translation. The script's max-difference metric, which I recomputed, is 1.000000158940338868213244. The vectors are lattice directions 60° apart.
- The pairs connect Domain 0 to the isolated triangle {396, 436, 473} (the script's domain id 3) and to vertices 408 and 441, which belong to no K₃ domain. So quartet 2 does **not** bound a single pair of rigid domains.
- This triangle contains the strut (436, 473) that carries the minimum certified stress.

**True core inactive gaps (C3 fix)**
- This is an exact all-pairs computation over 233,586 core pairs.
- There are **0** inactive pairs with d < 1 and **0** pairs with d > D_max.
- Minimum inactive strut gap: **4.43804940370649588338553543663e−8 at (361, 411)**. This is the exact minimum, followed by the other three quartet-1 pairs and then quartet 2.
- Minimum inactive cable gap: **3.95781927056758496275080276498e−4 at (645, 657)**.
- All digits match the claimed values.

## 4. Spec-conformance review of the script (certification path)

**Matches the spec**
- The certification inequalities, thresholds (10⁻⁹⁰, 10⁻⁸⁸, ω_raw denominator 10¹⁰⁰), interval endpoints and routing (Weyl failure → Outcome 5; any Branch A failure → Outcome 5, with no pivot to Branch B) match the spec verbatim.

**Not exercised**
- Branch B, Stage 3 and Outcomes 2–4 were not reached on `697 c2`.

## 5. Notes (non-blocking)

- **N1 — counters are literals.** `run_counter = 1`, `confirm_peeks = 1` and `N_confirm_file_opened = false` are written as literals, not measured. The single-run claim and the pre-seal ban on `697 c2` cannot be proven from artifacts alone. They are corroborated by:
  - a start time 13.8 s after the seal;
  - a 10.8 s runtime inside a 62 s seal-to-results window;
  - a single results commit;
  - smoke-test mode, which writes nothing.
- **N2 — plumbing deviations from the spec wording** (the spec says the script is authoritative for plumbing, and no certification rule is affected):
  - Branch A refinement uses `n_steps = 12` with an early exit, where the spec says 10.
  - The search uses a float64 `V_ker` basis with per-step dps-50 kernel projection instead of a pre-refined dps-50 basis Z with ‖MZ‖∞ < 10⁻⁴⁵.
- **N3 — archived vector differs slightly from the certified one.** The archived `omega_cert_unit_str` is the 120-significant-digit decimal rendering of the binary vector the script certified. The archived cable sum is 1 − 1.03·10⁻¹²¹ rather than the reported `"1.0"`. The **persisted** vector was re-certified here, so nothing depends on the unpersisted binary vector.
- **N4 — naming.** Spec §5 names `omega_cert_raw_str`, but the archive stores the exactly equivalent `omega_raw_ints_str` plus `omega_raw_denom_pow10 = 100`.
- **N5 — wording for downstream reports.**
  - "A₂-grain" should be read as a *translational* domain offset: domains 0, 1 and 2 have identical lattice orientation to below 10⁻⁷⁸°, so there is no rotational grain boundary.
  - Spec §4.2's question about quartet 2 is answered negatively above: it does not lie along a single rigid-domain boundary. The JSON reports the data but gives no explicit yes/no.
  - Per T2-B5, `[U]` #8 must be reported as closed **[E-hp]** for `697 c2`, with [V] scoped to the frozen-tensegrity linear certificates.
