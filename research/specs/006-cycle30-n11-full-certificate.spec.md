# Spec 006: Complete Self-Contained Exact Computer-Assisted Certificate & Zero-Dependency Verifier for `D(11) = √z_11*` and `h(11) = ∞`

- Version: v1 (follows `Spec 005 v3` where `34/37` remaining hard Grid B roots closed within `B_cap = 50,000` in 140s and the final `3/3` roots `[23766, 23791, 24347]` closed within `B_cap = 300,000` in `[57,029, 147,370, 56,129]` leaves with `0` unresolved `w <= 1` boxes)
- Date (UTC): 2026-12-06T23:46Z
- Regime: `deductive` / computer-assisted exact integer-rational proof (`domains-math.md`, `I4.a`, `I5.b`)
- **Theorem Target (Erdős Problem #103 at `n = 11`):**
  1. **`D(11) = √z_11* = 2.867454500369003359448492764825...`**, where `z_11*` is the unique root in `(8.22229531, 8.22229532)` of the irreducible quartic `P_11(z) = 9 z^4 - 90 z^3 + 132 z^2 - 6 z + 19`.
  2. **`h(11) = ∞`**: There exist uncountably many pairwise non-congruent 11-point unit-separated planar sets attaining diameter `D(11)` (realized by `B_10* ∪ {p}` for every `p` in the certified open disk `B_{1/20}(p_11^cert) ⊂ F_1(B_10*, D(11))`).
  3. **Non-Monotonicity & First Certified `n >= 9` Infinite-Multiplicity Size:** Combined with `[V]` `h(1..7) = 1`, `h(8) = ∞` (Paper 1 Lean 4), and `h(9) = 1` (Huang 2026, `C029` `[V]`), establishes `h(7) = 1, h(8) = ∞, h(9) = 1, ..., h(11) = ∞`.
- Inputs:
  - Sealed tracked inputs (`research/seals/006-cycle30-n11-full-certificate.seal.json`): `research/specs/006-cycle30-n11-full-certificate.spec.md`, `research/specs/005-cycle30-h2-killtest-v3.spec.md`, `Erdos103/Eleven.lean`.
  - Audited read-only reference for initial `B_10*` incidence only (NOT in the trusted verification base!): `papers_local/huang_2026/zenodo_v1/ppl083_results.json` (`d4a1cf9a...`, `[V]`). The standalone verifier reads **ONLY** `proofs/n11_exact/n11_certificate.json.gz`.
- Firewall (`I5.c`): Pure `n = 11` exact proof (`N_DEV`); zero `N_CONFIRM` exposure (`confirm_peeks = 1/1`, `evaluated_confirm_sizes = []`).

## Exact Proof Architecture & Trusted Verification Base

### 1. Exact `Q(z_11*)` Algebraic Core `B_10*` & Open Rattler Disk
- Minimal polynomial `P_11(z) = 9 z^4 - 90 z^3 + 132 z^2 - 6 z + 19`:
  - Irreducibility certified in exact arithmetic mod `5` (zero roots and zero monic irreducible quadratic factors mod `5`, with leading coefficient `9 ≢ 0 (mod 5)`).
  - Exact Sturm root isolation in `(8.22, 8.23)` and exact bisection enclosure `[z_lo, z_hi]` of width `<= 10^{-60}` (with sign change `P_11(z_lo) * P_11(z_hi) < 0`).
  - Exact integer grid threshold `U = 2^25 = 33,554,432`, `L_11 = 136,932,555,224,861` verified via `L_11 * z_hi <= U^2 < (L_11 + 1) * z_lo`.
- Exact `Q(z_11*)` Eisenstein coordinates `(u_i(z), v_i(z))` (degree `<= 3` rational polynomials with denominator dividing `96`, from exact lex Gröbner basis):
  - All `12` unit edges satisfy `du^2 + du*dv + dv^2 - 1 ≡ 0 (mod P_11(z))` identically in `Q[z]`.
  - All `6` diameter edges satisfy `du^2 + du*dv + dv^2 - z ≡ 0 (mod P_11(z))` identically in `Q[z]`.
  - All `27` inactive core pairs lie strictly inside `(1, z_11*)` via exact outward rational interval arithmetic.
- Certified open rattler disk `B_{eps}(p_11^cert)` (`eps = 1/20 = 0.05`, `p_11^cert = (451103/10^6, 950717/10^6)` in Cartesian `(u + v/2, v*sqrt(3)/2)` frame of `B_10*`):
  - Exact outward rational interval arithmetic certifies `min_{q ∈ B_10*} dist(p_11^cert, q) > 1 + 1/20` and `max_{q ∈ B_10*} dist(p_11^cert, q) < sqrt(z_11*) - 1/20`.
  - Since every `p ∈ B_{1/20}(p_11^cert)` gives a valid 11-point unit-separated set `B_10* ∪ {p}` of diameter `sqrt(z_11*)`, and `B_10*` has finite symmetry group (indeed trivial `|Sym(B_10*)| = 1` or finite `<= 10!`), `D(11) = sqrt(z_11*)` implies `h(11) = ∞`.

### 2. Exact Pure-Integer 6-Frame Lemma 3.1 Certificates for `B_10*`
- For each of the `6` diameter edges `(a, b)` of `B_10*`, normalize `B_10*` via similarity `a -> (0,0), b -> (U,0)` in exact rational outward interval arithmetic (`Cartesian` coordinates using outward rational enclosure of `sqrt(3)` to `<= 10^{-70}`).
- Store integer centers `c_i ∈ Z^2` verified to satisfy `|U * B_{10,f,i}^* - c_i| <= 1` (`c_a = (0,0), c_b = (U,0)`), `weight_scale = 10^{10}`, integer radius `R_f > 1`, and `32` nonnegative integer weight vectors `w ∈ Z_{\ge 0}^{17}` (`12` unit + `5` non-anchor diam edges).
- Exact integer check (identical in soundness budget to Huang 2026 `check_frames`, closing the Audit 006 non-interval `E` gap completely!):
  `residual(c) + (16 + 8 * R_f) * sum(w) < U * weight_scale`
  for all `32` coordinate directions `±e_k` (`k = 0..15`) across all `6` frames!

### 3. Complete `75,790`-Root Grid B Exact B&B Proof Tree
- Grid B (`4 × 8` rectangular grid on `[0, U] × [-7U/8, 7U/8]`, `dx = U/4 = 8,388,608`, `dy = 7U/32 = 7,340,032`):
  - Exact integer checks: `4 * (7U/8)^2 > 3 * U^2` (covers `[-sqrt(3)/2 * U, sqrt(3)/2 * U]`) and `dx^2 + dy^2 < L_11` (at most 1 free point per closed cell).
  - Verifier regenerates all `75,790` canonical roots independently from scratch (modulo `y`-reflection `>= 5` upper and `x`-mirror lex-min) and requires exact match against the certificate.
- Every node of the tree is verified in 100% exact integer arithmetic:
  - Internal split `[idx, axis, cut, left, right]`: requires `lo < cut < hi` on contracted box `bs[idx][axis]`, partitioning `[lo, hi] = [lo, cut] ∪ [cut, hi]`.
  - Interval leaf `0`: `propagate_exact(bs, L_11, U^2)` returns `None`.
  - Anchor Active-Cone leaf `["C", a, hx, hy]`: `a ∈ {0, 1}`, `(hx, hy) ∈ Z^2 \ {(0,0)}`, verified strictly against `Cand_U(a, bs)` (`d_min^2 <= S_max(bs)`) and `Cand_D(a, bs)` (`d_max^2 >= U^2`) via exact integer `min_dot > 0` and `max_dot < 0` (sound for `A* ∈ argmin_{A ∈ Ω(D(11))} m(A)`).
  - Farkas leaf `["F", [[code, w], ...]]`: `w ∈ Z_{>0}`, `0 <= i < j < 11`, exact integer secant/tangent box minimization `minimum > rhs`.
  - Core-anchored Lemma 3.1 rigidity leaf `["L", [frame, sx, sy], labels_10]`: `labels_10` is an injection `{0..9} -> {0..10}` mapping frame anchors `(a, b)` to `(0, 1)` (or `(1, 0)` when `sx = 1`), and all `8` moving core boxes satisfy `max(|box - center_oriented|) + 1 <= R_frame` (proving `B_10 = B_10*` up to similarity for any feasible configuration with `D(11) <= sqrt(z_11*)`, hence `D(11) >= sqrt(z_11*)`).

### 4. Zero-Dependency Verifier & Independent `L3` Audit Gate
- Artifacts:
  - `proofs/n11_exact/generate_n11_certificate.py` (certificate generator),
  - `proofs/n11_exact/verify_n11_certificate.py` (zero-dependency Python stdlib-only verifier: `python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py`),
  - `proofs/n11_exact/n11_certificate.json.gz` (complete serialized exact certificate),
  - `proofs/n11_exact/n11_verification_receipt.json` (deterministic verification receipt + SHA-256).
- **PASS Criterion:**
  1. Complete `75,790 / 75,790` roots closed (`n_unknown_roots == 0`, `0` open, `0` `w <= 1`), `total_leaves == 75,790 + total_splits`.
  2. `python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py` prints `PASS` (exit 0) in pure Python stdlib with zero external dependencies.
  3. Unexposed `L3` Verifier (`Claude Code Opus xhigh`) independently audits the mathematical soundness chain (especially the extremal `m(A)`-minimality Anchor Active-Cone Pruning lemma and the exact `1/z_11*` Lemma 3.1 step), audits `verify_n11_certificate.py` line-by-line, replays `PASS`, executes a clean-room independent checker over 100% of roots and leaves + `m = 6` non-exclusion stress tests + tamper controls, and issues `VERDICT: PASS [V]`.
