# Cycle 23 Phase 1: Pre-Implementation & Pre-Seal Audit (Opus `xhigh`)

- **Targets:**
  - The converged Lean blueprint for Tracks 1A–1C: 19 public theorems plus 5 definitions.
  - Track 2 Spec v1, `docs/specs/cycle23_converged_kkt_arch_spec.md` (`cycle23-converged-kkt-arch-v1`, 135 lines).
  - Context read: `docs/debates/cycle23_abduction_debate.md`.
- **Base:** `research/cycle23` @ `63a9a63`.
- **Role:** independent, read-only auditor.
  - `git status --short` stayed empty throughout.
  - No `lake` invocation and no repo writes.
  - All scratch scripts live under `<local-audit-dir>/c23_phase1_opus_scripts/`.
- **Holdout hygiene:**
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` was never opened, inspected or stat-probed. `confirm_peeks = 1` is untouched.
  - No N_confirm integer was touched.
  - No sealed-target run was executed. I read only already-persisted, allowlisted C20 and C22 archives: `217 c0`, `697 c2`, and the C22 `506`/`697` calibration winners.
- **Classification legend:**
  - **BLOCKER:** must change before implementation or seal.
  - **PIN:** must be written into the blueprint, spec or script before seal, but needs no redesign.
  - **OPTIONAL NIT:** cosmetic.

## Verdicts

| Item | Verdict |
|---|---|
| **Lean Tracks 1A–1C blueprint** | **READY WITH PINS** (0 blockers, 5 pins, 5 nits) |
| **Track 2 Spec v1** | **NEEDS SPEC V2** (3 blockers, 9 pins, 6 nits) |

- **Lean blueprint:**
  - Every one of the 19 statements is true as written.
  - Each proof route closes against the live corpus with the exact hook signatures below.
  - Every numerical constant in 1C was re-derived symbolically.
  - The one wrong number in the blueprint is a documentation constant, g(79/128). Its sign, and hence the argument, is unaffected.
- **Track 2:**
  - Three gate-feeding definitions are broken or circular as written:
    - the draft allowlist clause;
    - the `rho_indiv` direction and segment certification;
    - the vacuous `cage_collapse_clamp` route to `SUPPORT_H1`.
  - Several seed and gate definitions are too underspecified to seal.

---

# Part A — Lean Tracks 1A–1C Blueprint

## A.0 Corpus hooks: verified against the live `Erdos103/` @ `63a9a63`

| Hook | Location | Verified form / remark |
|---|---|---|
| `h_eq_top_of_cayley_rotation_release` | UnitGraphConnectivityAndRotation.lean:239 | `(hA) (hSA : S ⊆ A) (c) (hp₀_ex : ∃ p₀ ∈ S, p₀ ≠ c) (hq₀_ex : ∃ q₀ ∈ A, q₀ ∉ S ∧ q₀ ≠ c) (hstrut : … 0 < det2 (q-c) (p-c) ∨ (det2 … = 0 ∧ 0 ≤ inner ℝ (p-c) (q-c))) (hcable : … det2 (q-c) (p-c) < 0 ∨ (… = 0 ∧ inner … ≤ 0)) : h n = ⊤`. `hstrut` and `hcable` quantify over `q ∈ A, q ∉ S`, which is what 1A needs. The file has `open BezdekFodor8`. |
| `BezdekFodor8.det2` | BezdekFodor8.lean:46 | `u 0 * v 1 - u 1 * v 0` (public). A *private* `det2` in Plateau.lean:600 does not clash. |
| `BezdekFodor8.angle2` | BezdekFodor8.lean:194 | `Complex.arg ⟨w 0, w 1⟩ ∈ (-π, π]`, counter-clockwise. `eq_norm_smul_uVec_angle2` (l.202) and `angle2_mem_Ioc` (l.223) are public. |
| `BezdekFodor8.uVec` | BezdekFodor8.lean:49 | `!₂[cos θ, sin θ]`. Note that CurvedHex.lean:181 has an unrelated `uVec (k : ℕ) (m : ℤ)`, so qualify the name. |
| `BezdekFodor8.inner_sq_add_det2_sq` | BezdekFodor8.lean:168 | `inner² + det2² = ‖u‖²‖v‖²` (public). |
| `BatemanErdos.exists_radialOrder` | BatemanErdos.lean:176 | **`private`** (see pin A-P2). Its hypotheses are 2 ≤ m, 1-separated, `1 ≤ dist p₀ v < 2`. Its output is `v : Fin m → Plane` and `φ : Fin (m+1) → ℝ`, with `StrictMono φ`, `φ last = φ 0 + 2π`, and `v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc)`. `dist_sq_polar` (l.154) is also **`private`**. |
| `rot60Vec` | K3DomainsAndCrystallinity.lean:87 | `!₂[u0/2 − (√3/2)u1, (√3/2)u0 + u1/2]`, a counter-clockwise rotation and public. This matches `angle2`-ascending order: `v (j+1) − p ≈ rot60Vec (v j − p)`. The helpers `rot60Vec_eq_combo` and `rot60Vec_norm` are **`private`**. |
| `unitTriangles` | K3DomainsAndCrystallinity.lean:683 | `(A.powersetCard 3).filter (pairwise dist = 1)`. |
| `unitNeighbors A p` | Caging.lean:40 | `A.filter (q ≠ p ∧ dist p q = 1)`. Any `Finset` works as first argument, so `unitNeighbors S p` and `unitNeighbors (A \ S) p` are well-typed. |
| `diamPartners A p` | UnifiedCaging.lean:43 | `A.filter (q ≠ p ∧ dist p q = diam A)`. |
| `incidentUnitEdges A S` | Tensegrity.lean:954 | `((A ×ˢ A).filter (e.1 ≠ e.2 ∧ dist = 1 ∧ (e.1 ∈ S ∨ e.2 ∈ S))).image s(·,·)`. So `incidentUnitEdges S S` is exactly E(S,S). |
| `pinned_interior_maxwell_bound` | Tensegrity.lean:1077 | `(hn : 4 ≤ n) (hh : h n < ⊤) (hA) (hSne : S.Nonempty) (hS : S ⊆ A \ extremePts A) : 2 * S.card + 1 ≤ (incidentUnitEdges A S).card`. |
| `two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top` | InfinitesimalRigidityAndSharpMaxwell.lean:311 | `(hn : 3 ≤ n) (hh) (hA) : 2*n − 2*|ext| + 1 ≤ (incidentUnitEdges A A).card`. |
| `mem_extremePts_of_diamPartner_nonempty` | UnifiedCaging.lean:897 | `(hpA) (hqA) (hpq : dist p q = diam A) : p ∈ extremePts A`. |
| `frontier_eq_extremePts_of_h_lt_top` | UnifiedCaging.lean:993 | Requires `(hn : 4 ≤ n)`. Gives `A.filter (· ∈ frontier (conv A)) = extremePts A`. |
| `Caging.mem_interior_convexHull_iff_not_mem_frontier` | Caging.lean:51 | `(hpA : p ∈ A) : p ∈ interior conv ↔ p ∉ frontier conv`. |
| `Caging.three_le_unitNeighbor_card_of_interior` | Caging.lean:387 | `(hn : 2 ≤ n) (hfin : h n < ⊤) (hA) (hpA) (hpint : p ∈ interior conv) : 3 ≤ card`. |
| `PlateauCollapse.unitNeighbor_card_le_six` | PlateauCollapse.lean:111 | `(hsep : IsSeparated' 1 A) : (unitNeighbors A z).card ≤ 6`. |
| `card_unitNeighbors_le_three_of_mem_extremePts` | UnitContactAndDegreeBounds.lean:446 | `(hsep) (hncol : ¬ Collinear ℝ A) (hv : v ∈ extremePts A) : ≤ 3`. **It needs non-collinearity** (pin A-P5). |
| `card_le_sharp_oler_of_diam_le` | UnitContactAndDegreeBounds.lean:1099 | `(hD : 0 ≤ D) (hsep) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) : |S| ≤ (π/(2√3))D² + (π/2)D + 1`. **It needs 0 ≤ D** (pin A-P4). |
| `card_degSix_le_of_isMinimiser` | UnitContactAndDegreeBounds.lean:1170 | `(_hn : 3 ≤ n) (hA) : |A.filter (deg = 6)| ≤ n − (π/2 + (π/√3)·secondOrderDefect n)·minDiam n + 1`. The 1C theorem reduces to it exactly at η = 0. The helper `nat_eq_thue_expand` is **`private`**. |
| `not_collinear_of_isMinimiser_three`, `three_le_card_extremePts_of_not_collinear` | HullDefectScaling.lean:138, :150 | Public; needed for the n = 3 branch of 1B (pin A-P5). |
| `h_two = 1`, `h_three = 1`, `h_four = 1`, `minDiam_eight`, `h_eight = ⊤` | SmallN.lean:227/310/930; BezdekFodor8.lean:3997/4006 | These anchor non-vacuity (A.1, last item). |
| New names | none in corpus | `crossDiamEdges`, `interiorDegThree`, `interiorDegLeFour`, `nearNeighbors` and `nearDegSix` do not clash with any existing name. |

## A.1 Track 1A — `CutVerticesAndBridges.lean` (7 theorems + `crossDiamEdges`): all sound

1. **`h_eq_top_of_unitCut_without_pos_diamTorque`:** apply the release with this `S` and hinge `c`.
   - `hp₀` and `hq₀` follow from `S`, `R ⊆ A.erase c`.
   - **`hstrut`:** if `q = c`, then `det2 = 0` and `inner = 0`. Otherwise `q ∈ R`, which `hno_strut` excludes.
   - **`hcable`, case q = c:** `det2 = 0` and `inner = 0 ≤ 0`.
   - **`hcable`, case q ∈ R, det2 < 0:** immediate.
   - **`hcable`, case q ∈ R, det2 = 0:**
     - Here `p − c` and `q − c` are parallel and both nonzero.
     - If they pointed the same way, then `dist p q = |‖p−c‖ − ‖q−c‖| < max(‖p−c‖, ‖q−c‖) ≤ D`, since `c ∈ A`. That contradicts `dist p q = D`.
     - So `inner < 0`.
   - **Hypotheses:** no `h n < ⊤` hypothesis and no `hn` are needed.
   - **Non-vacuity (n = 8):** take a side-1 regular heptagon plus a point `p₈` at distance 1 inward from `v₀`, i.e. `p₈ = (R−1, 0)` with `R = 1/(2 sin(π/7))`. Verified at 50 digits:
     - diameter = `1/(2 sin(π/14))` = `minDiam_eight`;
     - minimum separation = 1;
     - `dist(p₈, ·) = 1, 1.0641, 1.1956, 1.2914, …`;
     - the unit edges are the 7-cycle plus `{v₀, p₈}`;
     - **0 cables touch `p₈`**.
   - So `v₀` is a genuine unit cut vertex and `hno_pos_torque` holds vacuously. The theorem then reproves `h_eight = ⊤`, which is consistent.
2. **`exists_opposite_diamTorques_of_unitCut_of_h_lt_top`:** apply theorem 1 contrapositively to `(S, R)` and to `(R, S)`.
   - Use `(A.erase c) \ R = S`, which follows from `S ⊆ A.erase c`.
   - Antisymmetry of `det2` turns the second strict positive torque into the required `< 0`.
   - **Sym2 distinctness:** if `s(p₁,q₁) = s(p₂,q₂)` with `pᵢ ∈ S` and `qᵢ ∈ R` disjoint, then `p₁ = p₂` and `q₁ = q₂`. That contradicts the opposite strict signs. So `2 ≤ card`.
3. **`nonempty_inter_extremePts_of_unitCut_of_h_lt_top`:** take `p₁` from theorem 2 and apply `mem_extremePts_of_diamPartner_nonempty`.
4. **`ray_torque_obstruction_of_unitBridge_of_h_lt_top`, with c = c₂ + lam•(c₂−c₁).** The common facts:
   - `c₂ − c = −lam·u` and `c₁ − c = −(1+lam)·u`, where `u = c₂ − c₁`.
   - So the bridge strut has `det2 = 0` and `inner = lam(1+lam) ≥ 0`. This is exactly the allowed boundary case of `hstrut`, in both orientations.

   **First conjunct:** run the release with `S = A₁`.
   - `hp₀` holds via `c₁`, since `‖c − c₁‖ = 1 + lam > 0`.
   - `hq₀` holds via `c₂` if `lam > 0`, or via a second point of `A₂` if `lam = 0` and `2 ≤ |A₂|`.
   - Since `h < ⊤`, `hcable` must fail. That gives `0 < det2 ∨ (det2 = 0 ∧ 0 < inner)`.

   **Second conjunct:** run the release with `S = A₂`.
   - `hp₀` and `hq₀` swap roles.
   - Rename `(p, q) ↦ (q₂, p₂)` and use antisymmetry of `det2` and symmetry of `inner`. This matches the stated `det2 < 0 ∨ (det2 = 0 ∧ 0 < inner)` exactly.

   **Edge cases (all checked):**
   - **n = 2:** `A₁ = {c₁}`, `A₂ = {c₂}`, `lam > 0`. The only cable is the bridge itself, since D = 1. Both conjuncts hold through the `inner > 0` branch.
   - **n = 2 (non-vacuity):** this case is non-vacuous because `h_two = 1`.
   - **lam = 0 with |A₂| = 1:** correctly excluded, because `hq₀` fails.
   - **|A₁| = 1:** fine, because `c₁` supplies `hp₀` and `hq₀` in the two runs.
   - **n = 3:** the triangle has no unit bridge, since `hbridge_uniq` fails, so the statement is vacuous there.
   - **Collinear cables:** handled by the disjunct. This is exactly the Stage-2 catch, because `c ∉ A` can make `inner > 0`.
5. **`exists_opposite_diamTorques_of_unitBridge_of_h_lt_top`, hinge c₂, 2 ≤ |A₂|:** the same argument at `lam = 0`.
   - The `inner > 0` branch is impossible. It would force a same-direction collinear pair with `q₁ ≠ c₂ ∈ A`, giving `dist < D`. The case `q₁ = c₂` gives `inner = 0`, not `> 0`.
   - So both torques are strict.
6. **`two_le_cross_diamEdges_of_unitBridge_of_h_lt_top` (3 ≤ n):**
   - `|A₁| + |A₂| = n ≥ 3` forces a side of size at least 2.
   - If it is `A₁`, swap the roles: `hbridge_uniq` and `hdisj` are symmetric via `dist_comm`. Then use `crossDiamEdges A A₂ A₁ = crossDiamEdges A A₁ A₂` (Sym2 swap, a one-line lemma).
7. **`two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top`:** apply theorem 5 with `A₁ = {p}`, `A₂ = A.erase p`, `c₁ = p`, `c₂ = q`.
   - `|A₂| = n − 1 ≥ 2`.
   - Bridge uniqueness comes from `unitNeighbors A p = {q}`.
   - The two partners are distinct by their opposite signs, and `p` is extreme by `mem_extremePts_of_diamPartner_nonempty`.
- **Bowtie T1** (illustrative only, not a Lean claim): `det2(q₁,p₁) = +2` and `det2(q₂,p₂) = −2`, as stated.

## A.2 Track 1B — `InteriorSparsityAndDegreeLaws.lean` (7 theorems + 2 definitions): all sound

- **Double counting:**
  - `Σ_{p∈S} |unitNeighbors A p| = |E(A,S)| + |E(S,S)|`.
  - `E(S,S) ⊆ E(A,S)`, and `X := E(A,S) \ E(S,S)` has exactly one endpoint in `S`.
  - Hence `|X| = 2|E(A,S)| − Σd` and `|E(S,S)| = Σd − |E(A,S)|`.
- **Sparsity:** with `Σd ≤ 4|S| − |S∩I₃|` and `|E(A,S)| ≥ 2|S| + 1` (Maxwell):
  - `|E(S,S)| ≤ 2|S| − 1 − |S∩I₃|`;
  - `|X| ≥ |S∩I₃| + 2`.

  The `2|S| − 1` off-by-one fix is correct. Restricting to `S ⊆ I₃` gives the forest bound `|E(S,S)| ≤ |S| − 1` and `|X| ≥ |S| + 2`.
- **Leaf:**
  - `Σ_{p∈S} deg_S(p) = 2|E(S,S)| ≤ 2|S| − 2 < 2|S|`, so some `p` has `deg_S(p) ≤ 1`.
  - Since `deg_A(p) = 3 = deg_S(p) + deg_{A\S}(p)` (split `unitNeighbors A p` by membership in `S`), we get `deg_{A\S}(p) ≥ 2`.
- **Cycle:** for `m ≥ 3`, injectivity of `γ` makes the `m` edges `s(γ i, γ(i+1))` pairwise distinct. A coincidence with flipped endpoints forces `2 ≡ 0 (mod m)`. Then `|E(S,S)| ≥ m > m − 1`, a contradiction. The `Nat.mod_lt _ (by omega)` inside the binder type elaborates, because `hm` is in scope.
- **Triangle:** `|E(T,T)| = 3 > 2`.
- **Global law:**
  - Interior vertices have degree in [3, 6].
    - For 4 ≤ n: `frontier_eq_extremePts` + `mem_interior_convexHull_iff_not_mem_frontier` + `three_le_unitNeighbor_card_of_interior`.
    - The upper bound 6 comes from `unitNeighbor_card_le_six`.
  - Handshake: `Σ_A d = 2|E(A,A)| ≥ 4n − 4|ext| + 2`.
  - So `Σ_ext d + 3I₃ + 4I₄ + 5I₅ + 6I₆ ≥ 4(I₃+I₄+I₅+I₆) + 2`, which gives `I₃ + 2 ≤ Σ_ext d + I₅ + 2I₆`.
  - Replacing `I₅` and `I₆` by the whole-`A` filters `A₅ ⊇ I₅` and `A₆ ⊇ I₆` only weakens the right-hand side. Equality `I₅ = A₅` and `I₆ = A₆` also holds, since extreme degree is at most 3.
  - The `3·|ext|` form uses `card_unitNeighbors_le_three_of_mem_extremePts`.
- **n = 3:** `I = ∅` and `Σ_ext d = 6 ≥ 2`.
- **T2 sheared grid** (illustrative):
  - `|v₂ − e₁|² = 1 + 2ε > 1`, so interior degree is 4, and `A₅ = A₆ = ∅` as claimed.
  - It is consistent with every 1B law. 1B makes no Ω(n) claim for `A_{≥5}`.

## A.3 Track 1C — `ApproximateHexagonStability.lean` (5 theorems + 2 definitions): all sound

All of the following were verified symbolically in `lean_side_checks.py`.

- **Concavity bound:**
  - `P(1,r₂) − r₂(2M²−1−M²r₂) = 0`.
  - `(2M²−1−M³) = (M−1)(1+M−M²)`.
  - `P(M,r₂) = M(M−r₂)(Mr₂+1−M²)`.
  - `∂²P/∂r₁² = −2M²`.
  - On a 41×41 grid, min P = 0 for M ∈ {1, 11/10, 8/7, 3/2}.
  - At M = 8/7: `1+M−M² = 41/49`, `1 − 1/(2M²) = 79/128`, and the naive value is 79/98.
  - `2η(1+η)² − (2η+η²) = 3η² + 2η³ ≥ 0`.
- **The 79/128 vs cos(2π/7) step:**
  - `(x−1)·g = 8x⁴−8x²+1−(4x³−3x)` is a ring identity.
  - `g(1/2) = −1`, `g(1) = 7`, and `g' = 24x²+8x−4 ≥ 6` on [1/2, 1].
  - `79/128 = 0.6171875 < cos(2π/7) = 0.62348980…`, and |g(cos 2π/7)| < 1e-50.
  - **But g(79/128) = −16849/262144 ≈ −0.064274, not the blueprint's −6917/262144** (pin A-P1).
- **Constants on 0 ≤ η ≤ 1/10** (dense sweep of 1001 points at 50 digits, plus algebra). Every slack is ≥ 0, with equality only at η = 0:
  - `cos(π/3−2η) ≥ 1/2+η` gives `Δ ≥ π/3−2η`. The MVT route in the blueprint is also correct.
  - The 12 bound: `η + (1+η)·10η ≤ 12η`.
  - The 13 bound: `2η + (1+η)·10η ≤ 13η`, and the true worst chord with equal radii M at gap π/3 + 10η is also ≤ 1 + 13η.
  - The 10 bound: `cos(π/6+5η) ≥ √3/2 − 5η`, and `π/6 + 5η ≤ π/2 − 0.547`, so projections stay positive and `r ≥ 1` only helps.
  - The cumulative angle error is at most `max(2j, 2(6−j))η ≤ 10η`.
  - The case p₁ = p₂ is handled with a fixed `u = ±e₀`, which forces `D ≥ √3 − 10η`.
- **Oler shift:**
  - `s = √3 − 10η ∈ [0.732, √3]` and `−s(s−√3) ≥ 0`.
  - The exact identity `n − coef·D + 1 = Oler(D−s) + (π/(2√3))(c² + s(√3−s))` was checked with sympy (residual 0).
  - Hence the coefficient `π/2 + (π/√3)c − (10π/√3)η` and the exact `+1` / `−1` are correct.
- **Orientation:**
  - Sorting by `angle2` gives counter-clockwise order, and `rot60Vec` is counter-clockwise rotation, so `rot60Vec^[j](v 0 − p) = r₀·uVec(φ₀ + jπ/3)` is the correct comparison.
  - The wrap `j = 5 → 0` uses `φ last = φ 0 + 2π`.
- **Radial-order hypotheses:** near-neighbours satisfy `1 ≤ dist(p,q) ≤ 1+η < 2` and are 1-separated (subset of A).
- **n = 3:** D = 1 < √3 − 1, so `nearDegSix = ∅` by the single-point bound. Both card theorems then hold by the positivity argument in A-P4.

## A.4 Part A findings

**Pins:**

| # | Finding | Required action |
|---|---|---|
| **A-P1** | §1.3 states `g(79/128) = −6917/262144`. The exact value is **−16849/262144** (≈ −0.0642738). The sign, and therefore the kill of m ≥ 7, is unaffected. | Correct the constant in the blueprint and the module docstring. `norm_num` will compute it anyway. |
| **A-P2** | The blueprint says "reuse `exists_radialOrder` (BatemanErdos l.176–239)". It is `private`, and so are `dist_sq_polar` (BatemanErdos), `rot60Vec_eq_combo`/`rot60Vec_norm` (K3Domains) and `nat_eq_thue_expand` (UnitContactAndDegreeBounds). Under the "0 edits to the frozen 40 modules" rule, they cannot be imported. | State that 1C re-proves *local private copies*: radial order, polar law of cosines, `rot60Vec (r • uVec θ) = r • uVec (θ + π/3)` and its iterate, and the Thue expansion of `n`. Budget about 120 extra lines. |
| **A-P3** | §1.1 (l.19) names the contrapositive release `h_eq_top_of_unitCut_without_opposite_diamTorques`. The §2.1 signature is `h_eq_top_of_unitCut_without_pos_diamTorque`. | Use one name, preferably the §2.1 one, everywhere, including the Phase 2A checklist. |
| **A-P4** | `card_le_sharp_oler_of_diam_le` needs `0 ≤ D − √3 + 10η`. That is available only when `nearDegSix A η` is nonempty, via the p₁ = p₂ case. | Make the empty case explicit. There, `n − coef·D + 1 = Oler(D−s) + (π/(2√3))(c² + s(√3−s)) ≥ min_x Oler(x) = 1 − π√3/8 ≈ 0.3198 > 0`. Prove the quadratic positivity by `nlinarith` with `√3` and `π < 3.15`. |
| **A-P5** | The 1B global law for n = 3 cannot use `frontier_eq_extremePts_of_h_lt_top`, which needs 4 ≤ n. The `3·|ext|` form needs `¬Collinear` for `card_unitNeighbors_le_three_of_mem_extremePts`. | Split on n = 3: `not_collinear_of_isMinimiser_three` + `three_le_card_extremePts_of_not_collinear` give `extremePts A = A`, so `I = ∅`. Supply `hncol` from the same lemma for all n ≥ 3. |

**Optional nits:**
- **A-N1:** In theorem 1A.4, consider replacing the `let c := …` in the statement with an explicit `(c : Plane) (hc : c = c₂ + lam • (c₂ − c₁))`. This makes it easier to use downstream.
- **A-N2:** `no_injective_unitCycle_in_interiorDegThree` could use `finRotate m` (or `Fin` addition with `[NeZero m]`) instead of `⟨(i+1) % m, Nat.mod_lt _ (by omega)⟩`. The current form elaborates.
- **A-N3:** Optionally add the n = 8 witness as a docstring `example`: an explicit 8-point configuration satisfying all hypotheses of theorem 1. Lean non-vacuity is otherwise already anchored by `h_eight`.
- **A-N4:** Phase 2A should record that the h < ⊤ theorems are instantiable at n ∈ {2, 3, 4}, via `h_two`, `h_three`, `h_four`. Only 1A.4 has an actual instance (n = 2), because no minimiser with n ≤ 4 has a unit cut vertex.
- **A-N5:** The heading "7 public theorems + 1 definition" etc. matches the signatures (7 / 7 / 5 = 19). The debate document's §4 table matches as well.

---

# Part B — Track 2 Spec v1 (`cycle23-converged-kkt-arch-v1`)

## B.0 Facts verified from allowlisted archives

- **C22 RNG formula:**
  - The C22 calibration seed is `22700 + 20·c_idx + s_idx` (`audit_c22_vacancy_d6_cliff.py:2666`), with `calib_ns = [506, 697]`. So n = 506, `seed_idx = 1` uses **RNG 22701** ✓.
  - The generator is `P_init = grid228_best + rng.normal(0, 0.02, (n,2))` (l.2141–2145; `pts_d6 = None` for calibration).
  - The budget was 35 SLTP + 60 L-BFGS-B.
  - The persisted run record in `cycle22_vacancy_d6_cliff.json` has `c_exact_str = 0.315362564253094753117083493542`, `n_stage1_rattlers_1e7 = 10`, and stop reason `max_iter` (29 accepted / 6 rejected).
- **Persisted keys:** `cycle22_vacancy_d6_cliff_coords.json.gz` has top-level keys `{spec_id, git_head_sha, certificates}`.
  - `certificates` holds 26 keys. Only *winners* are persisted. **There is no `n = 506` seed-1 certificate**.
  - The allowlisted keys are `certificates["armB2_calib_n506_winner"]` and `certificates["armB2_calib_n697_winner"]`, each with `{Q = 2^40, xs_int, ys_int, min_d2_int, max_d2_int}`.
- **C20 coordinates:** `cycle20_u8_highprec_coords.json.gz` has top-level keys `{spec_id, C15_n217_a2_reul3_1, C16_n697_a2_disk_02}` (10^85 rationals, `s1_verts`, active lists and `omega`) ✓.
- **C22 grid228 values:** the C22 calibration `c_grid228` values are 506 → 0.10490405193672434 and 697 → 0.10032445153529242. These are usable as reproduction asserts.
- **C22 D₆ compression:** C22's `d6_radial_compress_0995` is **quadratic**: `θ ← θ(1 − 0.005 (r/r_max)²)` (l.2037–2055). This is consistent with the spec's "quadratic" description.

## B.1 BLOCKERS

**B-B1: unedited draft aside inside a normative sealed rule (§0.2, l.19).**
- **The problem:** the allowlist clause reads:
  > "(plus exact `Q = 2^40` re-read of `n = 506` seed 1 ONLY if persisted; wait — check! Only winners were persisted …)"

  This leaves a self-contradictory conditional inside a pre-registered allowlist.
- **The facts are right:**
  - seed 1 is not persisted;
  - the RNG is 22701;
  - 35 + 60 iterations;
  - c ≈ 0.315363 with 10 rattlers.
- **But the sealed text must:**
  - state the rule cleanly;
  - pin the key path `certificates[...]`.
- **It must also define a reproduction acceptance test**: the reproduced 35-iteration result must match the persisted `c_exact_str` and `n_stage1_rattlers_1e7 = 10` from the allowlisted JSON.
- **And it must define what happens on mismatch.** A different numpy/HiGHS build can diverge chaotically over 35 degenerate LP iterations. Suggested handling: log `s1_repro_match = False`, still run with `c_seed` taken from the reproduced oracle, and tag the run `[E]` as "C22-seed-1-like" rather than "reproduction".

**B-B2: `rho_indiv` (§2.4) is reversed, undefined in one case, and not a certificate.** This value is gate-feeding: `SUPPORT_H1` requires `max rho_indiv ≥ 1e-6`, tagged as an exact [V] free cavity. The `track2_checks.py` toy runs show three separate faults.
- **(a) Direction reversed:**
  - §2.3 defines blocking rays as `p − q` (struts) and `q − p` (cables). With that convention a feasible escape `w` satisfies `⟨w, b⟩ > 0` for all `b`, so `w` is the bisector of the **arc containing the rays**. That is `−(bisector of the largest gap)`.
  - §2.4's "unit bisector of p's largest open angular gap" therefore points **into** the cage.
  - Toy: two unit struts with gap 300°. The spec's direction is infeasible already at ρ = 1e-6 (min distance 0.999999134). The negated direction is feasible (1.000000866).
  - Every rattler with an active contact would then report `rho_indiv = 0`. `SUPPORT_H1` would fail spuriously.
- **(b) Undefined for rattlers with no rays:** Stage-1 rattlers with zero active contacts have no gap, so `w_p` is undefined.
- **(c) Not a certificate:**
  - Bisection over ρ ∈ [0, 0.5] assumes a monotone predicate. Along a ray, each strut constraint is infeasible on an interval (t₁, t₂), which can lie strictly inside (0, ρ).
  - Testing only endpoints certifies nothing about the segment.
  - Toy: the search returns ρ = 0.5 while t ∈ [0.062, 0.188] is infeasible.
  - So "largest certified feasible ρ" and "continuous displacement pocket" are both false claims.
- **Fix:**
  - Use the escape direction `w_p` (negated gap bisector, or the gap bisector of *obstacle* rays `q − p` / `p − q`), with an exact rational direction `W ∈ ℤ²`.
  - For zero-ray rattlers, set `W = (1, 0)`.
  - Compute `ρ_max` in closed form, or certify a given ρ exactly on the whole segment:
    - Cable constraints (`d² ≤ max`) are convex in t, so checking endpoints suffices.
    - For each strut neighbour q, check `d²(p + t*W, q) ≥ min_d2` at `t* = clamp(⟨q−p, W⟩/|W|², 0, ρ)` in exact `Fraction` arithmetic.
  - Report `rho_indiv` only for a fully certified segment.

**B-B3: Gate 2B can reach `SUPPORT_H1_ClampingPenalty` vacuously, and the clamp makes that near-automatic.**
- **(i) Vacuous by design:** §4 Gate 2B(2) is "vacuously satisfied if every clamped & fresh run at n retains `n_rat_1e7 ≥ 1`".
- **(ii) Re-emergence by construction:**
  - Phase 2 of `cage_collapse_clamp` "release[s] the clamping penalty completely" and re-optimises `D_ratio` with SLTP.
  - The LP objective is indifferent to rattler coordinates, which is the definition of a rattler. HiGHS vertex solutions move them arbitrarily inside the trust region, and core motion re-opens their contacts.
  - So "rattlers re-emerge" is essentially guaranteed. The "clamping penalty" in the label would then never actually be measured.
- **(iii) Probably ineffective clamp:**
  - `λ_clamp = 0.01/max(1,|R|)` makes the whole pull-in term about 0.01–0.03 in d² units.
  - The τ (D²) scale is about 230–750 in normalised units, with LP steps capped by `r_clamp = 0.03`.
  - There is no Phase-1 efficacy diagnostic.
- **Fix:**
  - Define the clamped candidate as **jam-preserving**: either keep the Phase-1 rattler contacts as active strut constraints throughout Phase 2, or certify the Phase-1 output itself through the Q = 2^40 oracle.
  - Log `n_rat_1e7` after Phase 1 as `clamp_effective`.
  - Allow `SUPPORT_H1_ClampingPenalty` only when, at every target, at least one zero-rattler-robust clamped configuration exists *and* its measured penalty is ≥ 0.02.
  - Otherwise emit a new exclusive label, `INCONCLUSIVE_Arm2B_ClampIneffective [E]`. The ordered gate list stays exhaustive.
- **Also define the clamp precisely:**
  - **d vs d²:** "`d_lin ≥ 1`" versus "`d_lin ≤ D² + tau`". Is τ the new D² or an increment?
  - **The `q_anti` term:** it applies only to `strict_extreme` rattlers. Do `frontier_non_extreme` rattlers use 3 nearest neighbours?
  - **Step acceptance:** an exact all-pairs separation check, and r-shrink on violation, because linearisation error at r = 0.03 is about 1e-3.
  - **Tie-breaks** for "3 nearest".

## B.2 PINS (must be written into spec v2 / the script before seal)

| # | Finding | Required pin |
|---|---|---|
| **B-P1** | **The §3.1 cable-candidate filter is not an "exact superset".** The rule `‖P_i − μ‖ ≥ D/2 − max(0.25,4r) − 0.5` only guarantees that the *farther* endpoint of a diametral pair lies beyond D/2 from μ. The nearer endpoint has only `‖q − μ‖ ≥ D − R_max`. **Measured on real configs:** zero misses, with the nearest cable endpoint 0.41–0.70 inside the margin. Configs: 217 c0 (`R_max − D/2 = +0.246`), 697 c2 (+0.155), 506 C22 (+0.124), 697 C22 (+0.238); 22/53/46/57 cables and 80/210/182/225 pairs within D − 0.25. **Stress test:** a Reuleaux-3 shape (constant width D) loses its vertex–arc cables for every D ≥ 15 at r = 0.08 (and from D = 10 at r = 0). Intermediate SLTP iterates from bowed or Reuleaux-weighted seeds can approach this. Exact acceptance prevents wrong certificates, but missed cables cause spurious rejections and `r_min` stalls. | Use the provably safe threshold `‖P_i − μ‖ ≥ D − R_max − max(0.25, 4r)` (one O(n) pass), or assert `D/2 − 0.5 ≤ D − R_max` each iteration and fall back. Reword "exact superset". |
| **B-P2** | **§2.3's exact-π tie-break decides a meaningless bit.** With k = 2 rays, the max gap is > π unless the rays are *exactly* antipodal; ±1e-12 perturbations both peel. In the exactly antipodal case the strict `> π` rule says "caged". In fact it is a **second-order rattler**: two antipodal struts let p move perpendicular with `d = √(1+t²)`, and a strut + cable admits a curved escape `p + tw + t²z` with `⟨e,z⟩ ∈ [1/(2D), 1/2]` when D > 1 (verified numerically). So the correct exact rule is peel iff max gap **≥ π**, i.e. the rays lie in a *closed* half-plane. Exact ties are realistic in exact-symmetric integer coordinates, such as mirror-symmetric D₆ axis points; this feeds `SUPPORT_D6 … zero_rattler_robust`. For k ≥ 3 near-π vertices, the sign of (gap − π) on `P_int` reflects 1e-12 rounding of a tolerance-defined contact set, so 50-digit `atan2` adds determinism, not meaning. | (i) Replace `atan2` with an exact integer half-plane test: sign tests of `det2` and dot products on the integer ray vectors. (ii) Use the closed-half-plane (≥ π) rule for exact ties. (iii) Log vertices with \|gap − π\| < 1e-6 as `near_pi_ambiguous` and count them conservatively: as rattlers in every zero-rattler claim (`zero_rattler_robust`, `SUPPORT_H5`, `FALSIFY_H1`, `SUPPORT_D6`), and as non-rattlers in `n_rat_1e7 ≥ 5`. (iv) State that peeling iterates to a fixpoint (cascade). |
| **B-P3** | **Arm 2A Gauss-Newton (§2.2) is underspecified.** (a) The unknowns: D (or the ratio) must be a variable, with gauge handled by the pseudo-inverse. (b) The 1e-7 core active set can include micro-gaps; 697 c2 has one at 4.4e-8. Forcing it closed solves a *different* active set. (c) Rattlers are frozen, so after GN moves the core by about 1e-8, a touching rattler can trip the "inactive violation" check, giving `hp_converged = False` for a benign reason. (d) It is unclear which `c_exact` feeds the gates: Q = 2^40 at the float end, or Q = 10^85 after GN. | Pin: unknowns `(P_core, D)` with min-norm steps. Compute active-set stability (core active sets at 1e-8, 1e-7 and 1e-6 must agree, else log `active_set_unstable` and use [E]). Specify a rattler re-placement rule (move each rattler along its certified escape direction, then re-check all pairs). Gates use the Q = 2^40 `c_exact` of the final float config; the Q = 10^85 value is reported as [V]. Do not require `min_d2 ≥ Q²` (blueprint oracle #2) — certify the exact ratio. |
| **B-P4** | **Gate 2A semantics.** (a) `SUPPORT_H5` uses a per-run `c_seed`. The seed-1 run (`c_seed` ≈ 0.315363) could trigger `SUPPORT_H5` with a zero-rattler config 0.0015 *below* the 506 record (0.316918). That does not show the record's rattlers are artifacts. (b) `SUPPORT_H1`'s `c_exact > c_seed + 1e-6` is a progress requirement unrelated to H1, and would send already-converged seeds to INCONCLUSIVE. (c) `c_bare_core < 0.12` is non-discriminating. With 21 rattlers at 506, `c_bare_core` ≈ `T(485) − D` ≈ 23.126 − 23.304 = **−0.178**, so `rattler_defect_share` > 1. | (a) Compare against `c_ref(n)` = the max certified seed value at n (506: 0.316918…, 697: 0.302871…). (b) Replace with convergence evidence (`stop_reason ∈ {r_conv_tol, pred_tol}` and no regression `c_exact ≥ c_seed − 1e-9`), or justify the conjunct. (c) Keep it, but document that it is satisfied trivially when \|R\| is large, or use a share-based threshold. |
| **B-P5** | **Gate 2B definitions.** `c_best_uncon(n)` includes clamped and zero-rattler runs and the 350-iteration Arm 2A runs (Arm 2B uses 250). The certified C22 winners are not explicitly included. The cross-target aggregation for `FALSIFY_H1` (any n?) is not stated. | Rename it `c_best_all(n)` and enumerate its members, including the C22 certified values. Note the budget asymmetry. State the aggregation: FALSIFY if any n; SUPPORT if all n; INCONCLUSIVE otherwise. |
| **B-P6** | **Seed generators are not unambiguous.** | (a) `armchair_shifted_a2`: copy C22 `make_shifted_a2_control(n, 0, rng)` verbatim (A₂ sites `a + b/2 − 0.5`, `(√3/2)b`; `lexsort` by (r², x, y); its own 1e-3 jitter; `normalize_unit_sep`), and state whether the C23 RNG replaces the C22 one. (b) `grid228_best`: copy the C22 code verbatim and assert reproduction against the persisted `c_grid228` (506: 0.10490405193672434; 697: 0.10032445153529242; cliffs: `grid228_stats_1100_1600`) before any sealed run uses it. (c) `s2_radial_bow` / `rad_0995_1e-5` on grid228: pin the centre (cut centre or centroid) and `r_max`. (d) `d6_rad_0992`: the coefficient is 0.008 *quadratic* (not uniform ×0.992). (e) `23500 + 10*idx + k`: define the target order for idx and the (factor, σ) → k map. |
| **B-P7** | **The 2C-B1 cliff conjunct may be unreachable by design.** The matched unconstrained seeds start from the *same* D₆ cliff configuration. In C22 at 1165, D₆ gave −0.15873 with 966 rattlers at 1e-7. The closest C22 analogue (`symbreak_kick_0.02` from the D₆ point) reached only −0.1068 in 35 iterations. So `c_best_uncon − c_best_d6 ≥ 0.10` may be unattainable, forcing B1 into INCONCLUSIVE regardless of the peaks. Also, `c_best_uncon` and `c_best_d6` are not scoped. | Either take the cliff control from C22's certified unconstrained value (0.262340…, allowlisted JSON) or demote the conjunct to descriptive. Scope both maxima to C23 Arm 2C runs. |
| **B-P8** | **The 2C-B2 "converged" proxy (≥ 2 active cables at 1e-7) is weak.** Almost any partially relaxed config has ≥ 2 near-diametral pairs. | Add SLTP `stop_reason` and Stage-2 status to the CONVERGED criterion, or rename the label to something like `CLIFF_LIFT_ABOVE_023`. Keep the [V/E] tagging. |
| **B-P9** | **Runtime realism.** C22 measured 35 SLTP + 60 polish at n ∈ [1165, 1573] in 22–112 s per run (all-pairs; 2261 CPU-s for 120 runs). Scaling to 120 + 150 iterations gives roughly 150–400 s per Arm 2C run even with the cKDTree speedup, so a plausible total is about 5–8 k CPU-s, or **~12–20 min** on 8 workers, against "7.5–10 min". This is non-binding and there is no wall-clock truncation on gates. | State the per-run `elapsed_sec` logging. Keep "non-binding". Optionally allow a synthetic non-target n ≈ 1500 timing probe in `--smoke-test` (currently only 127/151 are allowed). |

## B.3 Optional nits

- **B-N1:** The allowlist should name the key path `certificates[<key>]` for the C22 coords file (folded into B-B1 if done there).
- **B-N2:** The dispatch brief cites `experiments/audit_c21_u8_n697_rigidity.py`. The actual file is `experiments/audit_c21_u8_697_exact_stage2.py`. No spec impact.
- **B-N3:** In 2C-B1, `SUPPORT_D6` (≥ 1e-4) and `FALSIFY_D6` (uncon ≥ d6 − 1e-4) overlap only at exact equality. The "ordered" heading resolves this; add "first match wins".
- **B-N4:** The 10^85 all-pairs big-int check at n = 697 is about 0.3–1 s, not under 0.25 s. This is harmless.
- **B-N5:** §1 Arm 2A says the rattlers supply "> 60% of c_n". Because the share can exceed 100% (B-P4c), reword it as "rattler-hosting accounts for the bulk of c_n".
- **B-N6:** 2C-B2's phrase "lifting Cycle 22's unconverged c_min = 0.2021" refers to the 1573 C22 best (armchair, 0.20214). For 1395 the C22 best (0.25316) came from `grid228_best` unperturbed, which C23 does not rerun. Note this.

## B.4 Checklist coverage

- **Seeds and keys:**
  - allowlist keys: B-B1, B-N1;
  - RNG 22701 ✓, with reproduction acceptance in B-B1;
  - seed unambiguity: B-P6;
  - `cage_collapse_clamp` (d² vs d_lin, q_anti, rattler classes, r_clamp, trust region, stuck/separation): B-B3.
- **Oracles:**
  - §2.1 Q = 2^40 limbs: unchanged from the audited C22 oracle ✓. Max |Δ| at n ≤ 1573 is about 2^46 < 2^52.
  - §2.2 GN and Weyl/Farkas, spurious or missed contacts and the σ_low limb split: B-P3. σ_low should reuse the audited C21 routine verbatim.
  - §2.3 k = 1 (peels ✓), k = 2 antipodal at exact π, and the cascade: B-P2.
  - §2.4 `rho_indiv`: B-B2.
  - cKDTree cable filter: B-P1.
- **Gates:**
  - Exhaustiveness and exclusivity: all four sub-gates are exhaustive and exclusive under ordered evaluation (B-N3). That includes Gate 2B's complement `1e-4 < min_penalty < 0.02`.
  - Circularity and vacuity: B-B3.
  - Semantics: B-P4, B-P5, B-P7, B-P8.
- **Runtime:** B-P9.

## Required content of Spec v2 (summary)

1. Rewrite §0.2 l.19 as a clean rule:
   - key path `certificates[...]`;
   - seed-1 regeneration (RNG 22701, 35 + 60 iterations);
   - match assertion against `c_exact_str = 0.315362564253094753117083493542` and 10 rattlers;
   - defined mismatch handling.
2. Fix `rho_indiv`:
   - escape direction (negated gap bisector) and a default for zero-ray rattlers;
   - exact per-neighbour segment certification (closed form, Fractions);
   - no bisection on a non-monotone predicate.
3. Make `cage_collapse_clamp` jam-preserving and add the `clamp_effective` diagnostic. Remove the vacuous route to `SUPPORT_H1_ClampingPenalty` via the new `INCONCLUSIVE_Arm2B_ClampIneffective` label. Fix the objective notation and acceptance rule.
4. Write in pins B-P1 to B-P9.

---

## Evidence

All scripts are in `<local-audit-dir>/c23_phase1_opus_scripts/`, run with system Python plus sympy 1.14 and mpmath.

- **`lean_side_checks.py`:**
  - P(r₁,r₂) identities;
  - the cubic, with g(79/128) = −16849/262144;
  - the constants sweep;
  - the Oler identity and positivity;
  - the n = 8 witness;
  - the T1 signs.
- **`track2_checks.py`:**
  - the centroid-filter margins on 4 archived configs and the Reuleaux stress test;
  - the `rho_indiv` direction and non-monotone counterexamples;
  - the exact-π second-order escapes.
- **Repo read-only state:** `git status --short` was empty at start and finish, HEAD `63a9a63`. No cycle19 file was accessed. `confirm_peeks = 1`.
