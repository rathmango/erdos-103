# Cycle 19 Phase 2A: Lean 4 Verification Audit (Tracks 1A + 1B)

- **Target:** `research/cycle19` @ `08a5730d8b8a393d1222b5ccc2aece7e438861a4` (HEAD confirmed, working tree clean).
- **Baseline for the diff:** `89c8ced`.
- **Toolchain:** Lean v4.36.0 with Mathlib, as pinned in the repo.
- **Role:** independent, read-only verifier.
  - No repository file was modified.
  - I ran no `lake clean` and no git-state-changing command.
  - All probe files and logs are in a private local audit directory outside the repo.
- **Concurrency:** the Track 2 Python run was left alone.

## Verdict: **PASS WITH CAVEATS**

- Both modules build and elaborate cleanly from scratch.
- All public theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Every claimed statement matches the Phase 1 / spec-v2 blueprint and is non-vacuous.
- None of the caveats (C1–C4 below) affects soundness or the stated constants. They are disclosure and wording items for the write-up.

---

## 1. Frozen-file boundary and diff `89c8ced..08a5730` ✅

```
M  Erdos103.lean                              (+2: two `public import` lines)
A  Erdos103/SharpOffLatticeAndStability.lean  (587 lines)
A  Erdos103/SixSectorBounds.lean              (3372 lines)
```

- No other `.lean` file, `lakefile*`, `lean-toolchain` or `lake-manifest.json` changed.
- The diff to `Erdos103.lean` is exactly:
  ```
  +public import Erdos103.SharpOffLatticeAndStability
  +public import Erdos103.SixSectorBounds
  ```
- The same commit also touches three non-Lean files. These are the Track 2 pre-execution seal named in the commit message:
  - `docs/specs/cycle19_peak_cliff_jamming_and_u8_spec.md` (+18/−7)
  - `docs/verifications/cycle19_phase1_opus_spec_v2_reaudit.md` (+44)
  - `experiments/audit_c19_peak_cliff_jamming_u8.py` (+3040)
- None of the three is imported by Lean, so the Lean frozen boundary holds (see C4).

## 2. Build and fresh elaboration ✅

| Check | Result |
|---|---|
| `lake build Erdos103 Solution` | `Build completed successfully (7339 jobs)`, exit 0 |
| `lake env lean Erdos103/SharpOffLatticeAndStability.lean` (fresh) | exit 0, **empty output** (0 errors, 0 warnings), ≈18 s |
| `lake env lean Erdos103/SixSectorBounds.lean` (fresh) | exit 0, **empty output**, ≈20.5 s |

Keyword scan of both new modules, with comments and docstrings excluded:

- Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `maxHeartbeats`, `unsafe`, `implemented_by` and `extern`.
- The only `decide` is a plain kernel `decide` used to discharge `NeZero (100000 : ℕ)`.

## 3. Axiom audit ✅

I wrote a probe file outside the repo. It imports `Erdos103` and runs two checks:

1. An environment-level enumeration via `Lean.collectAxioms`, over **every** public, non-internal constant whose module is one of the two new modules.
2. `#print axioms` on each theorem by name.

| Module | Public constants | Private |
|---|---|---|
| `SharpOffLatticeAndStability` | 6 | 37 |
| `SixSectorBounds` | 3 | 464 |

Every public constant depends on `[propext, Classical.choice, Quot.sound]` only:

| Theorem | Axioms |
|---|---|
| `eventually_uniform_offLattice_ge_sqrt_of_defect_ge` | std 3 |
| `eventually_uniform_offLattice_ge_three_div_200000_sqrt` | std 3 |
| `sharpOler_master_deficit_le` | std 3 |
| `linear_isodiametric_area_stability` | std 3 |
| `hull_cubic_edge_sum_le` | std 3 |
| `hull_max_edge_le_five_mul_diam_rpow` | std 3 |
| `eventually_secondOrderDefect_ge_inv_250` | std 3 |
| `eventually_uniform_offLattice_ge_three_div_500_sqrt` | std 3 |
| `exists_sixSector_pack_gt_thue` *(9th, not in the dispatch list; see C1)* | std 3 |

The enumeration found no other public declarations, so there are no hidden public defs carrying axioms.

## 4. Mathematical and statement faithfulness

### Track 1A: `SharpOffLatticeAndStability.lean` ✅

**(a) Off-lattice bound.**

As elaborated:

```
∀ {δ}, 0 < δ → (∀ᶠ n, δ ≤ secondOrderDefect n) →
  ∀ᶠ n, ∀ A, IsMinimiser n A → ∀ v₁ v₂, IsSeparated' 1 (planarLattice v₁ v₂) →
    ∀ f : Plane ≃ᵢ Plane, 3/2 * δ * √n ≤ #{x ∈ A.image f | x ∉ planarLattice v₁ v₂}
```

- **Uniformity.** The eventual threshold depends only on δ and the defect threshold. It is `max(max N_def 2)(max K₁ K₂)` with `M = 80000/δ + 1`, `K₁ = ⌈M⁶⌉ + 1`, and `K₂ = ⌈(20δ + 4)²⌉ + 1`. The quantifiers over `A, v₁, v₂, f` sit inside `∀ᶠ`, so the bound is genuinely uniform over all lattices and all isometries.
- **Degenerate lattices are covered, and there is no `h n < ⊤` hypothesis.** The proof splits on `covolume v₁ v₂ = 0`:
  - **Degenerate branch (line 386 ff.):** `collinear_planarLattice_of_covolume_eq_zero_local` followed by `card_le_diam_add_one_of_collinear`, giving `|S_on| ≤ D + 1`.
  - **Non-degenerate branch:** `sep_int_comb_of_covolume_ne_zero` converts set-separation into integer-combination separation, then `card_lattice_subset_le_isodiametric_plus_two_thirds` applies.
  - In both branches the hypothesis is *set*-separation `IsSeparated' 1 (planarLattice v₁ v₂)`, which is meaningful even at covolume 0. This fixes the gap I flagged in Phase 1.
- **Corollary.** `…_three_div_200000_sqrt` instantiates δ = 1/100000 from the pre-existing `eventually_secondOrderDefect_ge`. It is an honest specialisation: `(3/2)(1/100000) = 3/200000` by `norm_num`.

**(b) SharpOler stability family.**

All four theorems take `{n m} (hn : 3 ≤ n) {A} (hA : IsMinimiser n A) (P : CyclicPoly (extremePts A) m)`.

- **Statements match the Phase 1 formulas:**
  - `sharpOler_master_deficit_le`: `(2/√3)(πD²/4 − area) + ½(πD − perim) ≤ (π/√3)(√3/2 − σ)D − (π/(2√3))σ² + 1`.
  - Linear area stability.
  - `hull_cubic_edge_sum_le`, via `polyArea_isodiametric_cubic_deficit` with constant `1/(48D)`.
  - `hull_max_edge_le_five_mul_diam_rpow`: `dist(P.v i, P.v (next i)) ≤ 5·minDiam n^(2/3)`. I re-checked the numeric slack 106.87 < 125.
- **Non-vacuity:** a `CyclicPoly (extremePts A) m` exists for every minimiser, by the pre-existing `exists_cyclicPoly`, so these statements are not vacuous.

### Track 1B: `SixSectorBounds.lean` ✅

**Band constants.**

- `private structure ArmBand` encodes every Phase 1 separation constraint as a proof-carrying field. The fields are listed below.

  | Field | Constraint |
  |---|---|
  | `hu_width` | `3/200 ≤ u1 − u0` |
  | `hu1_le` | `u1 ≤ 3/40` |
  | `htLo_eq` | `hCut + tLo = 1` |
  | `htDbl_le` | `tDbl ≤ 99/100` |
  | `hsl0_le` | `sl0²(1−u0²) ≤ u0²` (slope under-bound at the band start) |
  | `hsl1_ge` | `u1² ≤ sl1²(1−u1²)` (slope over-bound at the band end) |
  | `htLo_margin` | `½ + sl1·dArm6 < tLo` (adjacent-column clearance) |
  | `hIn_margin` | p_L vs. column k−1 |
  | `hOut_margin` | p_R vs. column k+1 |
  | `hCol_margin` | p_R vs. own column |

- The five instantiated bands are listed below. `(u0, u1, s0, hCut, tLo, tDbl)` are identical to the spec-v2 blueprint table.

  | Band | u0 | u1 | s0 | hCut | tLo | tDbl | sl0 | sl1 |
  |---|---|---|---|---|---|---|---|---|
  | 0 | 0 | 3/200 | 19/2000 | 1217/2500 | 1283/2500 | 9477/10000 | 0 | 1501/100000 |
  | 1 | 3/200 | 3/100 | 7/250 | 2369/5000 | 2631/5000 | 4799/5000 | 1500/100000 | 3002/100000 |
  | 2 | 3/100 | 9/200 | 47/1000 | 288/625 | 337/625 | 2427/2500 | 3001/100000 | 4505/100000 |
  | 3 | 9/200 | 3/50 | 131/2000 | 4477/10000 | 5523/10000 | 9809/10000 | 4504/100000 | 6011/100000 |
  | 4 | 3/50 | 3/40 | 21/250 | 2173/5000 | 2827/5000 | 99/100 | 6010/100000 | 7522/100000 |

- **Independent float re-check (my own script):**
  - Every slope bound holds exactly, in rationals.
  - `hCut + tLo = 1` holds for every band.
  - The margins are all positive but thin:

    | Margin | Range |
    |---|---|
    | `tLo` | 1.9e-4 to 2.6e-4 |
    | `In` | 4.0e-4 to 7.2e-4 |
    | `Out` | 5.2e-4 to 8.6e-4 |
    | `Col` | ≥ 1.11 |

    In Lean they are discharged by `norm_num` / `nlinarith` using `866025/10⁶ < dArm6 < 86603/10⁵`, so the thin margins are kernel-certified (see C2).
- **Gain:**
  - The model gain is `Σ_b (u1−u0)/dArm·(1−tDbl)` per sector ≈ 0.002612·R, or **0.015672·R** over six sectors.
  - The Lean claim is `146/10000 = 0.0146·R`, which leaves 0.00107·R for guard-column and discretisation losses (see C3).

**Secant bounds.**

- The circle is handled through linear slope envelopes `sl0` and `sl1` on each band, i.e. secant-type bounds on `f(x) = √(R² − x²)` (fields `hsl0_le` and `hsl1_ge`).
- The column-wise carved and added counts are bounded through `sum_carved_col_le`, `sum_added_col_ge`, `card_zmod_fract_lt_le` and `card_zmod_fract_ge_ge`.
- `sum_halfBand_net_ge` requires `200000 ≤ R`. This is the **R₀ = 200,000** adopted from the Phase 1 debate addendum, which fixes the earlier N2-1 under-count.

**C6 rotation and the ZMod 100000² bijection.**

- The shift grid is `NGrid = 100000` (line 382).
- The lattice basis is `e1 = (0, 1)` and `e2 = (dArm6, ½)`.
- `rot60Linear p = (½p₀ + d·p₁, −d·p₀ + ½p₁)` is an isometry (`rot60Linear_norm`), with `rot60 e1 = e2` and `rot60 e2 = e2 − e1`.
- `phi60 (a, b) = (−b, a + b)` on `ZMod N × ZMod N`, with inverse `(q₁ + q₂, −q₁)`.
- With `shiftVec (a, b) = a/N·e1 + b/N·e2`:
  - `rot60(shiftVec(a, b)) = a/N·e2 + b/N·(e2 − e1) = (−b)/N·e1 + (a + b)/N·e2 = shiftVec(phi60(a, b))`, modulo integer lattice vectors.
  - `rot60_shiftVec_sub` proves exactly this, with the lattice correction.
- The proof re-indexes the per-sector sum with `Equiv.sum_comp` over the bijection (line 3232), so every rotated sector has the same discrete average.

**Six-sector separation and cardinality.**

- **Separation:** `sixSectorPack_isSeparated` (line 1781), assembled from three lemmas:
  - `baseDisk6_isSeparated`;
  - `sectorAdded6_isSeparated`, with the per-band margins;
  - `rot60_iter_cone_dist_ge`, which handles cross-sector pairs for rotations r ≠ 0.
- **Norm bound:** `sixSectorPack_norm_le`.
- **Cardinality:** `sixSectorPack_card_eq` gives `|base| − Σ carved + Σ added`. Disjointness comes from the injectivity and inverse lemmas for `rot60^[m]`.
- **Base count:** `card_a2_ball_ge` followed by `sum_baseDisk6_card_ge` lower-bounds the shift-average of the A₂ ∩ ball count by `(2π/√3)R²` up to an O(R) error. With fixed N = 10⁵, the discretisation term is ≈ 4.3e-5·R, which the 0.00107·R margin absorbs.

**Pigeonhole.**

- `exists_sixSector_pack_gt_thue` (line 3205): for `200000 ≤ R`, there is an `S` with `IsSeparated' 1 S`, `∀ p ∈ S, ‖p‖ ≤ R`, and `(2π/√3)R² + (146/10000)R ≤ |S|`.
- It is obtained from `N²·((2π/√3)R² + 0.0146R) ≤ Σ_p |pack p|` by `Finset.exists_le_of_sum_le` (line 3292). This is the correct averaging step.

**1/250 (line 3302).**

- Threshold: `n ≥ 1.6·10¹¹`. Since `2√3/π > 1.1`, `T = √((2√3/π)n) ≥ 400002`. Set `R = T/2 − 1/500 ≥ 200000`.
- Then `(2π/√3)R² = n − (2π/√3)(1/250)(T/2) + (2π/√3)(1/500)²`.
- `(2π/√3)/250 ≈ 0.014510 < 0.01456`, and `0.01456·T/2 ≤ 0.0146·R` because `0.00002·T/2 ≥ 4 ≫ 0.0146/500`. Hence `n ≤ |S|`.
- Take an `n`-subset `A`. Then `minDiam n ≤ diam A ≤ 2R = T − 1/250`, so `secondOrderDefect n = T − minDiam n ≥ 1/250`. The chain is clean.
- **3/500·√n:** `eventually_uniform_offLattice_ge_three_div_500_sqrt` instantiates Track 1A with δ = 1/250 and `(3/2)(1/250) = 3/500`. The full uniform, degenerate-inclusive statement is inherited.

## 5. Caveats (non-blocking)

- **C1: extra public theorem.** `exists_sixSector_pack_gt_thue` is a 9th public theorem, not in the dispatch's list of 8. It is axiom-clean and mathematically meaningful: it is the explicit packing witness. List it in the Phase 2 manifest and paper so the public surface is fully enumerated.
- **C2: thin, linearised margins.**
  - Separation uses linear slope envelopes (`sl0`, `sl1`) and margins of order 10⁻⁴. They are kernel-verified, so this is sound.
  - But the construction is not robust to any rounding of the constants in the prose. Quote the constants exactly as rationals in the paper, as the Lean does.
- **C3: gain constant is conservative.**
  - The Lean-certified gain is 0.0146·R against a model of ≈ 0.01567·R; the slack absorbs guard and discretisation losses.
  - The certified constant 1/250 is therefore "for this method with these constants". It is not the method's limit, and that wording should stay consistent with the addendum's "optimal for this method" phrasing.
  - In particular, do not claim 1/250 as sharp.
- **C4: commit scope.** Commit `08a5730` bundles the Track 2 seal (spec delta, re-audit doc, sealed script) with Tracks 1A and 1B. This does not affect the Lean boundary. For I4.a accounting, the seal is *this* commit, and any `cycle19_*.json` must post-date it (`git log` ordering).

## 6. Reproduction

All steps are read-only.

```
git rev-parse HEAD                     # 08a5730d…
git diff --name-status 89c8ced 08a5730
lake build Erdos103 Solution           # exit 0, 7339 jobs
lake env lean Erdos103/SharpOffLatticeAndStability.lean   # empty output
lake env lean Erdos103/SixSectorBounds.lean               # empty output
lake env lean <out-of-repo probe>      # #print axioms + collectAxioms enumeration
```
