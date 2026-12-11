# N10Cert — Milestone M4a report

Status: **[L-PROBE]** — compiled, axiom-checked and differentially tested by the author only;
not independently audited.

Scope: the new library `N10Cert` gives `n = 10` everything `N12Cert` gives `n = 12` except the
covering hypothesis: the target number `z10` (root of the explicit degree-22 polynomial `P10`,
unique in the published bracket), the exact candidate `S10` from the Kronecker RUR witness, the
5 local frames, and the conditional theorem. No VM, tree-replay, root-cover or covering-tree
code.

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`. Branch `rathmango/m4a-n10`, base `627fe54`
(`research/n10-12-13-lean4`). Machine for all timings: Apple M5 Pro, macOS 26.6.

## Acceptance gates

| Gate | Result |
|---|---|
| `lake build N101213Core N12Cert N10Cert` from scratch (build outputs of the three libraries deleted first) | `Build completed successfully (5262 jobs).` — 48 modules rebuilt, 0 warnings, 0 errors; 105.0 s wall, peak RSS 2.47 GB (largest process, `/usr/bin/time -l`) |
| Forbidden tokens (`sorry`, `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `maxRecDepth`, `maxHeartbeats`, `admit`, `set_option`; word match over all 48 Lean files of the three libraries) | no hits |
| No docstring line begins with a declaration keyword at column 0 (audit 025, ADV-8) | no hits in the three libraries |
| Frozen paths (`N11Gate2/`, `Erdos103/`, `paper_n11/`, `paper_n10_12_13/`, `proofs/`, `research/seals/`, `gpu_certified/`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `gen_n10_12_13/{ISA.md,compile.py,emulate.py,sweeps.py}`) | `git diff 627fe54` empty (0 lines) |
| Lines ≤ 120 characters, files ≤ 10k lines, `module` headers | Lean: max 103 chars/line, longest `N10Cert` file 838 lines (`Data.lean`, generated); Python: max 115 |
| `#print axioms` of every theorem (188: all of `N10Cert` and of the three new core files) | 124 × `[propext, Classical.choice, Quot.sound]`, 57 × `[propext]`, 5 × `[propext, Quot.sound]`, 2 × no axioms |
| Conditional theorem of item 4 | `N10Cert.n10_conditional` (statement below) |
| Total kernel time of all `decide +kernel` checks (72 in `N10Cert`) | ≈ 33–34 s net of imports (61–63 s as summed file wall times); table below |
| Cost of one polynomial identity, measured before the design was fixed | prototype with one identity (`deg Q = 63`, 153-bit quotient coefficients): ≈ 1.2 s net of imports, ≈ 1.8 GB RSS including imports. In the final file the 16 identities with a nonzero quotient cost ≈ 0.8 s each. Affordable as stated, so no change of approach was needed |
| `lakefile.toml` | one `[[lean_lib]] name = "N10Cert"` block appended at the end; `defaultTargets` unchanged |

`decide +kernel` is the only evaluation mechanism (kernel reduction; no compiled code is
trusted).

### Changes outside `N10Cert/` (all listed)

| File | Change |
|---|---|
| `N101213Core/LPoly.lean` (new, 262 lines) | list polynomials |
| `N101213Core/QIvArith.lean` (new, 321 lines) | rational interval arithmetic, frame change |
| `N101213Core/RUR.lean` (new, 75 lines) | RUR points, edge identity test |
| `N101213Core.lean` | 3 added `public import` lines |
| `N101213Core/Lemma31Fast.lean` | module docstring only (audit 025 ADV-1: title no longer claims kernel-cheaper; measured numbers added) |
| `N12Cert/Main.lean` | module docstring reflowed (audit 025 ADV-8); no statement touched |
| `lakefile.toml` | `N10Cert` library block appended |

No existing statement, definition or proof in `N101213Core/` or `N12Cert/` was changed. The
three new core files are size-generic (`n = 13` needs the same polynomial, interval and RUR
lemmas), which is why they are in the core and not in `N10Cert/`.

Audit 025 ADV-2 (tamper helpers per size): the `n = 10` helper `tamperWeight` lives in
`N10Cert/TamperData.lean`. `Frame31Z.setWeight` was **not** removed from the core, because
that would be a deletion in `N101213Core/` and `N12Cert/TamperData.lean` uses it; moving it is
left to a task that may edit both.

## File map

### `N10Cert/`

| File | Lines | Kind | Content |
|---|---|---|---|
| `Data.lean` | 838 | generated | `P10c`, `dP10c`, brackets, `M10`, `nx10c`, `ny10c`, `A2c10`, `A4c10`, `SM10c`, edges, `rurEdges10` (quotients), `U10`, `L10`, `sqrtLo10/Hi10`, Krawczyk box `Q0z10 / D0c10`, `uHi10` |
| `Defs.lean` | 102 | hand | computable definitions: `nx10`, `ny10`, `P10q`, `edgeCheck10`, the enclosure chain, `Q0box10`, `enclosureCheck10`, `d2Iv10` |
| `Root.lean` | 227 | hand | explicit `P10`, `P10' > 0` on `[7.71, 7.72]`, `z10`, uniqueness, brackets, `cutoff10` |
| `CheckEdges.lean` | 102 | hand, kernel | auxiliary polynomial checks; the 18 edge identities, one declaration per edge |
| `CheckEnclosure.lean` | 22 | hand, kernel | `enclosureCheck10 = true` |
| `Candidate.lean` | 306 | hand | `S10`, exact edge lengths, enclosures of real quantities, Krawczyk-box membership, all pairs, `hS1`, `hS2`, `hSact` |
| `FrameData.lean` | 818 | generated | per frame: `Qz10_f`, `edges10_f`, `wt10_f`, `Z10_f : Frame31Z 10` |
| `CheckF0.lean` … `CheckF4.lean` | 21 each | hand, kernel | `Z10_f.check = true` |
| `Frames.lean` | 226 | hand | `Z10`, `F10`, `qs10`, frame facts, `lemma31_n10`, `boxClosed_local_n10` |
| `Main.lean` | 104 | hand | `Cover10`, `n10_global`, `n10_conditional` and variants |
| `TamperData.lean` | 156 | generated | 15 frame tampers, 2 identity tampers |
| `Tamper.lean` | 62 | hand, kernel | 18 rejections |

### `gen_n10_12_13/` (stdlib Python, run with `-B -I`; certificate and seal opened read-only)

| File | Lines | Content |
|---|---|---|
| `n10_model.py` | 550 | exact model built from the certificate; transcription of the Lean definitions (`LPoly`, `QIv`, Lemma 3.1 checks) |
| `gen_n10_lean.py` | 411 | emits `Data.lean`, `FrameData.lean`, `TamperData.lean`; `--check` compares byte for byte |
| `n10_lock4_diff.py` | 407 | differential check against the reference; writes `results/n10_lock4_diff.json` |

Reproducibility: `python3 -B -I gen_n10_12_13/gen_n10_lean.py --check` prints `OK` for the three
files. sha256: `Data.lean` `6fb65de7…f551ce`, `FrameData.lean` `88efdcc8…3a6e42`,
`TamperData.lean` `5ca0120d…411771`. Inputs: certificate
`proofs/n10_exact/n10_certificate.json.gz` sha256 `696c8bcd…7f67aa`; seal 009 sha256
`6e74fa77…68ddd`; reference `verify_exact_cert.py` sha256 `92517666…20c78a`.

`P10` in `Root.lean` is hand-written as an explicit expression; `P10_eq_eval` proves that it
is the evaluation of the generated coefficient list `P10c`, so a typo would not compile.

## 1. The target number (`Root.lean`)

```lean
noncomputable def P10 (z : ℝ) : ℝ :=
  z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
    + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
    - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
    - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
    - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241

theorem P10d_pos {z : ℝ} (h1 : 771 / 100 ≤ z) (h2 : z ≤ 772 / 100) : 0 < P10d z
theorem P10_strictMonoOn : StrictMonoOn P10 (Set.Icc (771 / 100 : ℝ) (772 / 100))
theorem exists_root_tight : ∃ z : ℝ, ((zTightLo : ℝ) ≤ z ∧ z ≤ (zTightHi : ℝ)) ∧ P10 z = 0
noncomputable def z10 : ℝ := Classical.choose exists_root_tight
theorem P10_existsUnique_root : ∃! z : ℝ, z ∈ Set.Icc (771 / 100 : ℝ) (772 / 100) ∧ P10 z = 0
theorem P10_existsUnique_root_of_bracket {lo hi : ℚ} (h : Bracket10 lo hi) :
    ∃! z : ℝ, z ∈ Set.Icc (lo : ℝ) (hi : ℝ) ∧ P10 z = 0
theorem z10_pos : 0 < z10
theorem cutoff10 : (L10 : ℝ) ≤ (U10 : ℝ) ^ 2 / z10      -- U10 = 2^25, L10 = 145965703161741
```

Brackets. The published bracket is `[7.71, 7.72]` (seal 009 `constants.n10.z_bracket_lo/hi`,
the paper's `\PubConstZTenBracketLo`); the final statement uses it. `Bracket10 lo hi` says
`7.71 ≤ lo ≤ hi ≤ 7.72` and `P10 lo ≤ 0 ≤ P10 hi` (rational evaluation); it is proved by kernel
evaluation for the certificate `z_bracket` (width `1.19 · 10⁻³⁴`), the certificate
`z_tight_bracket` (width `9.7 · 10⁻⁶²`) and the seal 009 decimal brackets `z_lo/z_hi`,
`z_exact30_*`, `z_exact12_*`. `z10` lies in each of them and is the unique root there.

Method.
* Existence: `P10(zTightLo) < 0 < P10(zTightHi)` in `ℚ` and the intermediate value theorem.
* `P10' > 0` on the whole bracket: `LPoly.posOnCheck` with centre `c = 1543/200`, radius
  `r = 1/200`: with `e = ` Taylor shift of `P10'` at `c` (exact rationals),
  `r · ∑_{k≥1} |e_k| r^(k-1) < e₀` (numerically `3.5 · 10¹⁶ < 1.19 · 10¹⁸`).
* Uniqueness: `strictMonoOn_of_deriv_pos`. No Sturm sequence, no irreducibility.

## 2. The candidate (`Candidate.lean`)

```lean
noncomputable def A10 : ℝ := P10d z10                       -- P10'(z10)
noncomputable def Sm10 : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) SM10c z10
noncomputable def X10 (i : Fin 10) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (nx10 i) z10
noncomputable def Y10 (i : Fin 10) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (ny10 i) z10
noncomputable def S10 (i : Fin 10) : ℝ × ℝ := rurPoint (M10 : ℝ) A10 Sm10 (X10 i) (Y10 i)

theorem S10_fst (i : Fin 10) : (S10 i).1 = X10 i / ((M10 : ℝ) * A10)
theorem S10_snd (i : Fin 10) :
    (S10 i).2 = Y10 i / ((M10 : ℝ) * A10) * (Real.sqrt Sm10 / |(M10 : ℝ) * A10|)
theorem Sm10_pos : 0 < Sm10
theorem S10_unit_edges : ∀ e ∈ unitEdges10, distSq (S10 e.1) (S10 e.2) = 1
theorem S10_diam_edges : ∀ e ∈ diamEdges10, distSq (S10 e.1) (S10 e.2) = z10
theorem S10_pair (i j : Fin 10) : i = j ∨ distSq (S10 i) (S10 j) = 1 ∨
    distSq (S10 i) (S10 j) = z10 ∨ (1 < distSq (S10 i) (S10 j) ∧ distSq (S10 i) (S10 j) < z10)
theorem S10_sep : ∀ i j : Fin 10, i ≠ j → 1 ≤ distSq (S10 i) (S10 j)
theorem S10_le_z10 : ∀ i j : Fin 10, distSq (S10 i) (S10 j) ≤ z10
theorem S10_active : ∀ i : Fin 10, ∃ j : Fin 10, j ≠ i ∧
    (distSq (S10 i) (S10 j) = 1 ∨ distSq (S10 i) (S10 j) = z10)
```

Relation to the certificate. `M10 = 36372` is the lcm of the denominators of
`kronecker_rur_witness.nx_polys / ny_polys`; `nx10 i = M10 · NX_i`, `ny10 i = M10 · NY_i`
(integer polynomials) and `SM10c = M10² · S` with `S = z · P10'² − (NX_2 − NX_0)²`. So
`x_i = NX_i(z10) / P10'(z10)`, `y_i = NY_i(z10) / P10'(z10) · y_ref`,
`y_ref = +√S(z10) / |P10'(z10)|` (certificate `y_sign = 1`), as in the task statement.
`ny10_base_ref` records the reference's side conditions `NY_0 = 0`, `NY_2 = P10'`.

Active edges (13 unit, 5 diameter). For each edge `(i, j, diam)` with quotient witness `Q_e`
the kernel checks the identity in `ℤ[z]` (coefficient lists)

`A2c10 · (nx_i − nx_j)² + SM10c · (ny_i − ny_j)² = z^[diam] · A4c10 + Q_e · P10c`,

with `A2c10 = M10² P10'²`, `A4c10 = A2c10²`, `SM10c = z · A2c10 − (nx_2 − nx_0)²` (each also
checked against its definition). `rurEdgeCheck_sound` evaluates it at the root
(`P10 z10 = 0`), and `distSq_rurPoint` turns it into `distSq = 1` or `= z10` (uses
`M10 · A10 ≠ 0` and `Sm10 ≥ 0`). No interval arithmetic enters the edge equalities. The
quotients are recomputed by exact division in `n10_model.py` and equal M0's
`results/rur_quotients_n10.json` (checked by the diff script). Sizes: 16 quotients of degree
63 with coefficients ≤ 153 bits, and 2 zero quotients (edges `(0, 1)` and `(0, 2)`, whose
identities hold in `ℤ[z]` without reduction); the two sides have degree ≤ 85 and coefficients
≤ 180 bits.

Inactive pairs (27). As in the reference (lines 612–618), on the frame-0 Krawczyk box:
`pairs10` (kernel) shows for every non-active pair `u_hi < d²(Q0box_i, Q0box_j)` and
`d²(…) < 1` in exact interval arithmetic; `q0_inQ0box` puts the exact frame-0 coordinates
into the box; `distSq (S10 i) (S10 j) = z10 · distSq (q0 i) (q0 j)` and `u_hi · zCertLo = 1`,
`zCertLo ≤ z10` give `1 < distSq < z10`.

## 3. The 5 local frames (`Frames.lean`)

```lean
def Z10 (f : Fin 5) : Frame31Z 10            -- generated Z10_0 … Z10_4
def F10 (f : Fin 5) : Frame31 10 := (Z10 f).toFrame31
noncomputable def qs10 (f : Fin 5) (m : Fin 10) : ℝ × ℝ :=
  frameMap (S10 (Z10 f).a) (S10 (Z10 f).b) z10 (S10 m)

theorem Z10_check : ∀ f : Fin 5, (Z10 f).check = true
theorem Z10_anchors : ∀ f : Fin 5, diamEdges10.getD f.val (0, 0) = ((Z10 f).a, (Z10 f).b)
theorem Z10_edges : ∀ f : Fin 5, (Z10 f).edges =
    (unitEdges10.map fun e => (⟨e.1, e.2, false⟩ : Edge 10)) ++
      ((diamEdges10.filter fun e => e ≠ ((Z10 f).a, (Z10 f).b)).map fun e => ⟨e.1, e.2, true⟩)
theorem Z10_params : ∀ f : Fin 5, (Z10 f).Rn = 1 ∧ (Z10 f).Rd = 500 ∧
    (Z10 f).W = 1000000000000 ∧ (Z10 f).D = (if f = 0 then D0c10 else D10) ∧
    (Z10 f).edges.length = 17
theorem F10_params (f : Fin 5) : (F10 f).R = 1 / 500 ∧ (F10 f).W = 1000000000000
theorem Z10_wt_length : ∀ f : Fin 5, ∀ m : Fin 10, m ≠ (Z10 f).a → m ≠ (Z10 f).b →
    ∀ ax sg : Bool, ((Z10 f).wt m ax sg).length = (Z10 f).edges.length
theorem Q10_eq_ref : ∀ f : Fin 5, ∀ m : Fin 10, (F10 f).Q m = Qref10 f m
theorem qs10_inQBox (f : Fin 5) (m : Fin 10) : InQBox ((F10 f).Q m) (qs10 f m)
theorem qs10_anchor0 (f : Fin 5) : qs10 f (F10 f).a = (0, 0)
theorem qs10_anchor1 (f : Fin 5) : qs10 f (F10 f).b = (1, 0)
theorem qs10_frame (f : Fin 5) (v w : Fin 10) :
    distSq (qs10 f v) (qs10 f w) = distSq (S10 v) (S10 w) / z10
theorem qs10_unit (f : Fin 5) : ∀ e ∈ (F10 f).edges, e.diam = false →
    distSq (qs10 f e.i) (qs10 f e.j) = 1 / z10
theorem qs10_diam (f : Fin 5) : ∀ e ∈ (F10 f).edges, e.diam = true →
    distSq (qs10 f e.i) (qs10 f e.j) = 1
theorem qs10_isFrameOf (f : Fin 5) : IsFrameOf (1 / z10) (qs10 f) (candidateSet S10)
theorem F10_check (f : Fin 5) : (F10 f).check = true
theorem lemma31_n10 (f : Fin 5) {q : Fin 10 → ℝ × ℝ} {u : ℝ} (ha …) (hb …) (hclose …)
    (hunit …) (hdiam …) (hu : 1 / z10 ≤ u) : q = qs10 f ∧ u = 1 / z10      -- Lemma 3.1(a)
theorem boxClosed_local_n10 (f : Fin 5) {B : Fin 10 → IntBox} {sx sy : Bool}
    {τ : Fin 10 → Fin 10} (hchk : localCheck (k := 8) (F10 f) U10 B sx sy τ = true) :
    BoxClosed (k := 8) U10 z10 S10 B
```

`q*_f = qs10 f` is the *same labelled* `S10` in every frame (`qs10_frame` holds for all pairs
`v, w` with the identity labelling): the similarity `p ↦ ((p − a)·(b − a), (p − a)×(b − a)) / z10`
with `a = S10 a_f`, `b = S10 b_f`, which sends the anchors to `(0, 0)`, `(1, 0)` because
`‖b − a‖² = z10` (diameter edge).

Enclosures `Q_f` (identical to the reference's `Q_frames[f]`, see the diff check):
* `f = 0`: the certificate's Krawczyk box, centre ± `10⁻³⁶`, anchors exact; numerators over
  `D0c10 = 2¹⁷⁰ · 5³⁶` (254 bits).
* `f ≥ 1`: `Qref10` = `propIv` of the frame-0 box (the reference's
  `propagate_frame_quadratic_from_frame0`: `(dx·dvx + dy·dvy, dy·dvx − dx·dvy)` in exact
  interval arithmetic, no division), anchors exact; numerators over `D10 = D0c10²`
  (≤ 153 digits, written `bigZ hi lo`). `Q10_eq_ref` checks in the kernel that the generated
  numerators denote exactly this box.

Frame type and parameters: `Frame31Z` (integer form, as audit 025 ADV-1 recommends) with the
certificate anchors, the reference's edge order, `R_f = 1/500`, `W = 10¹²` and the
certificate weights.

### Kernel cost (`/usr/bin/time -l lake env lean <file>`, two runs)

| File | Wall run 1 / run 2 (s) | Peak RSS (GB) | Net of imports (s) |
|---|---|---|---|
| import baseline `N10Cert.Defs` | 2.60 / 2.59 | 1.36 | — |
| import baseline `N10Cert.FrameData` | 2.58 / 2.59 | 1.33 | — |
| `Root.lean` (11 checks: Taylor test, 6 brackets, cutoff …) | 3.00 / 3.48 | 1.46 | ≈ 0.4–0.9 |
| `CheckEdges.lean` (18 identities + 6 small checks) | 15.32 / 16.66 | 1.65 | ≈ 12.7–14.1 |
| `CheckEnclosure.lean` (1 check) | 5.28 / 5.75 | 1.66 | ≈ 2.7–3.2 |
| `Candidate.lean` (5 checks, incl. all 100 pairs) | 2.77 / 2.59 | 1.48 | ≈ 0.2 |
| `CheckF0.lean` | 5.16 / 5.14 | 2.04 | ≈ 2.6 |
| `CheckF1.lean` | 5.74 / 5.88 | 2.04 | ≈ 3.2 |
| `CheckF2.lean` | 6.04 / 5.79 | 2.04 | ≈ 3.3 |
| `CheckF3.lean` | 5.18 / 5.38 | 2.04 | ≈ 2.7 |
| `CheckF4.lean` | 6.28 / 5.44 | 2.04 | ≈ 3.3 |
| `Frames.lean` (8 checks, incl. `Q10_eq_ref`) | 3.34 / 2.83 | 1.51 | ≈ 0.5 |
| `Tamper.lean` (18 checks) | 3.33 / 3.82 | 1.42 | ≈ 0.7–1.2 |

Sum over the 11 files with kernel checks: 61.4 s (run 1) and 62.8 s (run 2) wall including
imports; net of the ≈ 2.6 s import baseline per file: ≈ 33–34 s. The five frame checks
together: ≈ 15 s net, 2.04 GB peak each. The file times include elaboration of the whole
file, so "net" is an upper bound of the kernel time. `Main.lean` has no kernel check
(2.53 / 2.32 s, 1.38 GB).

Memory note: proving the 18 edge identities in a single declaration costs the same time but
5.07 GB peak RSS; one declaration per edge brings it to 1.65 GB. `CheckEdges.lean` keeps the
per-edge form.

## Reference semantics, fixed points, and why the enclosures are outward

Reference: `gpu_certified/phase1/verify_exact_cert.py` (frozen).

| Reference | What it does | Lean |
|---|---|---|
| 521–620 `verify_frame0_cartesian_krawczyk`, 473–518 `verify_krawczyk_linear_step` | **fixed point**: Krawczyk operator on the 17 × 17 system proves a unique solution of 17 edge equations in the box `Q_0*` (centre ± `10⁻³⁶`) | **not used as an argument.** Only the numbers `centre ± radius` are read (`Q0z10`, `D0c10`, `uHi10`). Existence is the RUR at the IVT root; all 18 edge equations are proved exactly |
| 612–618 | inactive pairs strictly in `(u, 1)` on `Q_0*` | `pairs10`, `d2Iv10` (same interval formulas), with `q0_inQ0box` |
| 868–869 | sign change of `P` on `z_bracket`; **Sturm** count `= 1` | `bracket_cert`; uniqueness from `P10' > 0` on `[7.71, 7.72]` (Taylor test), no Sturm chain |
| 872–876 | cutoff `L_n z_hi ≤ U²` and `(L_n + 1) z_lo > U²` | `cutoff10q`, `cutoff10` (first half only; the second half says that `L_n` is the largest such integer and is not needed for soundness) |
| 985 | `z_bracket = [1/u_hi, 1/u_lo]` | `uHi10_zCertLo : uHi10 * zCertLo = 1` (the only half that is needed) |
| 664–667 | `P`, `P'`, `P'² mod P`, `P'⁴ mod P` | `P10c`, `dP10c` (`dP10c_check`), `A2c10`, `A4c10` unreduced (`A2c10_check`, `A4c10_check`) |
| 669–677 | reference vertex 2, base vertex 0, reference edge `(0, 2)` a diameter, `y_sign = +1` | hard-wired in `SM10c_check`, `smIv10`, `q0Iv10` |
| 695–698 | `NY_base = 0`, `NY_ref = P'` | `ny10_base_ref` |
| 679–685 | tight bracket inside `z_bracket`, sign change | `tight_subset_cert`, `bracket_tight` |
| 700–702 | `S_num = z P'² − (NX_ref − NX_base)² mod P` | `SM10c = M10² · (z P'² − (NX_2 − NX_0)²)`, unreduced (`SM10c_check`) |
| 704–707 | `P'` sign-definite and `S_num > 0` on the tight bracket (interval Horner) | `enclosureCheck10`: `0 < dpIv10.lo`, `0 < smIv10.lo`; `A10_mem`, `Sm10_pos` |
| 709–715 | each edge: remainder mod `P` is zero | `edgeId10_t`: explicit quotient, coefficient equality; `S10_edge` |
| 717–720 | `y_ref ∈ sqrt_outward(S_num) / |P'|` (integer square roots, scale `2²⁴⁵`) | `sqrtIv10 = [sqrtLo10, sqrtHi10]` with `sqrtLo10² ≤ smIv10.lo`, `smIv10.hi ≤ sqrtHi10²` checked by multiplication (`QIv.mem_sqrt`); no square root is computed in the kernel |
| 722–725 | `cart_alg` | `cartIv10`, `cart_mem` |
| 726–740 | frame-0 coordinates of the RUR point inside `Q_0*` | `q0Iv10`, `enclosureCheck10`, `q0_inQ0box` |
| 741–742 | `1/z ∈ u_box` | not needed (see line 985) |
| 623–651 `propagate_frame_quadratic_from_frame0` | frame `f` boxes from `Q_0*` | `propIv`, `Qref10`, `Q10_eq_ref`; exact counterpart `propMap_frameMap`, `qs10_eq_prop` |
| 1116–1204 Lock 4 | `E_v + R_f · (∑ q_e w_e) / W < 1` for 32 directions per frame | `Frame31Z.check` (`Z10_f_check`), `Frame31Z.check_toFrame31`, as in M3a |

Where a fixed-point *argument* or a Krawczyk box appears in the reference, and what replaces
it:

1. *Existence of the configuration.* Reference: Krawczyk fixed point. Lean: `z10` exists by
   the intermediate value theorem; `S10` is defined by explicit formulas at `z10`; its 18
   active-edge equalities are polynomial identities at the root.
2. *Which solution.* Reference: the RUR point is inside the Krawczyk box, where the solution
   is unique, so the RUR point *is* the Krawczyk solution. Lean: never needs uniqueness in
   the box; it only proves the membership `q0_inQ0box`.
3. *Uniqueness of the root.* Reference: Sturm. Lean: strict monotonicity.

Where the reference uses fixed-point (scaled-integer) *numbers*, and what Lean does with them:

* `RatBox.sqrt_outward` (lines 176–185): integer square roots at scale `2²⁴⁵`, rounded down
  and up. Lean takes the two resulting rationals as witnesses `sqrtLo10`, `sqrtHi10` and
  checks `sqrtLo10² ≤ lo`, `hi ≤ sqrtHi10²` on its own interval for `S_M(z10)`; the witnesses
  are trusted for nothing.
* Krawczyk preconditioner `Y_int / Y_scale` (lines 473–518, 561): not read by Lean at all.
* Krawczyk box: centre (dyadic rationals, denominators up to `2¹⁷⁰`) ± radius `10⁻³⁶`: read as
  exact rational endpoints over the common denominator `D0c10`.
* Lock 4 weights `w / weight_scale` with `weight_scale = 10¹²` (lines 1135, 1158–1202): exact
  integers over `W`; `Frame31Z.check` clears the denominators `W`, `D`, `Rd` and compares
  integers, which is equivalent to the reference's rational inequality (`check_toFrame31`;
  the diff script compares both sides on all 160 directions).

No floating-point number and no rounding occurs in either verifier's accepted path; every
scaled integer above denotes an exact rational.

Why every enclosure is outward:

* All interval operations are on exact rationals (`QIv`), no rounding anywhere. Each
  operation has a soundness lemma (`QIv.mem_add/sub/neg/mul/sq/inv/div`, `mem_ivEval`,
  `mem_sqrt`, `propIv_mem`, `frameIv_mem`): real arguments in the argument intervals give a
  real result in the result interval. `mul` takes min/max of the four endpoint products;
  `inv`/`div` are used only with a kernel-checked positive lower end.
* The chain starts from `z10 ∈ [zTightLo, zTightHi]` (`z10_mem_tight`, from the definition of
  `z10`) and follows the reference's expression tree; widths: frame-0 coordinates
  `≤ 2.1 · 10⁻⁵⁹`, far inside the box radius `10⁻³⁶`.
* The Lean chain differs from the reference's in two places, both still enclosures of the
  same real numbers: it uses the integer polynomials `M10 · NX_i` and divides by
  `M10 · P10'`; and it encloses `S_M(z10)` through `M10² · P'(z10)² · z10 − (X_2 − X_0)²`
  (`Sm10_eq`) instead of evaluating the reduced polynomial `S_num`. The diff script re-runs
  the reference's own chain: both results lie in the Krawczyk box and intersect.
* Frames `f ≥ 1`: the exact `q*_f` is the division-free frame change of the exact `q*_0`
  (`qs10_eq_prop`, an algebraic identity that uses `‖S10 0 − S10 2‖² = z10`), and the box
  `Q_f` is the same expression in interval arithmetic on the Krawczyk box, so `q*_f ∈ Q_f`.

### Differential check (`n10_lock4_diff.py`, result PASS, 318 s)

Output file `gen_n10_12_13/results/n10_lock4_diff.json`.

* A1: the 18 quotient witnesses equal M0's file; all 18 identities hold in the Python
  transcription of `rurEdgeCheck`.
* A2: reference chain and Lean chain both inside the Krawczyk box, pairwise intersecting;
  max widths `1.44 · 10⁻⁵⁹` (reference) and `2.01 · 10⁻⁵⁹` (Lean).
* A3: `nx_polys[1][0] += 1` — reference: `Kronecker RUR edge (0, 1, 1) remainder nonzero mod
  P_n`; transcribed Lean identity of all 4 edges at vertex 1: rejected. The 2 Lean-checked
  identity tampers (edge `(0, 7)`: constant coefficient of the quotient `+ 1`; kind flipped
  from unit to diameter) are rejected by the transcription as well.
* B1: reference verdict on the untampered certificate: ACCEPT.
* B2: `Q_f` emitted into Lean = reference `Q_frames[f]`, all 10 vertices, all 5 frames,
  endpoint by endpoint (and = the verifier's `tilde_q` for the moving vertices).
* B3: `E_v`, `∑ q_e w_e`, `W · E_v` and the integer inequality of `Frame31Z.dirCheck` equal the
  reference values exactly on all 160 directions. Max of `E_v + R_f ∑ q_e w_e / W` per frame:
  `0.570738743487`, `0.595756039741`, `0.792003887282`, `0.438907399573`, `0.553741336682`
  (seal 009 `max_frame_lhs_hi = 0.792004`).
* B4: the 15 Lean-checked tampers (per frame: largest weight of row 0 → 0; `R_f` → `1/50`;
  `weight_scale` → `5 · 10¹¹`) are rejected by the reference and by the three transcribed
  Lean checks; a 23-case sweep per frame (accept/reject `11/12`, `12/11`, `11/12`, `15/8`,
  `13/10`) agrees case by case.

Lean side of the tampers (`Tamper.lean`, kernel): `Z10_f_tw/tR/tW.check = false` for
`f = 0, …, 4` (15), `edgeCheck10 rurEdge10_tQ = false`, `edgeCheck10 rurEdge10_tK = false`,
`¬ Bracket10 zTightHi (772 / 100)`.

## 4. The conditional theorem (`Main.lean`)

```lean
def Cover10 : Prop :=
  ∀ (s : ℝ) (X : Fin 10 → ℝ × ℝ), (U10 : ℝ) ^ 2 / z10 ≤ s → Admissible (k := 8) U10 s X →
    ∃ X', GridEquiv X X' ∧ Admissible (k := 8) U10 s X' ∧
      ∃ B : Fin 10 → IntBox, InBoxes B X' ∧ BoxClosed (k := 8) U10 z10 S10 B

theorem n10_global (hcover : Cover10) :
    minDiam 10 = Real.sqrt z10 ∧ IsMinimiser 10 (candidateSet S10) ∧
      (∀ A, IsMinimiser 10 A → Congruent A (candidateSet S10)) ∧ h 10 = 1

theorem n10_conditional (hcover : Cover10) :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1

theorem n10_conditional_existsUnique (hcover : Cover10) :
    (∃! z : ℝ, z ∈ Set.Icc (771 / 100 : ℝ) (772 / 100) ∧ P10 z = 0 ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1
```

`n10_conditional` has the shape of Decision 017 §1 (explicit `P10`, published rational
bracket, uniqueness of the root in the bracket as a separate conjunct).
`n10_conditional_existsUnique` is the `∃!` form of the task text; note that its uniqueness
part alone is weaker (it quantifies over `z` with all three properties), which is why the
first form is the primary one. Variants: `n10_conditional_of_bracket` (any `Bracket10`),
`n10_conditional_cert` (certificate `z_bracket`), `n10_conditional_seal` (seal 009
`z_lo, z_hi`), `n10_conditional_of_cover` (abstract cover of `global_soundness`).

Every hypothesis of `global_soundness_of_boxCover` other than the cover is discharged:
`U10_pos`, `z10_pos`, `S10_sep`, `S10_le_z10`, `S10_active`. The leaf rules that will produce
`BoxClosed` need `cutoff10` and `boxClosed_local_n10`, both proved.

`Cover10` mentions `z10` and `S10`, which are defined terms (`z10` through
`Classical.choose`); this is harmless for a hypothesis that M4 will discharge, but a final
Challenge statement should contain only `n10_conditional`'s conclusion.

## New core files — main statements

`LPoly.lean`: `eval₂ f p x` (Horner), `add`, `smul`, `neg`, `sub`, `mul`, `deriv`, `shift`,
`isZero`, `eqCheck`; `eval₂_add/smul/neg/sub/mul/shift`, `eval₂_eq_of_eqCheck`, `eval₂_comp`,
`eval₂_map`, `hasDerivAt_eval₂`, `absEval`, `abs_eval₂_le`, `posOnCheck`,
`pos_of_posOnCheck`, `eval₂_ratCast`, `pos_of_posOnCheck_int`.

`QIvArith.lean`: `QIv.ofRat/add/sub/neg/mul/sq/inv/div/subset/ivEval` and `QIv.mem_*`;
`propMap`, `frameMap`, `propIv`, `frameIv`, `propIv_mem`, `frameIv_mem`, `frameMap_anchor0`,
`frameMap_anchor1`, `distSq_frameMap`, `propMap_frameMap`.

`RUR.lean`: `rurPoint`, `distSq_rurPoint`, `rurEdgeCheck`, `rurEdgeCheck_sound`.

## `#print axioms`

Generated list of all 188 theorems (every `theorem` of `N10Cert/*.lean`, `LPoly.lean`,
`QIvArith.lean`, `RUR.lean`), one `#print axioms` each:

| Axiom set | Count |
|---|---|
| `[propext, Classical.choice, Quot.sound]` | 124 |
| `[propext]` | 57 |
| `[propext, Quot.sound]` | 5 |
| none | 2 |

Selected lines:

```
'N10Cert.n10_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.n10_conditional_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.n10_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.P10_existsUnique_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.S10_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.S10_le_z10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.S10_active' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.S10_unit_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.S10_diam_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.cutoff10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.qs10_inQBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.qs10_isFrameOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.boxClosed_local_n10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.rurEdges10_check' depends on axioms: [propext]
'N10Cert.enclosureCheck10_true' depends on axioms: [propext]
'N10Cert.Z10_0_check' depends on axioms: [propext]
'N10Cert.Z10_0_tw_rejected' depends on axioms: [propext]
```

A deliberately false `example : (1 : Nat) = 2 := by decide` in the same harness fails, so the
harness elaborates for real.

## What remains

* The covering hypothesis `Cover10` (M4: regenerated trees, VM soundness, V4 root cover);
  Challenge/Solution files for `n = 10`.
* Independent L3 audit of this milestone.
* `Frame31Z.setWeight` still lives in the core (audit 025 ADV-2), see above.
* `n = 13` can reuse `LPoly`, `QIvArith`, `RUR` and the structure of `N10Cert` (its reference
  mode `krawczyk_eisenstein_7x7_and_frame0_23x23` adds a second Krawczyk box, which, like the
  one here, would only be enclosure data). Not started.

## Risks and points an auditor should check

1. **Statement of `n10_conditional`.** `P10` must be the paper's polynomial (compare with the
   certificate's `coefficients_lo_to_hi`; `P10_eq_eval` ties the expression to `P10c`, and the
   generator copies `P10c` from the certificate), and `[7.71, 7.72]` the published bracket.
2. **`S10` is the certificate's configuration with the certificate's labels.** The Lean
   definition is self-contained (it does not depend on this claim), but the covering tree of
   M4 will rely on the labels: vertex `i` ↔ `nx_polys[i]`, and the per-vertex inclusion in the
   Krawczyk box (`q0_inQ0box`) is label-sensitive and kernel-checked.
3. **`M10`-scaling.** `nx10 i = M10 · NX_i` is produced by the generator; a wrong scaling would
   make the edge identities or the box inclusion fail, but an auditor may want to re-derive
   `M10 = 36372` from the certificate denominators.
4. **Hard-wired vertices 0 and 2** (reference edge = diameter edge 0 = anchors of frame 0) in
   `SM10c_check`, `smIv10`, `q0Iv10`, `enclosureCheck10`, `q0`. `Z10_anchors` and `S10_02` tie
   them to `diamEdges10`.
5. **Split numerals.** `bigZ hi lo = hi · 10⁷⁷ + lo` in `FrameData.lean`; `Q10_eq_ref` proves
   that the resulting boxes equal the interval expression on the Krawczyk box, so a wrong
   split cannot pass.
6. **`List.zip` truncation** in the Lemma 3.1 check: `Z10_wt_length` shows that every weight
   row has exactly 17 entries.
7. **Kernel work is rational arithmetic on large numbers** (enclosure chain: numerators and
   denominators up to ≈ 26 300 bits in `q0Iv10`). It took ≈ 3 s here; a kernel without fast
   big-integer arithmetic may be much slower.
8. **The diff script is slow** (318 s): every reference verdict re-runs the reference's
   Krawczyk step. It is not part of the build.
