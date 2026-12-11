# N13Cert — Milestone M5a report

Status: **[L-PROBE]** — compiled, axiom-checked and differentially tested by the author only;
not independently audited.

Scope: the new library `N13Cert` gives `n = 13` everything `N10Cert` gives `n = 10` except the
covering hypothesis: the target number `z13` (root of the explicit degree-18 polynomial `P13`,
unique in the published bracket `[9.93, 9.94]`), the exact candidate `S13` from the Kronecker
RUR witness, the 6 local frames, and the conditional theorem. No VM, tree-replay, root-cover
or covering-tree code.

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`. Branch `rathmango/m5a-n13`, base `6d1a834`
(`research/n10-12-13-lean4`). Machine: Apple M5 Pro (18 cores, 48 GB), macOS 26.6.

## Acceptance gates

**Build.** `lake build N101213Core N12Cert N10Cert N13Cert` from scratch (build outputs of the
four libraries deleted first): `Build completed successfully (5299 jobs).` — 66 modules
rebuilt, 0 warnings, 0 errors. 259.4 s wall, 342.6 s CPU (user), peak RSS 2.98 GB (largest
process, `/usr/bin/time -l`). The wall time was measured while the machine was heavily loaded
by unrelated jobs (load average 54–80 on 18 cores): in the same build the `n = 10` frame files
took 11–23 s each against 5–6 s in the M4a measurement. CPU time is the more reliable figure.

**Forbidden tokens.** `sorry`, `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`,
`partial`, `implemented_by`, `maxRecDepth`, `maxHeartbeats`, `admit`, `set_option` (word match
over all 66 Lean files of the four libraries): no hits. No docstring line begins with a
declaration keyword at column 0.

**Frozen paths.** `git diff 6d1a834` over `N11Gate2/`, `Erdos103/`, `paper_n11/`,
`paper_n10_12_13/`, `proofs/`, `research/seals/`, `gpu_certified/`, `Challenge.lean`,
`Solution.lean`, `comparator.json`, `gen_n10_12_13/{ISA.md,compile.py,emulate.py,sweeps.py}`:
empty. `N101213Core/`, `N12Cert/`, `N10Cert/` and the n = 10 / n = 12 generator scripts:
**no change at all** (also empty diff).

**Style.** Lean lines ≤ 103 characters, longest file 3601 lines (`FrameData.lean`,
generated), every file has a `module` header; Python lines ≤ 115 characters.

**Axioms.** `#print axioms` of all 161 theorems of `N13Cert`: 97 ×
`[propext, Classical.choice, Quot.sound]`, 63 × `[propext]`, 1 × no axioms. Nothing else.

**Conditional theorem.** `N13Cert.n13_conditional` (statement below), with the `∃!` form and
the certificate-bracket form.

**Kernel time.** 83 `decide +kernel` checks in `N13Cert`; total ≈ 153–162 s of CPU time net
of imports (table below). The 6 frame checks are ≈ 87 % of it.

**Cost of one polynomial identity** (measured first, as the task asks): one identity with
`deg Q = 51` and 174-bit quotient coefficients costs ≈ 0.5 s of kernel CPU time and 1.52 GB RSS
including imports — cheaper than at `n = 10` (≈ 0.8 s). No change of approach was needed.

**`lakefile.toml`.** One `[[lean_lib]] name = "N13Cert"` block appended at the end;
`defaultTargets` unchanged. This and the new files are the only changes of the branch.

Audit 026 ADV-4 (limits of the M4a core lemmas): none of the workarounds was needed at
`n = 13`. `P13'(z13) > 0` (so `QIv.inv`/`QIv.div` divide by an interval with positive lower
end), the certificate has `y_sign = +1`, and one centred Taylor test covers the whole
published bracket.

## File map

### `N13Cert/`

| File | Lines | Kind | Content |
|---|---|---|---|
| `Data.lean` | 1467 | generated | polynomials, brackets, RUR data, quotients, boxes |
| `Defs.lean` | 111 | hand | computable definitions: enclosure chain, boxes, checks |
| `Root.lean` | 226 | hand | explicit `P13`, `P13' > 0`, `z13`, uniqueness, brackets, cutoff |
| `CheckEdges.lean` | 117 | hand, kernel | auxiliary polynomial checks; 25 edge identities |
| `CheckEnclosure.lean` | 27 | hand, kernel | `enclosureCheck13`, `frame0Check13` |
| `Candidate.lean` | 300 | hand | `S13`, edge lengths, enclosures, all pairs, `hS1/hS2/hSact` |
| `FrameData.lean` | 3601 | generated | per frame: `Qz13_f`, `edges13_f`, `wt13_f`, `Z13_f` |
| `CheckF0.lean` … `CheckF5.lean` | 21 each | hand, kernel | `Z13_f.check = true` |
| `Frames.lean` | 229 | hand | `Z13`, `F13`, `qs13`, frame facts, `boxClosed_local_n13` |
| `Main.lean` | 104 | hand | `Cover13`, `n13_global`, `n13_conditional` and variants |
| `TamperData.lean` | 182 | generated | 18 frame tampers, 2 identity tampers |
| `Tamper.lean` | 68 | hand, kernel | 21 rejections |

`Data.lean` in detail: `P13c`, `dP13c`; `zCertLo/Hi`, `zTightLo/Hi`, `zSealLo/Hi`,
`zSeal30Lo/Hi`, `zSeal12Lo/Hi`; `M13`, `nx13c`, `ny13c`; `A2c13`, `A4c13`, `SM13c`;
`unitEdges13`, `diamEdges13`, `rurEdges13` (with quotients); `U13`, `L13`; `sqrtLo13`,
`sqrtHi13`; `CD13`, `C13z` (dyadic Cartesian boxes); `B77`, `bigL` (long integers as
base-`10⁷⁷` limbs); `D0c13`, `Q0z13` (the reference's frame-0 enclosure).

The hand-written files were derived from the audited `N10Cert` files by renaming
(`10 → 13`); the parts that differ in substance are listed in "Differences from `N10Cert`".

### `gen_n10_12_13/` (stdlib Python, run with `-B -I`; certificate and seal opened read-only)

| File | Lines | Content |
|---|---|---|
| `n13_model.py` | 321 | exact model from the certificate; uses the transcriptions of `n10_model.py` |
| `gen_n13_lean.py` | 391 | emits the three generated Lean files; `--check` compares byte for byte |
| `n13_lock4_diff.py` | 383 | differential check; writes `results/n13_lock4_diff.json` |

Reproducibility: `python3 -B -I gen_n10_12_13/gen_n13_lean.py --check` prints `OK` three times.

| Generated file | sha256 |
|---|---|
| `Data.lean` | `f054540268b30df26b92fb974fcf4ec3aa0272b893617d1680241a9679b7c160` |
| `FrameData.lean` | `1cc79f2f9ac9dbef5aa64086c6821a3f051fe4ddd603c3bfedc6bf3ae4da9169` |
| `TamperData.lean` | `85aabb46f2261ff3d32bab902498c26c9b62762d81ed23ab3e226900857f54fe` |

Inputs: certificate `proofs/n13_exact/n13_certificate.json.gz`, sha256
`f7f7a74890610092decab54ec89403ddc510c06bc26097456fb13985245e658c`; seal 009, sha256
`6e74fa77…68ddd`; reference `gpu_certified/phase1/verify_exact_cert.py`, sha256
`92517666…20c78a` (both unchanged since M4a). The generator does not use the certificate's
covering tree (`global_tree`).

`P13` in `Root.lean` is hand-written as an explicit expression; `P13_eq_eval` proves that it is
the evaluation of the generated coefficient list `P13c`, so a typo would not compile.

## 1. The target number (`Root.lean`)

```lean
noncomputable def P13 (z : ℝ) : ℝ :=
  z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
    + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
    + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
    - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439

theorem P13d_pos {z : ℝ} (h1 : 993 / 100 ≤ z) (h2 : z ≤ 994 / 100) : 0 < P13d z
theorem P13_strictMonoOn : StrictMonoOn P13 (Set.Icc (993 / 100 : ℝ) (994 / 100))
theorem exists_root_tight : ∃ z : ℝ, ((zTightLo : ℝ) ≤ z ∧ z ≤ (zTightHi : ℝ)) ∧ P13 z = 0
noncomputable def z13 : ℝ := Classical.choose exists_root_tight
theorem P13_existsUnique_root : ∃! z : ℝ, z ∈ Set.Icc (993 / 100 : ℝ) (994 / 100) ∧ P13 z = 0
theorem P13_existsUnique_root_of_bracket {lo hi : ℚ} (h : Bracket13 lo hi) :
    ∃! z : ℝ, z ∈ Set.Icc (lo : ℝ) (hi : ℝ) ∧ P13 z = 0
theorem z13_pos : 0 < z13
theorem cutoff13 : (L13 : ℝ) ≤ (U13 : ℝ) ^ 2 / z13   -- U13 = 9 · 2^25, L13 = 9184044689683951
```

Brackets. The published bracket is `[9.93, 9.94]` (seal 009 `constants.n13.z_bracket_lo/hi`,
the paper's `\PubConstZThirteenBracketLo/Hi`); the final statement uses it. `Bracket13 lo hi`
says `9.93 ≤ lo ≤ hi ≤ 9.94` and `P13 lo ≤ 0 ≤ P13 hi` (rational evaluation); it is proved by
kernel evaluation for the certificate `z_bracket` (width `2 · 10⁻³⁸`), the certificate
`z_tight_bracket` (width `9.7 · 10⁻⁶²`) and the seal 009 decimal brackets `z_lo/z_hi`,
`z_exact30_*`, `z_exact12_*`. `z13` lies in each of them and is the unique root there.

Method (identical to `n = 10`).
* Existence: `P13(zTightLo) ≤ 0 ≤ P13(zTightHi)` in `ℚ` and the intermediate value theorem.
* `P13' > 0` on the whole bracket: `LPoly.posOnCheck` with centre `c = 1987/200`, radius
  `r = 1/200`: with `e` the Taylor shift of `P13'` at `c` (exact rationals),
  `r · ∑_{k≥1} |e_k| r^(k-1) < e₀` (numerically `3.4 · 10¹⁴ < 1.72 · 10¹⁶`).
* Uniqueness: `strictMonoOn_of_deriv_pos`. No Sturm sequence, no irreducibility.

## 2. The candidate (`Candidate.lean`)

```lean
noncomputable def A13 : ℝ := P13d z13                       -- P13'(z13)
noncomputable def Sm13 : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) SM13c z13
noncomputable def X13 (i : Fin 13) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (nx13 i) z13
noncomputable def Y13 (i : Fin 13) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (ny13 i) z13
noncomputable def S13 (i : Fin 13) : ℝ × ℝ := rurPoint (M13 : ℝ) A13 Sm13 (X13 i) (Y13 i)

theorem S13_fst (i : Fin 13) : (S13 i).1 = X13 i / ((M13 : ℝ) * A13)
theorem S13_snd (i : Fin 13) :
    (S13 i).2 = Y13 i / ((M13 : ℝ) * A13) * (Real.sqrt Sm13 / |(M13 : ℝ) * A13|)
theorem Sm13_pos : 0 < Sm13
theorem S13_unit_edges : ∀ e ∈ unitEdges13, distSq (S13 e.1) (S13 e.2) = 1
theorem S13_diam_edges : ∀ e ∈ diamEdges13, distSq (S13 e.1) (S13 e.2) = z13
theorem S13_pair (i j : Fin 13) : i = j ∨ distSq (S13 i) (S13 j) = 1 ∨
    distSq (S13 i) (S13 j) = z13 ∨ (1 < distSq (S13 i) (S13 j) ∧ distSq (S13 i) (S13 j) < z13)
theorem S13_sep : ∀ i j : Fin 13, i ≠ j → 1 ≤ distSq (S13 i) (S13 j)
theorem S13_le_z13 : ∀ i j : Fin 13, distSq (S13 i) (S13 j) ≤ z13
theorem S13_active : ∀ i : Fin 13, ∃ j : Fin 13, j ≠ i ∧
    (distSq (S13 i) (S13 j) = 1 ∨ distSq (S13 i) (S13 j) = z13)
```

Relation to the certificate. `M13 = 1467570` is the lcm of the denominators of
`kronecker_rur_witness.nx_polys / ny_polys`; `nx13 i = M13 · NX_i`, `ny13 i = M13 · NY_i`
(integer polynomials, degree ≤ 17, coefficients ≤ 50 bits). The certificate has
`ref_vertex = 0`, `ref_edge = [0, 1, 1]` (a **unit** edge, base vertex 1), `y_sign = 1`, so
`S = P13'² − (NX_0 − NX_1)²` and `SM13c = M13² · S` (no factor `z`, unlike `n = 10`, whose
reference edge is a diameter). Then `x_i = NX_i(z13) / P13'(z13)`,
`y_i = NY_i(z13) / P13'(z13) · y_ref`, `y_ref = +√S(z13) / |P13'(z13)|`.
`ny13_base_ref` records the reference's side conditions `NY_1 = 0`, `NY_0 = P13'`; the base
vertex 1 is the origin (`NX_1 = NY_1 = 0`).

Active edges (19 unit, 6 diameter). For each edge `(i, j, diam)` with quotient witness `Q_e`
the kernel checks the identity in `ℤ[z]` (coefficient lists)

`A2c13 · (nx_i − nx_j)² + SM13c · (ny_i − ny_j)² = z^[diam] · A4c13 + Q_e · P13c`,

with `A2c13 = M13² P13'²`, `A4c13 = A2c13²`, `SM13c = A2c13 − (nx_0 − nx_1)²` (each also
checked against its definition). `rurEdgeCheck_sound` evaluates it at the root, and
`distSq_rurPoint` turns it into `distSq = 1` or `= z13`. No interval arithmetic enters the edge
equalities. The quotients are recomputed by exact division in `n13_model.py` and equal M0's
`results/rur_quotients_n13.json` (diff script, A1). Sizes: 22 quotients of degree 50 or 51
with coefficients ≤ 174 bits, and 3 zero quotients (edges `(0, 1)`, `(1, 2)`, `(1, 5)`, whose
identities hold in `ℤ[z]` without reduction); both sides have degree ≤ 68 and coefficients
≤ 200 bits.

Inactive pairs (53). `pairs13` (kernel) shows for every non-active pair
`1 < d²(C13box i, C13box j)` and `d²(…) < zTightLo` in exact interval arithmetic on the dyadic
boxes `C13box` of the exact candidate points (`C_mem : S13 i ∈ C13box i`); `zTightLo ≤ z13`
gives `1 < distSq (S13 i) (S13 j) < z13`. The intervals are `[1.14218…, 9.13876…]` at the
extremes (seal 009: `inactive_min_d2_lo = 1.1421876696`, `inactive_max_d2_hi = 9.1387656898`).
The reference makes the same test `1 < d² < z_lo` on its Eisenstein box (lines 1073–1078);
see "Differences from `N10Cert`".

## 3. The 6 local frames (`Frames.lean`)

```lean
def Z13 (f : Fin 6) : Frame31Z 13            -- generated Z13_0 … Z13_5
def F13 (f : Fin 6) : Frame31 13 := (Z13 f).toFrame31
noncomputable def qs13 (f : Fin 6) (m : Fin 13) : ℝ × ℝ :=
  frameMap (S13 (Z13 f).a) (S13 (Z13 f).b) z13 (S13 m)

theorem Z13_check : ∀ f : Fin 6, (Z13 f).check = true
theorem Z13_anchors : ∀ f : Fin 6, diamEdges13.getD f.val (0, 0) = ((Z13 f).a, (Z13 f).b)
theorem Z13_edges : ∀ f : Fin 6, (Z13 f).edges =
    (unitEdges13.map fun e => (⟨e.1, e.2, false⟩ : Edge 13)) ++
      ((diamEdges13.filter fun e => e ≠ ((Z13 f).a, (Z13 f).b)).map fun e => ⟨e.1, e.2, true⟩)
theorem Z13_params : ∀ f : Fin 6, (Z13 f).Rn = 1 ∧ (Z13 f).Rd = 400 ∧
    (Z13 f).W = 1000000000000 ∧ (Z13 f).D = (if f = 0 then D0c13 else D13) ∧
    (Z13 f).edges.length = 24
theorem F13_params (f : Fin 6) : (F13 f).R = 1 / 400 ∧ (F13 f).W = 1000000000000
theorem Z13_wt_length : ∀ f : Fin 6, ∀ m : Fin 13, m ≠ (Z13 f).a → m ≠ (Z13 f).b →
    ∀ ax sg : Bool, ((Z13 f).wt m ax sg).length = (Z13 f).edges.length
theorem Q13_eq_ref : ∀ f : Fin 6, ∀ m : Fin 13, (F13 f).Q m = Qref13 f m
theorem qs13_inQBox (f : Fin 6) (m : Fin 13) : InQBox ((F13 f).Q m) (qs13 f m)
theorem qs13_anchor0 (f : Fin 6) : qs13 f (F13 f).a = (0, 0)
theorem qs13_anchor1 (f : Fin 6) : qs13 f (F13 f).b = (1, 0)
theorem qs13_frame (f : Fin 6) (v w : Fin 13) :
    distSq (qs13 f v) (qs13 f w) = distSq (S13 v) (S13 w) / z13
theorem qs13_unit (f : Fin 6) : ∀ e ∈ (F13 f).edges, e.diam = false →
    distSq (qs13 f e.i) (qs13 f e.j) = 1 / z13
theorem qs13_diam (f : Fin 6) : ∀ e ∈ (F13 f).edges, e.diam = true →
    distSq (qs13 f e.i) (qs13 f e.j) = 1
theorem qs13_isFrameOf (f : Fin 6) : IsFrameOf (1 / z13) (qs13 f) (candidateSet S13)
theorem F13_check (f : Fin 6) : (F13 f).check = true
theorem lemma31_n13 (f : Fin 6) {q : Fin 13 → ℝ × ℝ} {u : ℝ} (ha …) (hb …) (hclose …)
    (hunit …) (hdiam …) (hu : 1 / z13 ≤ u) : q = qs13 f ∧ u = 1 / z13      -- Lemma 3.1(a)
theorem boxClosed_local_n13 (f : Fin 6) {B : Fin 13 → IntBox} {sx sy : Bool}
    {τ : Fin 13 → Fin 13} (hchk : localCheck (k := 11) (F13 f) U13 B sx sy τ = true) :
    BoxClosed (k := 11) U13 z13 S13 B
```

The anchors are the certificate's: `[[0,11],[1,11],[1,12],[2,12],[3,8],[4,7]]` (`Z13_anchors`
ties frame `f` to diameter edge `f`). `q*_f = qs13 f` is the *same labelled* `S13` in every
frame (`qs13_frame` holds for all pairs `v, w` with the identity labelling): the similarity
`p ↦ ((p − a)·(b − a), (p − a)×(b − a)) / z13` with `a = S13 a_f`, `b = S13 b_f`.

Enclosures `Q_f` — identical to the reference's `Q_frames[f]` (diff script, B2):
* `f = 0`: the reference's `Q_0^sym` (lines 1080–1095), which the reference computes in exact
  interval arithmetic from the Eisenstein 7×7 Krawczyk box (centre ± `10⁻³⁸`), the `√3`
  bracket and the certificate `z_bracket`. Widths `2.4 · 10⁻³⁸` to `7.4 · 10⁻³⁸`; anchors exact.
  The generator repeats that computation and emits the endpoints as integer numerators over
  their common denominator `D0c13` (1304 bits). Lean reads them as numbers; that the exact
  `q*_0` lies inside is proved by Lean's own enclosure chain (`q0_inQ0box`).
* `f ≥ 1`: `Qref13` = `propIv` of the frame-0 box (the reference's
  `propagate_frame_quadratic_from_frame0`), anchors exact; numerators over `D13 = D0c13²`
  (up to 785 digits, written `bigL [limbs]`). `Q13_eq_ref` checks in the kernel that the
  generated numerators denote exactly this box. Widths up to `3.5 · 10⁻³⁷`.

Frame type and parameters: `Frame31Z` (integer form) with the certificate anchors, the
reference's edge order (19 unit edges, then the 5 other diameter edges), `R_f = 1/400`,
`W = 10¹²` and the certificate weights (44 direction rows × 24 edges per frame).

### Kernel cost (`/usr/bin/time -l lake env lean <file>`)

Three runs for the frame files, two for the others. All runs were made under the same heavy
unrelated load, so wall times are inflated; "net CPU" is CPU (user) time minus the 1.03 s of a
file that only imports.

| File | Checks | Wall s | CPU (user) s | RSS GB | Net CPU s |
|---|---|---|---|---|---|
| import only | 0 | 3.40 / 3.60 | 1.03 / 1.04 | 1.36 | — |
| `Root.lean` | 11 | 4.22 / 3.81 | 1.96 / 1.82 | 1.45 | 0.8–0.9 |
| `CheckEdges.lean` | 31 | 18.40 / 15.48 | 12.47 / 11.98 | 1.61 | 11.0–11.4 |
| `CheckEnclosure.lean` | 2 | 6.71 / 4.55 | 3.08 / 2.89 | 1.59 | 1.9–2.1 |
| `Candidate.lean` | 4 | 4.97 / 4.71 | 2.19 / 2.18 | 1.55 | 1.2 |
| `CheckF0.lean` | 1 | 38.36 / 40.23 / 41.72 | 23.64 / 23.53 / 22.44 | 3.08 | 21.4–22.6 |
| `CheckF1.lean` | 1 | 32.17 / 38.53 / 38.26 | 21.56 / 21.97 / 20.52 | 3.08 | 19.5–20.9 |
| `CheckF2.lean` | 1 | 46.17 / 45.96 / 39.31 | 26.09 / 24.79 / 24.09 | 3.08 | 23.1–25.1 |
| `CheckF3.lean` | 1 | 45.86 / 44.89 / 40.03 | 25.44 / 24.95 / 24.21 | 3.10 | 23.2–24.4 |
| `CheckF4.lean` | 1 | 56.73 / 51.32 / 54.94 | 30.71 / 29.63 / 29.64 | 3.10 | 28.6–29.7 |
| `CheckF5.lean` | 1 | 36.48 / 34.21 / 34.64 | 19.55 / 19.03 / 18.58 | 3.10 | 17.6–18.5 |
| `Frames.lean` | 8 | 6.55 / 6.43 | 3.13 / 3.12 | 1.64 | 2.1 |
| `Main.lean` | 0 | 3.44 / 3.29 | 1.08 / 1.08 | 1.38 | — |
| `Tamper.lean` | 21 | 6.46 / 6.45 | 4.04 / 4.09 | 1.49 | 3.0–3.1 |

Totals (net CPU): the six frame checks 133–141 s; everything else 20–21 s (of which the 25 edge
identities and 6 auxiliary polynomial checks ≈ 11 s, the two enclosure checks ≈ 2 s, the 21
tamper rejections ≈ 3 s); all 83 checks 153–162 s.

Two earlier runs made before the load started (wall ≈ CPU): `CheckF0.lean` 21.72 s wall,
19.74 s CPU; `CheckF1.lean` 22.16 s wall, 18.25 s CPU; `CheckEdges.lean` 15.10 s wall, 12.00 s
CPU. So on an idle machine a frame check takes ≈ 17–25 s of wall time.

`FrameData.lean` itself (3601 lines of numerals, no kernel check) elaborates in 3.8 s CPU,
1.51 GB.

Memory note: as at `n = 10`, the edge identities are one declaration per edge; the peak of
`CheckEdges.lean` is 1.61 GB.

## Differences from `N10Cert`

1. **Reference edge.** Unit edge `(0, 1)` instead of a diameter edge: `SM13c` has no factor
   `z` (`SM13c_check`, `Sm13_eq`, `smIv13`); reference vertex 0, base vertex 1.
2. **Frame-0 enclosure.** At `n = 10` the reference's frame-0 box is a Krawczyk box
   "centre ± radius". At `n = 13` it is `Q_0^sym`, derived from the Eisenstein box (above).
   In both cases Lean only reads rational endpoints.
3. **Dyadic Cartesian boxes** (new, `C13z`, `C13box`). The interval enclosure `cartIv13 i` of
   `S13 i` on the tight bracket has endpoints of ≈ 7100 bits. The generator rounds each
   outward to the grid `2⁻²⁰⁰`; the kernel checks `cartIv13 i ⊆ C13box i` once per vertex
   (`enclosureCheck13`), and the frame-0 inclusion (`frame0Check13`) and the pair test
   (`pairs13`) then work on 200-bit numbers. Widths: `cartIv13` ≤ `1.52 · 10⁻⁵⁹`, `C13box`
   ≤ `1.62 · 10⁻⁵⁹`, frame-0 intervals ≤ `1.61 · 10⁻⁵⁹`; the smallest margin to the boundary
   of `Q_0^sym` is `1.19 · 10⁻³⁸`.
4. **Inactive pairs** are tested on the dyadic boxes of the exact candidate itself
   (`d2Iv13`, `1 < d² < zTightLo`), not on a frame-0 box scaled by `u` as at `n = 10`. This
   needs no Krawczyk data at all.
5. **Long integers**: `bigL [l₀, …, l_r]` (base `10⁷⁷`, any number of limbs) instead of the
   two-limb `bigZ`; `D0c13` is `(bigL […]).toNat`.
6. **Sizes**: 13 vertices, 25 edges, 6 frames, `k = 11`, `U13 = 9 · 2²⁵`.

Not read by Lean or by the generator: the 7×7 Krawczyk preconditioner and equations, the whole
23×23 frame-0 Krawczyk block (`core_algebra.frame0_krawczyk`), `rabin_prime`.

## Reference semantics, fixed points, and why the enclosures are outward

Reference: `gpu_certified/phase1/verify_exact_cert.py` (frozen). Lines of the `n = 13` path:

| Lines | Reference | Lean |
|---|---|---|
| 854–859 | degree 18, Rabin irreducibility mod 23 | not needed |
| 868 | sign change of `P` on `z_bracket` | `bracket_cert` |
| 869 | **Sturm** count `= 1` | `P13' > 0` on `[9.93, 9.94]` (Taylor test) |
| 871–877 | cutoff `L z_hi ≤ U²`, `(L+1) z_lo > U²` | `cutoff13q`, `cutoff13` (first half) |
| 880–887, 997 | `√3` bracket | data inside `Q0z13` only |
| 998–1026 | parse the Eisenstein block | forms, centre, radius: data inside `Q0z13` |
| 1027–1028 | `X_box`; `z_bracket = X_box[6]` | asserted by the generator |
| 1030–1047 | Eisenstein coordinates `eis_iv` | data inside `Q0z13` |
| 1049–1065 | **7×7 Krawczyk step** (fixed point) | not used |
| 1066 | all edges in the span of 7 equations | not used: 25 identities proved directly |
| 1068–1072 | Cartesian boxes `cart13` | data inside `Q0z13` |
| 1073–1078 | inactive pairs `1 < d² < z_lo` | `pairs13` on `C13box` (exact RUR point) |
| 1080–1095 | `Q_0^sym` | `Q0z13`, `Q0box13` (enclosure data) |
| 1096 | `U_sym = 1 / z_box` | not needed |
| 1098–1107 | **23×23 Krawczyk** and containment | not used, not read |
| 1109–1111 | RUR witness, target `Q_0^sym` | rows below |
| 1113–1114 | frame propagation | `propIv`, `Qref13`, `Q13_eq_ref` |
| 1116–1204 | Lock 4 | `Frame31Z.check` (`Z13_f_check`) |

Inside `verify_kronecker_rur_witness` (lines 654–742), as at `n = 10`:

| Lines | Reference | Lean |
|---|---|---|
| 664–667 | `P`, `P'`, `P'² mod P`, `P'⁴ mod P` | `P13c`, `dP13c_check`, `A2c13_check`, `A4c13_check` |
| 669–677 | ref vertex 0, base 1, unit ref edge, `y_sign` | hard-wired in `SM13c_check`, `smIv13` |
| 679–685 | tight bracket inside `z_bracket`, sign change | `tight_subset_cert`, `bracket_tight` |
| 695–698 | `NY_base = 0`, `NY_ref = P'` | `ny13_base_ref` |
| 700–702 | `S_num = P'² − (NX_0 − NX_1)² mod P` | `SM13c` (unreduced, times `M13²`), `SM13c_check` |
| 704–707 | `P'` sign-definite, `S_num > 0` | `enclosureCheck13`; `A13_mem`, `Sm13_pos` |
| 709–715 | each edge: remainder mod `P` is zero | `edgeId13_t` (explicit quotient); `S13_edge` |
| 717–720 | `y_ref ∈ sqrt_outward(S_num) / abs(P')` | `sqrtIv13`, `QIv.mem_sqrt` (witnesses checked) |
| 722–725 | `cart_alg` | `cartIv13`, `cart_mem`, `C_mem` |
| 726–740 | frame-0 point inside the target box | `q0Iv13`, `frame0Check13`, `q0_inQ0box` |
| 741–742 | `1/z ∈ u_target` | not needed |

Where a fixed-point *argument* appears in the reference, and what replaces it:

1. *Existence of the configuration.* Reference: the 7×7 Krawczyk fixed point (and the 23×23
   one). Lean: `z13` exists by the intermediate value theorem; `S13` is defined by explicit
   formulas at `z13`; its 25 active-edge equalities are polynomial identities at the root.
2. *Which solution.* Reference: the RUR point lies in `Q_0^sym`, which lies in the 23×23 box
   where the solution is unique. Lean never needs uniqueness in a box; it only proves the
   membership `q0_inQ0box`.
3. *Uniqueness of the root.* Reference: Sturm. Lean: strict monotonicity.
4. *All 25 edges from 7 equations.* Reference: exact reduction to the Eisenstein span. Lean:
   not used.

Where the reference uses fixed-point (scaled-integer) *numbers*, and what Lean does with them:

* `RatBox.sqrt_outward` (lines 176–185, scale `2²⁴⁵`): Lean takes the two rationals as
  witnesses `sqrtLo13`, `sqrtHi13` and checks `sqrtLo13² ≤ lo`, `hi ≤ sqrtHi13²` on its own
  interval for `S_M(z13)`; the witnesses are trusted for nothing.
* Krawczyk preconditioners `Y_int / Y_scale` (7×7 and 23×23): not read.
* Eisenstein box: centre (dyadic rationals, denominators `2¹⁷⁹` or `2¹⁸⁰`) ± radius `10⁻³⁸`, and
  the `√3` bracket: enter only through the generated endpoints of `Q_0^sym`.
* Lock 4 weights `w / weight_scale` with `weight_scale = 10¹²`: exact integers over `W`;
  `Frame31Z.check` clears the denominators `W`, `D`, `Rd` and compares integers, which is
  equivalent to the reference's rational inequality (`check_toFrame31`; the diff script
  compares both sides on all 264 directions).
* The dyadic boxes `C13z / 2²⁰⁰` are Lean-side data, checked by the kernel to contain Lean's
  own interval enclosure.

No floating-point number and no rounding occurs in either verifier's accepted path; every
scaled integer above denotes an exact rational.

Why every enclosure is outward:

* All interval operations are on exact rationals (`QIv`); each has a soundness lemma
  (`QIv.mem_add/sub/neg/mul/sq/inv/div`, `mem_ivEval`, `mem_sqrt`, `mem_of_subset`,
  `propIv_mem`, `frameIv_mem`). `inv`/`div` are used only with a kernel-checked positive
  lower end (`P13'(z13) > 0`, `z13 > 0`).
* The chain starts from `z13 ∈ [zTightLo, zTightHi]` (`z13_mem_tight`, from the definition of
  `z13`) and follows the reference's expression tree up to the Cartesian point; the dyadic
  rounding is an inclusion checked by the kernel; the frame change is `frameIv` on the dyadic
  boxes.
* The Lean chain differs from the reference's own RUR chain in three places, all still
  enclosures of the same real numbers: integer polynomials `M13 · NX_i` divided by
  `M13 · P13'`; `S_M(z13)` enclosed through `M13² P'(z13)² − (X_0 − X_1)²` (`Sm13_eq`) instead
  of the reduced `S_num`; and the dyadic rounding before the frame change. The diff script
  re-runs the reference's own chain: both results lie in `Q_0^sym` and intersect.
* Frames `f ≥ 1`: the exact `q*_f` is the division-free frame change of the exact `q*_0`
  (`qs13_eq_prop`, which uses `‖S13 0 − S13 11‖² = z13`), and the box `Q_f` is the same
  expression in interval arithmetic on `Q_0^sym`, so `q*_f ∈ Q_f`.

### Differential check (`n13_lock4_diff.py`, result PASS, 390 s)

Output file `gen_n10_12_13/results/n13_lock4_diff.json`.

* A1: the 25 quotient witnesses equal M0's file; all 25 identities hold in the Python
  transcription of `rurEdgeCheck`.
* A2: the reference's RUR chain and the Lean chain both lie inside `Q_0^sym` and intersect
  pairwise; max widths `1.13 · 10⁻⁵⁹` (reference) and `1.61 · 10⁻⁵⁹` (Lean).
* A3: `nx_polys[2][0] += 1` — reference: `Kronecker RUR edge (1, 2, 1) remainder nonzero mod
  P_n`; transcribed Lean identity of all 3 edges at vertex 2: rejected. The 2 Lean-checked
  identity tampers (edge `(0, 4)`: constant coefficient of the quotient `+ 1`; kind flipped
  from unit to diameter) are rejected by the transcription as well.
* A4: for each of the 53 inactive pairs the reference's test on its Eisenstein box and the
  Lean test on the dyadic boxes both pass, and the two squared-distance intervals intersect
  (so the labelled RUR point and the labelled Eisenstein configuration agree pair by pair).
* B1: reference verdict on the untampered certificate: ACCEPT.
* B2: `Q_f` emitted into Lean = reference `Q_frames[f]` for all 13 vertices and all 6 frames,
  endpoint by endpoint (reference lines 1027–1095 re-run with the reference's own `RatBox`,
  `propagate_frame_quadratic_from_frame0` called directly), and = the verifier's own output
  `tilde_q` for the 11 moving vertices of every frame.
* B3: `E_v`, `∑ q_e w_e`, `W · E_v` and the integer inequality of `Frame31Z.dirCheck` equal the
  reference values exactly on all 264 directions. Max of `E_v + R_f ∑ q_e w_e / W` per frame:
  `0.563218863537`, `0.683900962423`, `0.683900962423`, `0.563218863537`, `0.777029986604`,
  `0.777029986604` (seal 009: `0.563219`, `0.683901`, `0.683901`, `0.563219`, `0.777030`,
  `0.777030`).
* B4: the 18 Lean-checked tampers (per frame: largest weight of row 0 → 0; `R_f` → `1/50`;
  `weight_scale` → `5 · 10¹¹`) are rejected by the reference and by the three transcribed
  Lean checks; a 23-case sweep per frame (accept/reject `14/9`, `11/12`, `13/10`, `14/9`,
  `12/11`, `10/13`) agrees case by case.

Lean side of the tampers (`Tamper.lean`, kernel): `Z13_f_tw/tR/tW.check = false` for
`f = 0, …, 5` (18), `edgeCheck13 rurEdge13_tQ = false`, `edgeCheck13 rurEdge13_tK = false`,
`¬ Bracket13 zTightHi (994 / 100)`.

## 4. The conditional theorem (`Main.lean`)

```lean
def Cover13 : Prop :=
  ∀ (s : ℝ) (X : Fin 13 → ℝ × ℝ), (U13 : ℝ) ^ 2 / z13 ≤ s → Admissible (k := 11) U13 s X →
    ∃ X', GridEquiv X X' ∧ Admissible (k := 11) U13 s X' ∧
      ∃ B : Fin 13 → IntBox, InBoxes B X' ∧ BoxClosed (k := 11) U13 z13 S13 B

theorem n13_global (hcover : Cover13) :
    minDiam 13 = Real.sqrt z13 ∧ IsMinimiser 13 (candidateSet S13) ∧
      (∀ A, IsMinimiser 13 A → Congruent A (candidateSet S13)) ∧ h 13 = 1

theorem n13_conditional (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1

theorem n13_conditional_existsUnique (hcover : Cover13) :
    (∃! z : ℝ, z ∈ Set.Icc (993 / 100 : ℝ) (994 / 100) ∧ P13 z = 0 ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1

theorem n13_conditional_cert (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ (zCertLo : ℝ) ≤ z ∧ z ≤ (zCertHi : ℝ) ∧
      (∀ w : ℝ, (zCertLo : ℝ) ≤ w → w ≤ (zCertHi : ℝ) → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1
```

`n13_conditional` has the shape of Decision 017 §1 (explicit `P13`, published rational
bracket, uniqueness of the root in the bracket as a separate conjunct).
`n13_conditional_existsUnique` is the `∃!` form; its uniqueness part alone is weaker (it
quantifies over `z` with all three properties), which is why the first form is the primary
one. Other variants: `n13_conditional_of_bracket` (any `Bracket13`), `n13_conditional_seal`
(seal 009 `z_lo, z_hi`), `n13_conditional_of_cover` (abstract cover of `global_soundness`).

Every hypothesis of `global_soundness_of_boxCover` other than the cover is discharged:
`U13_pos`, `z13_pos`, `S13_sep`, `S13_le_z13`, `S13_active`. The leaf rules that will produce
`BoxClosed` need `cutoff13` and `boxClosed_local_n13`, both proved.

`Cover13` mentions `z13` and `S13`, which are defined terms (`z13` through
`Classical.choose`); this is harmless for a hypothesis that a later milestone discharges, but
a final Challenge statement should contain only the conclusion of `n13_conditional`.

## `#print axioms`

Generated list of all 161 theorems (every `theorem` of `N13Cert/*.lean`), one `#print axioms`
each, run with `lake env lean` on a file that imports `N13Cert`:

| Axiom set | Count |
|---|---|
| `[propext, Classical.choice, Quot.sound]` | 97 |
| `[propext]` | 63 |
| none | 1 |

Selected output, verbatim (Lean wraps long lines):

```
'N13Cert.n13_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.n13_conditional_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.n13_conditional_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.n13_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.P13_existsUnique_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.S13_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.S13_le_z13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.S13_active' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.S13_unit_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.S13_diam_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.cutoff13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.qs13_inQBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.qs13_isFrameOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.boxClosed_local_n13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.rurEdges13_check' depends on axioms: [propext]
'N13Cert.enclosureCheck13_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.frame0Check13_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.pairs13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.Z13_0_check' depends on axioms: [propext]
'N13Cert.Z13_0_tw_rejected' depends on axioms: [propext]
'N13Cert.mem_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A deliberately false `example : (1 : Nat) = 2 := by decide` in the same file fails, so the
file elaborates for real. The three core files used here (`LPoly`, `QIvArith`, `RUR`) are
unchanged since their M4a axiom sweep.

## What remains

* The covering hypothesis `Cover13` (regenerated trees, VM soundness, V4 root cover); the
  Challenge/Solution files for `n = 13`.
* Independent L3 audit of this milestone.
* `cutoff13` proves `L13 ≤ U13² / z13` only; the maximality half of the reference's Lock 1
  test (`(L + 1) z_lo > U²`) is not needed for soundness and is not proved.

## Risks and points an auditor should check

1. **Statement of `n13_conditional`.** `P13` must be the paper's polynomial (compare with the
   certificate's `coefficients_lo_to_hi`; `P13_eq_eval` ties the expression to `P13c`, and the
   generator copies `P13c` from the certificate), and `[9.93, 9.94]` the published bracket.
2. **`S13` is the certificate's configuration with the certificate's labels.** The Lean
   definition is self-contained, but a covering tree will rely on the labels: vertex `i` ↔
   `nx_polys[i]`. The per-vertex inclusion in `Q_0^sym` (`q0_inQ0box`) is label-sensitive and
   kernel-checked; diff check A4 compares all 53 inactive pair distances with the Eisenstein
   configuration.
3. **`Q0z13` is generator output, not certificate text.** The generator recomputes the
   reference's `Q_0^sym`; soundness does not depend on it being right (any box that passes
   `frame0Check13` and the Lemma 3.1 check is fine), but the claim "identical to the
   reference" rests on diff check B2.
4. **Hard-wired vertices**: 0 and 1 (reference edge) in `SM13c_check`, `smIv13`, `Sm13_eq`;
   0 and 11 (anchors of frame 0) in `q0Iv13`, `frame0Check13`, `q0`. `Z13_anchors` and
   `S13_0_11` tie the latter to `diamEdges13`.
5. **Limb numerals.** `bigL` in `Data.lean`; `Q13_eq_ref` proves that the decoded boxes of
   frames 1–5 equal the interval expression on the frame-0 box, so a wrong split there cannot
   pass; a wrong split in `Q0z13` or `D0c13z` would change the frame-0 box itself (then see
   point 3).
6. **`List.zip` truncation** in the Lemma 3.1 check: `Z13_wt_length` shows that every weight
   row has exactly 24 entries.
7. **Frame checks are the expensive part**: 18–30 s of kernel CPU and 3.1 GB each, against
   ≈ 3 s and 2.0 GB at `n = 10`. Unsplit numerals give the same time (tested), so the cost is
   the size of the check (44 directions × 22 columns × 24 edges), not the long integers.
   `lake build` runs the six files in parallel (≈ 18 GB together).
8. **The diff script takes 390 s**: ≈ 160 runs of the reference at ≈ 2.5 s each. It is not
   part of the build.
9. **Port by renaming.** `Root.lean`, `Frames.lean`, `Main.lean`, `Tamper.lean` and most of
   `Candidate.lean` are the `N10Cert` files with `10 → 13` and the constants changed. Leftover
   `n = 10` constants in comments were searched for; statements cannot keep one unnoticed
   only where the kernel checks them (anchors, edge counts, `R_f`, `W`, brackets all are).
