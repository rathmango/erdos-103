<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of M4a (N10Cert + N101213Core LPoly/QIvArith/RUR) at research commits 8c8989e..6d1a834 (worker commits e5cfc43..84503bd). Auditor scratch sources are in 026-l3-scratch/. -->

# L3 audit report: milestone M4a (`N10Cert` + `N101213Core/{LPoly,QIvArith,RUR}`), round 1

Auditor: independent L3 verifier (Claude Opus 5.5, effort xhigh). Date: 2026-12-11.
Scope: only the packet `<l3-packet>`. No other path and no web was used. No packet
file was modified. I created only `.lake/build` (the build) and `l3_scratch/` (my scripts and logs),
plus this report.

L3_VERDICT: PASS

**Blockers: 0.** Advisories: 8 (documentation and future-use notes; none affects soundness or the gates).

---

## Summary

All five passes succeed.

| Pass | Result |
|---|---|
| 1. Mechanical | Clean build of `N101213Core N12Cert N10Cert`: success, 0 warnings. Forbidden-token grep: empty. Environment-wide axiom sweep: 0 non-standard axioms. Lean lines ≤ 103 characters; files ≤ 1142 lines. `Erdos103/` untouched. Pre-existing files changed only in docstrings, imports and the lakefile |
| 2. Data fidelity | My own decoder: 83/83 checks OK. Generator output byte-identical (3 files). Reference verifier accepts Lock 1/3/4. The author's diff script reruns to PASS with byte-identical JSON |
| 3. Mathematical fidelity | Root isolation is IVT plus strict monotonicity; the Krawczyk box is never used as an existence argument. RUR algebra checked. `S10` equals the paper's table (labels, orientation, contact graph). Frames use the same labelled `S10`, and `q*_f ∈ Q_f` is proved. Statement shape is correct. `Cover10` is neither vacuous nor impossible (Lean lemma plus an argument) |
| 4. New core helpers | Sound and generic. Reusable for n = 13 with trivial sign normalizations (ADV-4) |
| 5. Adversarial | 27 kernel-rejected tampers and 5 accepted controls in `l3_scratch/Adversarial.lean`, plus 2 statement-level tampers that fail to compile. Harness sanity checks behave as expected |

---

## BLOCKERS

None.

---

## ADVISORIES

- **ADV-1 (README, wrong axiom line).** In `N10Cert/README_M4a.md`, section "`#print axioms`", the selected
  line `'N10Cert.enclosureCheck10_true' depends on axioms: [propext]` is wrong. The actual set is
  `[propext, Classical.choice, Quot.sound]`, checked both in a file importing only `N10Cert.CheckEnclosure`
  and in the full sweep. `Classical.choice` enters through the computable definitions (`QIv.mul`/`qmin`
  already carry it, via the `≤`-decidability instance on `ℚ` that Mathlib's order structure supplies).
  The set is still within the allowed three, and kernel evaluation is unaffected.
  The README's histogram (124/57/5/2 over 188 declared theorems) is correct: I reproduced it exactly.
  Fix: correct that one line.
- **ADV-2 (README line length).** `N10Cert/README_M4a.md` has 24 markdown-table lines over 120 characters
  (max 410). All Lean files (max 103) and Python files (max 115) meet the gate. The audited
  `N12Cert/README_M3a.md` (max 278) and `N101213Core/README_M2.md` (max 168) do the same, so this is an
  established convention. If the gate is meant to cover markdown too, wrap the tables.
- **ADV-3 (README build figures).** The README reports 48 modules and 105 s. My from-scratch run built
  50 modules (it also built `Erdos103.Defs` and `Erdos103.Minimiser`, because the packet ships no
  `Erdos103` build) in 186.8 s wall. Peak RSS was identical (2.47 GB). The difference is machine and
  setup, not a defect.
- **ADV-4 (genericity for n = 13; not needed for M4a).** Three limitations, each with a workaround:
  - `QIv.inv`/`QIv.div` are proved only for a divisor with positive lower end. The reference also allows
    `hi < 0`.
  - `LPoly.posOnCheck` proves only positivity on one centred interval: there is no negativity variant
    and no subdivision.
  - `rurPoint` has no `y_sign` parameter.

  Workarounds:
  - If `P'(z13) < 0`, replace `(nx, ny, A)` by `(−nx, −ny, −A)`. Both coordinates of `rurPoint` are
    invariant under this, and `rurEdgeCheck` is unchanged because it uses `dx²` and `dy²`.
  - Use `posOnCheck` on `LPoly.neg p` for negativity.
  - Encode `y_sign = −1` by negating `ny`.
  - If a published bracket is too wide for one Taylor test, add a small "union of sub-intervals" lemma.

  Everything else is size-generic: list polynomials over any `CommRing`, arbitrary degree, unbounded
  integers. Kernel cost at degree 18 with ~200-bit coefficients will be at most that of the degree-22
  identities here (about 0.8 s each).
- **ADV-5 (inactive-pair enclosure).** `S10_pair`/`pairs10` classify inactive pairs on the certificate's
  Krawczyk boxes (`d2Iv10` on `Q0box10`), not on the tighter RUR enclosure itself. This is sound because
  `q0_inQ0box` is proved from the tight-bracket chain, and it is exactly the reference's test (lines
  612–618). The spec's "via rational enclosures on the tight bracket" is therefore met indirectly.
  No change needed.
- **ADV-6 (unused documentation lemma).** `ny10_base_ref` (`NY_0 = 0`, `NY_2 = P10'`) is proved but used
  by nothing. Soundness does not need it, because every edge identity, including the reference edge
  `(0, 2)`, is checked directly. It is harmless; it could be cited in `Candidate.lean`'s docstring as
  "documentation only".
- **ADV-7 (statement hygiene, already noted by the author).** `Cover10` mentions `z10` (a
  `Classical.choose`) and `S10`. This is fine for a hypothesis. A future Challenge file should state only
  `n10_conditional`'s conclusion. `n10_conditional_existsUnique` has a weaker uniqueness clause than
  `n10_conditional` (the author documents this), and the primary theorem has the right shape.
- **ADV-8 (carried over).** `Frame31Z.setWeight` is still in the core (audit 025 ADV-2). Moving it is out
  of M4a's additive-only scope.

---

## Pass 1: mechanical

### Build (from scratch)

The packet had no `.lake/build` before the run (only `.lake/packages` with prebuilt Mathlib), so every
module of the three libraries, and their `Erdos103` dependencies, was built.

```
cd <l3-packet>
/usr/bin/time -l lake build N101213Core N12Cert N10Cert      # log: l3_scratch/build.log
Build completed successfully (5262 jobs).
      186.84 real       145.25 user        37.59 sys
          2472361984  maximum resident set size              # 2.47 GB (largest child process)
EXIT=0
```

- 50 modules built: 16 of `N101213Core` (15 files plus the root module, incl. LPoly, QIvArith, RUR),
  15 of `N12Cert`, 17 of `N10Cert`, plus `Erdos103.Defs` and `Erdos103.Minimiser`.
- Warnings: `grep -c "⚠\|warning" l3_scratch/build.log` → `0`.

### Forbidden tokens

```
grep -rnwE "sorry|native_decide|ofReduceBool|axiom|opaque|unsafe|partial|implemented_by|set_option|admit|\
maxHeartbeats|maxRecDepth|extern|macro|elab|syntax" N101213Core N12Cert N10Cert N101213Core.lean \
N12Cert.lean N10Cert.lean --include='*.lean'                  → no output (exit 1)
```

- A broader substring scan of the new files (`native`, `ofReduce`, `#eval`, `run_cmd`, `@[extern`, …)
  found only the English word "Kernel" in a docstring.
- No docstring line in the changed files begins with a declaration keyword at column 0 (0 hits).

### Axioms: environment-wide sweep with `Lean.collectAxioms`

`l3_scratch/Axioms.lean` iterates over `env.constants` and selects every constant whose module is
`N10Cert*` or one of `N101213Core.{LPoly,QIvArith,RUR}`. This includes auxiliary, equation and match
constants, which a grep-generated list would miss.

```
lake env lean l3_scratch/Axioms.lean
constants in scope: theorems 341, definitions 164, other 0
axiom set #[propext, Classical.choice, Quot.sound]: 219 constants
axiom set #[]: 81 constants
axiom set #[propext, Quot.sound]: 7 constants
axiom set #[propext]: 198 constants
constants with a non-standard axiom: 0 []
'N10Cert.z10_root' depends on axioms: [propext, Classical.choice, Quot.sound]   (bodies visible)
'N10Cert.n10_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
… (all variants, n10_global, boxClosed_local_n10, pairs10: same set; rurEdges10_check, Z10_0_check: [propext])
planted: [l3PlantedAxiom]                                                        (harness detects a planted axiom)
```

- The same sweep over all of `Erdos103*`, `N101213Core*`, `N12Cert*` and `N10Cert*`
  (`l3_scratch/AxiomsAll.lean`): 1354 constants, 0 with a non-standard axiom.
- Restricted to the 188 declared `theorem`s (`l3_scratch/AxDecl.lean`, names generated with their
  namespaces): 124 × 3 axioms, 57 × `[propext]`, 5 × `[propext, Quot.sound]`, 2 × none. This equals the
  README's table; see ADV-1 for one wrong "selected line".

### Line and file length (characters, via Python `len` on decoded UTF-8)

| Group | Max characters per line | Max lines per file |
|---|---|---|
| `N10Cert/*.lean` | 103 (`Main.lean`) | 838 (`Data.lean`) |
| `N101213Core/*.lean` | 102 | 859 |
| `N12Cert/*.lean` | 100 | 1142 (`FrameData.lean`) |
| `gen_n10_12_13/*.py` | 115 | 550 |
| `N10Cert/README_M4a.md` | 410 (24 table lines over 120; ADV-2) | 483 |

### Patch and delta

My parser over `m4a_delta.patch` found:

- The set of patched files equals `m4a_changed_files.txt` (29 files).
- No file under `Erdos103/` is touched.
- All 25 new files reconstructed from the patch are identical to the packet files (re-checked after all
  my runs: 0 differences).
- The modified pre-existing files:

| File | Change |
|---|---|
| `N101213Core.lean` | +3 `public import` lines |
| `N101213Core/Lemma31Fast.lean` | −1 +6, all inside the module docstring `/-! … -/` |
| `N12Cert/Main.lean` | −4 +4, rewrap of the module docstring, same words |
| `lakefile.toml` | +3, the `N10Cert` lib block |

No statement, definition or proof in `N101213Core/` or `N12Cert/` changed.

---

## Pass 2: data fidelity

### Independent decoder (`l3_scratch/l3_decode.py`)

The decoder is stdlib only and written from scratch: its own Lean-literal parser (`mkRat`, `bigZ`,
`⟨…⟩`) for `Data.lean`/`FrameData.lean`, its own polynomial and interval arithmetic, and its own Sturm
sequence.

```
python3 -I l3_scratch/l3_decode.py <l3-packet>   → 83 × OK, FAILURES: 0
```

What it checks (each against the certificate, the seal or an independent derivation):

- **P10 and brackets**
  - `P10c` equals `minimal_polynomial.coefficients_lo_to_hi`, all 23 coefficients. Monic, degree 22.
  - `dP10c` is the formal derivative.
  - The hand-written expression in `Root.lean` (parsed from the source) equals the certificate polynomial.
  - `zCertLo/Hi` equal `z_bracket`; `zTightLo/Hi` equal `z_tight_bracket`.
  - `zSeal*` equal seal 009 `z_lo/z_hi`, `z_exact30_*` and `z_exact12_*`.
  - Seal `z_bracket_lo/hi` = 7.71/7.72.
  - Sign changes hold on the certificate, tight and wide brackets.
  - Sturm: exactly 1 root of P10 in [7.71, 7.72], and 6 real roots in total (= seal `sturm_real_roots`).
  - P10' has no root on [7.71, 7.72] and is positive there.
- **Grid constants.** `L10` = certificate `L_n` = seal `L_n` = 145965703161741, and it is
  ⌊U²/z⌋ on the certificate bracket. `U10` = 2²⁵ = seal `grid_U`.
- **RUR data**
  - `M10` = 36372 = lcm of all RUR denominators.
  - `nx10c[i]` = `M10·NX_i` and `ny10c[i]` = `M10·NY_i` for all 10 vertices, every coefficient.
  - The certificate has `ref_vertex` 2, `ref_edge` (0, 2, diameter), `y_sign` +1, `NY_0 = 0`,
    `NY_2 = P'`.
  - `A2c10`, `A4c10` and `SM10c` equal their definitions.
- **Edges**
  - `unitEdges10` (13) and `diamEdges10` (5) equal the certificate.
  - The keys of `rurEdges10` are the unit edges, then the diameter edges.
  - All 18 identities `A2·dx² + SM·dy² = z^[diam]·A4 + Q·P` hold, and every `Q` equals my own exact
    division (integer, remainder 0).
  - The quotients, `S_M` and `M` equal `results/rur_quotients_n10.json`.
  - Active degrees equal the certificate's (min 3).
- **Krawczyk box.** `Q0z10/D0c10` equal the certificate centre ± radius (10⁻³⁶) for all 10 vertices,
  with anchors exact. `uHi10` = u-centre + radius, and `z_bracket = [1/u_hi, 1/u_lo]`.
- **Square-root witnesses.** `sqrtLo10² ≤ S_M(z) ≤ sqrtHi10²` at both tight-bracket ends.
- **Frames 0–4.** Each of the following equals the certificate or reference:
  - anchors = diameter edge f;
  - edge list = 13 unit edges followed by the 4 non-anchor diameter edges, in the reference order;
  - `R_f` = 1/500;
  - `W` = 10¹²;
  - every weight row (Lean row `4m+2ax+sg` = certificate row `4·pos(m)+2ax+sg`; `sg = 0` is `+e`, the
    same as the reference's `dir_k` even → `t_val = +1`), with anchor rows empty;
  - denominators: `D0c10` for frame 0, `D0c10²` for the others;
  - for f ≥ 1, `Qz` equals my own re-derivation of `propagate_frame_quadratic_from_frame0` on the
    Krawczyk box.

### Generator regeneration

```
cd l3_scratch && python3 -B -I ../gen_n10_12_13/gen_n10_lean.py --out-dir …/l3_scratch/regen_out
wrote Data.lean      sha256=6fb65de7247862d0f72d4c77cf667fce20e41b5e427f2fb31867caf9c7f551ce
wrote FrameData.lean sha256=88efdcc84f88443b8045582ce0825bd44ffa59529e2fe15d27eba60c563a6e42
wrote TamperData.lean sha256=5ca0120d6c1252b291d61adadbfbffe21ac1ff0b337a781b276a0c47ae411771
cmp regen_out/X.lean N10Cert/X.lean   → byte-identical for all three
```

### Reference verifier and the author's differential check

- `l3_scratch/refrun/run_ref.py` imports the frozen `verify_exact_cert.py` and runs
  `verify_header_and_frames(cert)`. That path covers Lock 1, the Krawczyk step, the Kronecker RUR
  witness and Lock 4 for all 5 frames. Result: **ACCEPT** (0.5 s), `L_n` 145965703161741, `U` 33554432.
- `n10_lock4_diff.py` was rerun in an isolated copy (`l3_scratch/diffrun/`, so the packet's JSON was not
  overwritten): **PASS** in 427 s (1.27 GB RSS). The written JSON is byte-identical to the packet's
  `results/n10_lock4_diff.json`.
- Per-frame maxima of `E_v + R_f·Σq_e w_e/W`: 0.570738743487, 0.595756039741, 0.792003887282,
  0.438907399573, 0.553741336682. These are consistent with seal 009 `frame{0..4}_max_lhs_hi`
  (0.570739, 0.595757, 0.792004, 0.438908, 0.553742). Each frame has 3/3 tampers rejected, and the
  accept/reject sweep agrees.

---

## Pass 3: mathematical fidelity

### (a) Root isolation (`Root.lean`)

**Existence.** `exists_root_tight` uses `intermediate_value_Icc` on `P10_continuous` with
`P10q zTightLo ≤ 0 ≤ P10q zTightHi`:

- the rational evaluation is kernel-checked (`bracket_tight`);
- `P10_ratCast` transports it to ℝ via `eval₂_ratCast`.

`z10 := Classical.choose exists_root_tight`.

**Monotonicity.** `P10d_pos` is `LPoly.pos_of_posOnCheck_int` applied to the kernel-checked
`posOnCheck dP10c (1543/200) (1/200)`, whose radius covers exactly [7.71, 7.72]. I re-derived the
soundness proof:

- `shift c p` is `t ↦ p(c+t)` (`eval₂_shift`).
- `absEval E r = Σ|e_{k+1}| r^k` bounds `|E(t)|` for `|t| ≤ r` (`abs_eval₂_le`).
- So `p(z) ≥ e₀ − r·absEval E r > 0`.

From there:

- `P10_hasDerivAt` uses `hasDerivAt_eval₂` and the kernel check `deriv P10c = dP10c`.
- `P10_strictMonoOn` follows from `strictMonoOn_of_deriv_pos` on `Icc`.

**Uniqueness and brackets**

- `P10_root_unique` is `StrictMonoOn.injOn`.
- `z10_mem_of_bracket` argues by contradiction with strict monotonicity (logic checked both ways).
- `P10_existsUnique_root(_of_bracket)` are correct.
- My Sturm count independently confirms one root in [7.71, 7.72], and that P10' has no root there.

**Krawczyk data.** The Krawczyk box is never an existence argument: `Y_int`/`Y_scale` are not read at
all. `uHi10` enters only as the rational with `uHi10·zCertLo = 1` (kernel-checked), and the box is used
only as an inclusion target.

### (b) RUR (`RUR.lean`, `Candidate.lean`)

**The point formula.** `rurPoint m A s X Y = (X/(mA), Y/(mA)·(√s/|mA|))`. With `X = M·NX(z)`,
`Y = M·NY(z)`, `A = P'(z)`, `s = S_M = M²·S` and `M = 36372 > 0`:

- `x = NX/P'`;
- `y = NY/P' · √S/|P'|`, i.e. `y_ref = +√S/|P'|` (`y_sign = +1`).

**The edge algebra.** With `t = z^[diam]`, the checked identity is `(mA)²dX² + S_M·dY² = t(mA)⁴ + Q·P`
in ℤ[z]. At the root (`P10 z10 = 0`) it gives `(mA)²dX² + S_M dY² = t(mA)⁴`. `distSq_rurPoint` then
gives `distSq = dX²/(mA)² + dY²·S_M/(mA)⁴ = t`. It uses only `(√s/|mA|)² = s/(mA)²`, i.e.
`y_ref² = S/P'²` (equivalently `S_M/(M P')²`), which needs `s ≥ 0` (`Sm10_pos`) and `mA ≠ 0`
(`MA10_pos`). No interval arithmetic enters the 18 equalities.

**Non-edge pairs.** Every pair is equal, active, or strictly in (1, z10):

- `pairs10` is a kernel check on the Krawczyk boxes;
- `q0_inQ0box` comes from the interval chain on the tight bracket (`enclosureCheck10`, outward lemmas
  `QIv.mem_*`, `frameIv_mem`);
- `S10_distSq_q0` relates the two (`distSq S = z10·distSq q0`), using `uHi10·zCertLo = 1` and
  `zCertLo ≤ z10`.

The candidate hypotheses `S10_sep`, `S10_le_z10` and `S10_active` follow.

**`S10` is the paper's n = 10 configuration** (`l3_scratch/l3_paper.py`). `q0_inQ0box` is kernel-proved
per label, and every Krawczyk box (which contains `q0 i`) lies inside the paper's 12-decimal frame-0
enclosure in Table `tab:n10-n13-coords`, for all 10 vertices with the same labels. The y-signs match,
e.g. `q0,1,y ≈ −0.3415`, so the orientation is the table's (one of the two enantiomorphs, as the paper
says). In addition:

- Unit neighbours, diameter neighbours and active degrees equal the table.
- The paper's chirality certificate `det(q4−q7, q5−q7) < −0.09` holds on the boxes: [−0.100107, −0.100107].
- The K3 triangles are (2,3,5) and (2,5,8), as in Corollary `cor:erdos99`.

### (c) Frames (`Frames.lean`)

- **Same labelling.** `qs10 f m = frameMap (S10 a_f) (S10 b_f) z10 (S10 m)`: the same labelled `S10`
  in every frame. `qs10_frame` holds for all pairs `v, w` with the identity labelling.
- **`q*_f ∈ Q_f`.** `Q10_eq_ref` (kernel) shows the generated numerators are exactly
  `Qref10 = Q0box10` (f = 0) or `propIv` of the Krawczyk box (f ≥ 1) with exact anchors. My decoder
  additionally shows these equal the reference's `propagate_frame_quadratic_from_frame0`.
  `qs10_eq_prop` (from `propMap_frameMap`, which needs `‖S10 0 − S10 2‖² = z10`) shows the exact point
  is the division-free frame change of `q0`. `propIv_mem` is outward. Together these give
  `qs10_inQBox`. Anchors are exact (`frameMap_anchor0/1`).
- **Rest of the frame data.** Each is kernel-checked and matches the certificate:
  - edges (`Z10_edges`, `Z10_unit_mem`, `Z10_diam_mem`);
  - `R_f`, `W`, denominators (`Z10_params`);
  - weight-row lengths (`Z10_wt_length`), so `zip` drops nothing;
  - `check = true` (`Z10_check`, files `CheckF0`–`CheckF4`).
- **Consequences.** `F10_check` follows via `Frame31Z.check_toFrame31`. `qs10_unit`, `qs10_diam` and
  `qs10_isFrameOf` hold, and `boxClosed_local_n10` discharges every frame hypothesis of
  `boxClosed_local`.

### (d) Conditional theorem (`Main.lean`)

Elaborated statement (`l3_scratch/Statement.lean`, `pp.fullNames`):

```
N10Cert.n10_conditional : N10Cert.Cover10 →
  (∃ z, N10Cert.P10 z = (0 : ℝ) ∧ (771 / 100 : ℝ) ≤ z ∧ z ≤ (772 / 100 : ℝ) ∧
     (∀ (w : ℝ), (771 / 100 : ℝ) ≤ w → w ≤ (772 / 100 : ℝ) → N10Cert.P10 w = (0 : ℝ) → w = z) ∧
     Erdos103.minDiam (10 : ℕ) = √z) ∧ Erdos103.h (10 : ℕ) = (1 : ℕ∞)
```

- **Shape.** It matches spec item 4: explicit `P10`, the published bracket, uniqueness of the root in
  the bracket, `minDiam 10 = √z`, and `h 10 = 1`. `minDiam` and `h` are the frozen `Erdos103`
  definitions.
- **Hypotheses discharged.** `Cover10` is definitionally (`Iff.rfl`) the box-cover hypothesis of
  `global_soundness_of_boxCover` at k = 8. Every other hypothesis is discharged: `U10_pos`, `z10_pos`,
  `S10_sep`, `S10_le_z10`, `S10_active`. The leaf rules need only `cutoff10` and `boxClosed_local_n10`,
  both proved.
- **Variants.** `_existsUnique`, `_of_bracket`, `_cert`, `_seal` and `_of_cover` are checked as well.
- **`Cover10` is not vacuous.** `l3_scratch/CoverDomain.lean` (compiles with no error) proves
  `cover10_domain_nonempty`: `X i = U10·q0(swap 1 2 i)` is `Admissible` at `s = U10²/z10`, and it is
  `FrameIdentified` (`X_frameIdentified`). So the antecedent is satisfiable and `Cover10` demands a
  substantive conclusion; through `BoxClosed` of a box containing `X'` it implies the abstract cover of
  `global_soundness`.
- **`Cover10` is not impossible.** It is implied by the paper's claim (D(10)² = z10, unique minimiser
  up to congruence). Take any admissible `X` with `s ≥ U²/z10`; its points are distinct with
  `min² ≥ s` and `diam² ≤ U²`, so `diam²/min² ≤ z10`. Under the claim this forces `s = U²/z10` and
  `X ≅ (U/√z10)·S10`, i.e. `FrameIdentified`. That holds for every admissible configuration in any
  integer box, so every box is `BoxClosed`. Hence `Cover10` is equivalent to the n = 10 result itself
  (given the proved candidate facts), which is exactly what the remaining covering milestone must supply.

---

## Pass 4: new core helpers

- **`LPoly`**
  - Evaluation (`eval₂`, Horner).
  - The operations `add`/`smul`/`neg`/`sub`/`mul`/`deriv`/`shift`, each with an evaluation lemma
    proved by list induction.
  - `deriv (a :: p) = p + x·p'` and `shift c (a :: p) = a + (c+t)·shift c p` are correct.
  - `eqCheck` is coefficientwise with trailing zeros allowed; `eval₂_eq_of_eqCheck` holds in every
    target ring.
  - `hasDerivAt_eval₂` is the analytic derivative.
  - The Taylor bound is sound (see 3a).
  - Generic over any `CommRing`, for any degree and coefficient size.
- **`QIvArith`**
  - Every operation has an outward soundness lemma (`mem_add/sub/neg/mul/sq/inv/div/of_subset/sqrt/ivEval`).
  - `mul` is min/max of the four endpoint products, proved by sign-case `nlinarith`.
  - `sq` handles the zero-straddling case like the reference's `RatBox.square`.
  - `inv`/`div` are guarded by `0 < lo`, which `enclosureCheck10` checks.
  - `mem_sqrt` uses rational witnesses checked by multiplication.
  - The frame algebra `frameMap_anchor0/1`, `distSq_frameMap` and `propMap_frameMap` is exact and
    general.
  - Exact rationals throughout, no rounding.
- **`RUR`**
  - `distSq_rurPoint` and `rurEdgeCheck_sound` are general in the polynomials, the scale `m`, the
    radicand `s` and the kind flag.
- **Reuse for n = 13** (degree 18, ~200-bit coefficients). Reusable as is, up to the trivial sign
  normalizations listed in ADV-4. The n = 13 extra Eisenstein/23×23 Krawczyk boxes would again be pure
  enclosure targets.

---

## Pass 5: adversarial

`l3_scratch/Adversarial.lean` (`lake env lean`, no error, 5.8 s): every `example` asserts that the
kernel **rejects** a tampered datum (`… = false` by `decide +kernel`) or a positive control:

| # | Attack | Lean result |
|---|---|---|
| A1 | Perturbed `P10` coefficient (constant 3241→3242; z²¹: −16→−15) | Edge identities for edge 1 `(0,7)` and edge 17 rejected (control with true `P10c`: accepted). Tight-bracket sign change rejected for the z²¹ tamper (control accepted). `deriv P ≠ dP10c` |
| A2 | Wrong `y_ref` sign (mirror image) | Frame-0 inclusion of vertex 1 in the Krawczyk box rejected (control accepted) |
| A3a | Vertices 3 and 5 swapped in the RUR data | Inclusion `q0 3 ∈ Q0box10 3` rejected |
| A3b | Vertices 3 and 5 swapped in frame 1's enclosure table | `∀ m, Q m = Qref10 1 m` is false (kernel, at m = 3) |
| A3c | Frame 2 unit edge (2,3) relabelled (2,4) | `Z10_edges`-equation rejected |
| A3d | Frame 3 anchors swapped (4,3) | `Z10_anchors`-equation rejected |
| A4 | Brackets not containing the root: [7.713455164157, 7.72], [7.71, 7.713455164156], [7.70, 7.71], [zTightHi, zTightHi], [0.5, 7.72] | `Bracket10` rejected for all five |
| A5 | Quotient off by one (edge 1 top coefficient +1; edge 5 position 30 −1; edge 17 constant +1); nonzero quotient on the zero-quotient edge (0,1); quotient moved to the non-edge (0,3) | All rejected |
| A6 | Krawczyk box of vertex 4 shifted by 3 radii | Inclusion rejected (control, unshifted: accepted) |
| A7 | `sqrtLo10` scaled by 1+10⁻⁴⁰; `M10` → `M10+1` in `A2`; cutoff `L10+1` | All rejected |
| A8 | Active pairs (0,1), (0,2) fed to the strict inactive test | Rejected, so the classification is not vacuous |

Statement-level tampers (`l3_scratch/AdvRoot.lean`, `AdvRoot2.lean`):

- The explicit P10 with constant 3242 against `P10c` does not compile (`ring` leaves unsolved goals).
  So the hand-written statement polynomial is tied to the certificate list.
- The Taylor positivity test with radius 1 evaluates to `false`; with radius 1/200 it evaluates to `true`.

Harness sanity (`l3_scratch/AdvSanity.lean`): three deliberately wrong expectations (a true edge
identity, `enclosureCheck10` and the tight bracket claimed `false`) all fail with errors, so the harness
really evaluates.

The author's own tamper set (15 frame tampers, 2 identity tampers, 1 bracket tamper in `Tamper.lean`)
builds, and is mirrored by the reference in the rerun of `n10_lock4_diff.py`.

---

## Files produced by this audit (all under the packet)

- `l3_scratch/build.log`
- `l3_scratch/l3_decode.py`, `l3_scratch/l3_paper.py`
- `l3_scratch/regen_out/`
- `l3_scratch/refrun/{run_ref.py,ref.log}`
- `l3_scratch/diffrun/{…,diff.log}`
- `l3_scratch/Axioms.lean`, `AxiomsAll.lean`, `AxDecl.lean`, `AxEnc.lean`
- `l3_scratch/Statement.lean`, `CoverDomain.lean`, `Adversarial.lean`, `AdvSanity.lean`, `AdvRoot.lean`,
  `AdvRoot2.lean`
- `.lake/build/` (the build)
- this report
