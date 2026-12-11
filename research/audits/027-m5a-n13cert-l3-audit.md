<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of M5a (N13Cert) at research commits 5047d4c..c362494 (worker commits bf6f248..cb145d3). Auditor scratch sources are in 027-l3-scratch/. -->

# L3 audit report — Milestone M5a (`N13Cert`, n = 13), Round 1

L3_VERDICT: PASS

Auditor: independent L3 verifier (Claude Opus 5.5). Date: 2026-12-11.
Scope: the audit packet `<l3-packet>` only. I read no other path and used no web.
I did not modify any packet file. My outputs are `.lake/build/`, `l3_scratch/` and this report.

During the audit the coordinator added `gen_n10_12_13/n10_model.py`, `gen_n10_12_13/gen_n10_lean.py`
and `proofs/n10_exact/n10_certificate.json.gz` to the packet, at my request (see ADV-3).

**Blockers: 0.** **Advisories: 8** (ADV-1 … ADV-8, below).

---

## Summary

| Pass | Result |
|---|---|
| 1. Mechanical | Clean from-scratch build of the 4 libraries: `Build completed successfully (5299 jobs).`, exit 0, 0 warnings. Forbidden-token grep empty. Environment-wide axiom sweep: all 277 theorem constants of `N13Cert.*` (161 named + 116 auxiliary) use only `{propext, Classical.choice, Quot.sound}`. Max line 103 characters. Max file 3601 lines. The patch touches only `N13Cert*`, 3 generator scripts, 1 result JSON and one appended `lakefile.toml` block. |
| 2. Data fidelity | My own decoder (`l3_scratch/leanparse.py` + `l3_verify.py`) matches every value in `Data.lean` / `FrameData.lean` against the certificate, seal 009 and my own transcription of the reference: **ALL OK**. Regeneration with `gen_n13_lean.py` is byte-identical (3 × OK; `cmp` identical). |
| 3. Mathematical fidelity | (a) Existence comes from IVT on the tight bracket and uniqueness from `P13' > 0` on `[9.93, 9.94]`; the Krawczyk data is never used for existence. (b) The RUR algebra is correct, and `S13` is the paper's configuration (Table `tab:n10-n13-coords` matches on all 13 rows; Z₂ symmetry confirmed). (c) Same labelled `S13` in all frames; `q*_f ∈ Q_f` is proved in Lean. (d) Statements are exact, `Cover13` is the only open hypothesis, and it is neither vacuous nor impossible. |
| 4. Kernel cost | Frame checks: 21.4–36.4 s net CPU and 3.08–3.10 GB each, under load ≈ 50 on 18 cores. Kernel heartbeat headroom ≥ 10× (F4 needs 10k–20k; the default is 200k). No `set_option` anywhere; no `ofReduceBool` / `native_decide`. |
| 5. Adversarial | 19 kernel-checked tamper rejections over 6 tamper classes, plus 2 positive controls and 1 informational acceptance. All behave as expected (`l3_scratch/Adversarial.lean` compiles). |

---

## BLOCKERS

None.

---

## ADVISORIES

**ADV-1 (comments only; no effect on statements).** Leftover `n = 10` counts and a path typo in docstrings:
* `N13Cert/Candidate.lean:159` says "The 13 unit edges have squared length `1`." There are 19. Fix: "The 19 unit edges …".
* `N13Cert/Candidate.lean:170` says "The 5 diameter edges have squared length `z13`." There are 6. Fix: "The 6 diameter edges …".
* `N13Cert/Tamper.lean:11` cites `gen_n13_12_13/n13_lock4_diff.py`. Fix: `gen_n10_12_13/n13_lock4_diff.py`.

The README says leftover constants in comments were searched for; these three were missed. The kernel-checked
statements are correct (`rurEdges13_length = 25`, `Z13_params … edges.length = 24`).

**ADV-2 (kernel cost and memory).** My re-measurements (below) reproduce the claims except frame 4. F4 took
35.4 and 36.1 s net CPU in two runs under load ≈ 50, against the README's 28.6–29.7 s. That is load-dependent CPU
inflation, not a defect. The deterministic kernel cost is comfortable: with `set_option maxHeartbeats N`
(scratch file only), `Z13_4.check` fails at N = 10 000 and passes at N = 20 000, so the default 200 000 leaves
at least 10× headroom. `lake build` runs the six frame files in parallel at ≈ 3.1 GB each, ≈ 18.5 GB together.
Builds on machines with less than ~24 GB should limit parallelism.

**ADV-3 (packet completeness; resolved).** The original packet omitted `n10_model.py` and `gen_n10_lean.py`,
which `gen_n13_lean.py` and `n13_model.py` import, so `--check` failed with `ModuleNotFoundError`. The coordinator
added them, and the check then passed byte for byte. `n13_lock4_diff.py` still imports `n10_lock4_diff.py`, which
is not in the packet. It also writes `results/n13_lock4_diff.json`, which is a packet file. I therefore did not
re-run it. Its substantive claims A1, A4, B2 and B3, and the reference side of A2, are reproduced independently by
`l3_scratch/l3_verify.py` (section "Data fidelity").

**ADV-4 (statement hygiene; already disclosed by the author).** `Cover13` mentions `z13` (defined through
`Classical.choose`) and `S13`. This is harmless for a hypothesis that a later milestone discharges. A final
Challenge statement should contain only the conclusion of `n13_conditional`.

**ADV-5 (disclosed).** `cutoff13` proves only `L13 ≤ U13² / z13`, not the maximality half
`(L + 1)·z_lo > U²`. Soundness does not need it. I checked both halves independently on the certificate bracket
(`L13 = ⌊U²/z⌋`: OK).

**ADV-6 (reference checks deliberately not ported; correct).** Lean does not re-check four things the reference
checks: Rabin irreducibility, Sturm, the 7×7 / 23×23 Krawczyk steps, and `deg NX_i < 18`. None is needed for the
Lean statements. Uniqueness comes from strict monotonicity, and the polynomial identities need no degree bound.
I checked the degree bound and the Sturm counts (1 root in `[9.93, 9.94]`; 4 real roots in total, as in the seal
and the paper) independently.

**ADV-7 (robustness note, not a defect).** `Frame31Z.check` accepts an enclosure widened by ±0.005 (test
`info_wideQ_accepted`). This is sound, because a wider valid enclosure is a weaker hypothesis and the frame slack
is ≈ 0.22. The binding of `Q_f` to the true point is `qs13_inQBox`, which is proved, and the binding to the
reference's box is `Q13_eq_ref`, which rejects that widened box (`adv_wideQ_Qref`). Later milestones must keep
`qs13_inQBox` in the chain; `check_sound` / `boxClosed_local` already require it as a hypothesis.

**ADV-8 (README figure).** The README reports "66 modules rebuilt". My from-scratch build built 68 modules: the 66
plus `Erdos103.Defs` and `Erdos103.Minimiser`, because the packet had no prior build outputs at all. This is not a
defect.

---

## Pass 1 — Mechanical

**Build** (no `.lake/build` existed beforehand, so this is a from-scratch build of all four libraries and their
`Erdos103` dependencies; Mathlib was prebuilt):

```
$ /usr/bin/time -l lake build N101213Core N12Cert N10Cert N13Cert
...
✔ [5294/5299] Built N13Cert (17s)
✔ [5297/5299] Built N10Cert (14s)
Build completed successfully (5299 jobs).
exit 0          (15:19:32 → 15:25:56 KST)
      384.05 real       360.96 user        52.85 sys
          2963144704  maximum resident set size
```

* `grep -ci warning build.log` → 0. 68 modules built.
* Load average during the build: 37–52 on 18 cores, from unrelated jobs.

**Forbidden tokens.** I ran a word-match search over all 66 `.lean` files of `N13Cert`, `N101213Core`, `N10Cert`
and `N12Cert`. Tokens searched: `sorry`, `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`,
`implemented_by`, `set_option`, `admit`, `maxHeartbeats`, `maxRecDepth`, `reduceBool`, `trustCompiler`, `extern`,
`macro`, `elab`, `syntax`, `run_cmd`, `#eval`, `skipKernelTC`. Every count is **0**. There are 83 `decide +kernel`
uses (the README's figure) and 2 elaborator `decide` uses for trivial integer positivity (`Candidate.lean:70`,
`Root.lean:205`).

**Axioms: environment-wide sweep** (`l3_scratch/Axioms.lean`). The sweep iterates over `env.constants`, keeps
every constant whose module is under `N13Cert`, and calls `Lean.collectAxioms`. It also flags
`axiomInfo` / `opaqueInfo` / `isUnsafe` / `isPartial` constants.

```
theorems in N13Cert modules: 277; defs: 116; other consts: 0
axiom set [Classical.choice, Quot.sound, propext]: 121 theorems
axiom set [Quot.sound, propext]: 3 theorems
axiom set [propext]: 150 theorems
axiom set []: 3 theorems
violations: []
```

* The 161 named theorems (`grep '^theorem' N13Cert/*.lean` = 161) are all present in the environment. Their
  distribution is 97 × `[propext, Classical.choice, Quot.sound]`, 63 × `[propext]` and 1 × `[]` (`U13_pos`),
  exactly as in the README.
* Key outputs: `n13_conditional`, `n13_conditional_existsUnique`, `n13_conditional_cert`, `n13_global`,
  `boxClosed_local_n13`, `lemma31_n13` and `cutoff13` all give `[Classical.choice, Quot.sound, propext]`.
  `Z13_0_check`, `Z13_4_check` and `rurEdges13_check` give `[propext]`.
* Negative control (`l3_scratch/AxCtl.lean`): a declared axiom gives `[l3_bad]`, and a `native_decide` proof gives
  `[l3_nd._native.native_decide.ax_1_1]`. The sweep therefore detects both.

**Lines and files.** The maximum line length, counted in characters, is 103 (`N13Cert/Main.lean:73`). No line
exceeds 120. There are no tabs or CRs. The maximum file length is 3601 lines (`N13Cert/FrameData.lean`).

**Patch.** `m5a_delta.patch` contains 24 diffs. 23 are `new file` diffs for `N13Cert.lean`, `N13Cert/*`, the
3 generator scripts and `results/n13_lock4_diff.json`. Each new file in the patch is byte-identical to the packet
file, and its git blob hash equals the patch's `index` hash. The 24th diff is `lakefile.toml`, which only appends
`[[lean_lib]] name = "N13Cert"`. Nothing under `Erdos103/`, `N101213Core/`, `N12Cert/` or `N10Cert/` changes.

**Hashes.** `Data.lean f0545402…`, `FrameData.lean 1cc79f2f…`, `TamperData.lean 85aabb46…`, certificate
`f7f7a748…`, seal `6e74fa77…`, reference `92517666…`. All equal the README.

---

## Pass 2 — Data fidelity

Tools: `l3_scratch/leanparse.py` and `l3_scratch/l3_verify.py`. These are my own stdlib code. They parse the Lean
`def` bodies, including `mkRat`, `bigL` limbs, tuples and `⟨…⟩`. They do **not** import the author's
model, generator or diff code. `python3 -I -B l3_scratch/l3_verify.py` ends with **`SUMMARY: ALL OK`**
(full output in `l3_scratch/l3_verify.out`). It verifies the following.

**Polynomial and constants**
* `P13c` equals the certificate's `coefficients_lo_to_hi` in all 19 coefficients; the polynomial is monic of degree 18.
* The hand-written `P13` expression in `Root.lean` was parsed independently and equals the certificate polynomial.
  It also equals paper eq. `(p13)`.
* `dP13c` is the formal derivative.

**Brackets**
* `zCertLo/Hi` equals the certificate's `z_bracket`, and `zTightLo/Hi` equals its `z_tight_bracket`.
* `zSeal*` equal the seal's `z_lo/hi`, `z_exact30_*` and `z_exact12_*`.
* The seal's `z_bracket_lo/hi` equal 9.93 / 9.94, and `Main.lean` uses `993/100`, `994/100`.
* `P13` has a strict sign change on all six brackets, and the tight bracket lies inside the certificate bracket.

**Grid and cutoff**
* `U13 = 9·2^25 = 301989888`, which equals the seal's `grid_U`.
* `L13 = 9184044689683951`, which equals both the certificate's `L_n` and the seal's.
* `L13·z_hi ≤ U² < (L13+1)·z_lo`.

**Sturm counts (my own Sturm chain)**
* Exactly 1 root in `[9.93, 9.94]`.
* 4 real roots in total, matching seal `p13_real_roots`.
* `P13'` has no root in `[9.93, 9.94]` and is positive there.

**RUR data**
* The certificate has `ref_vertex 0`, `ref_edge [0,1,1]` (a unit edge) and `y_sign +1`.
* `M13 = 1467570` is the lcm of all `nx/ny` denominators, and `nx13c`, `ny13c` equal `M13·NX_i`, `M13·NY_i` for
  all 13 vertices.
* `NY_1 = 0` and `NY_0 = P'`. Every numerator has degree < 18.
* `A2c13`, `A4c13` and `SM13c` equal their defining expressions.
* The M0 file's `S_M` is the unreduced `SM13c`, which is consistent.

**Edges and quotients**
* `unitEdges13` (19) and `diamEdges13` (6) equal the certificate's lists. `diamEdges13` equals the spec's anchor
  list `[[0,11],[1,11],[1,12],[2,12],[3,8],[4,7]]`.
* `rurEdges13` lists the unit edges first, then the diameter edges, with the right kinds.
* All 25 quotients equal my own exact division of `LHS − RHS` by `P13`, with remainder 0. They also equal
  `results/rur_quotients_n13.json`. The zero quotients are `(0,1)`, `(1,2)` and `(1,5)`.
* As a separate check, the reference-form identities `P'²·dnx² + S·dny² ≡ τ·P'⁴ (mod P)` hold for all 25 edges.

**Candidate (my own 260-digit evaluation at the root)**
* Edge residuals are below `1.6e-255`.
* There are 53 inactive pairs with `d² ∈ [1.1421876697, 9.1387656897] ⊂ (1, z)`, matching the seal's `1.1421876696`
  and `9.1387656898`.
* The square-root witnesses bracket `√S_M(z13)`.
* `CD13 = 2^200`, and every `S13 i` lies in `C13box i`. The degenerate coordinates (vertex 1 = origin; `y = 0` for
  vertices 5 and 10) are exactly the zero RUR numerators. The strict margin is ≥ 1.95 grid units elsewhere.

**Frame-0 enclosure**
* `Q0z13 / D0c13` equals, endpoint by endpoint for all 13 vertices, my own transcription of reference lines
  1027–1095. That code builds the Eisenstein `X_box` (= `z_bracket` in coordinate 6), forms `cart13` with the `√3`
  bracket, and computes `Q_0^sym = ((dx·vx + dy·vy)/z_box, (dy·vx − dx·vy)/z_box)`.
* The RUR point of every vertex lies in the reference's Eisenstein Cartesian box of the **same** label. So the
  labels and the y-sign agree.

**Frames (each f = 0..5)**
* The anchors equal the certificate's `local_frames[f].anchor`, which equals `diam_edges[f]`.
* The moving vertices are right, `R_f = 1/400` and `W = 10^12`.
* The edge lists are 19 unit edges followed by 5 diameter edges, in the reference order.
* Lean weight row `4m + 2ax + sg` equals certificate row `4·pos(m) + 2ax + sg`, and anchor rows are empty.
* `Qz13_f / D13` equals my own transcription of `propagate_frame_quadratic_from_frame0` on `Q_0^sym`, endpoint by
  endpoint, including the reference's norm² check.
* The exact `q*_f` (same labelled `S13`) lies inside `Q_f` with numerical margins of 1.2e-38 to 8.4e-38.
* My own implementation of the reference's Lock 4 inequality on these data passes all 44 directions. The maximum
  LHS per frame is 0.563218863537, 0.683900962423, 0.683900962423, 0.563218863537, 0.777029986604 and
  0.777029986604, which equals the README and seal 009 (`max_frame_lhs_hi = 0.777030`).

**Paper comparison** (`l3_scratch/paper_cmp.py`). For each of the 13 vertices I checked the frame-0 coordinates of
the RUR candidate against the 12-decimal enclosures in Table `tab:n10-n13-coords` (S₁₃ block). I also checked the
unit neighbours, diameter neighbours and active degree. Result: **ALL MATCH**.
* The configuration has the paper's Z₂ symmetry: the reflection `y ↦ −y` fixes 1, 5 and 10 and swaps
  (0 2)(3 4)(6 9)(7 8)(11 12). It preserves the unit and diameter edge sets.
* There are 9 hull vertices and 4 interior ones (5, 6, 9, 10), active degrees `[3,5,3,4,4,3,4,4,4,4,4,4,4]`, and
  2 unit triangles. All of this matches the seal and the paper.

**Regeneration** (after ADV-3 was resolved):

```
$ python3 -B -I gen_n10_12_13/gen_n13_lean.py --check
OK   Data.lean sha256=f054540268b30df26b92fb974fcf4ec3aa0272b893617d1680241a9679b7c160
OK   FrameData.lean sha256=1cc79f2f9ac9dbef5aa64086c6821a3f051fe4ddd603c3bfedc6bf3ae4da9169
OK   TamperData.lean sha256=85aabb46f2261ff3d32bab902498c26c9b62762d81ed23ab3e226900857f54fe
exit 0
$ python3 -B -I gen_n10_12_13/gen_n13_lean.py --out-dir l3_scratch/regen   # then cmp: 3 × identical
```

---

## Pass 3 — Mathematical fidelity

**(a) Root isolation**
* `exists_root_tight` takes `bracket_tight` (kernel: `9.93 ≤ lo ≤ hi ≤ 9.94`, `P13q lo ≤ 0 ≤ P13q hi`) and applies
  `intermediate_value_Icc` to the continuous `P13`. `P13_ratCast` ties the real `P13` at rational points to the
  kernel-evaluated `P13q`.
* `z13 := Classical.choose exists_root_tight`.
* `P13d_pos`: `posOnCheck` at centre 1987/200 and radius 1/200 covers exactly `|z − 9.935| ≤ 0.005`, that is
  `[9.93, 9.94]`. Its soundness is `LPoly.pos_of_posOnCheck`: the Taylor-shift bound
  `p(c+t) ≥ e₀ − r·Σ|e_k|r^{k−1}`, which I re-read and which is correct.
* `dP13c_check` proves `deriv P13c = dP13c`. `strictMonoOn_of_deriv_pos` then gives `P13_strictMonoOn`, and with it
  uniqueness in `[9.93, 9.94]` and in every `Bracket13` (cert, tight, seal 50/30/12).
* The Krawczyk boxes appear only as rational endpoints inside `Q0z13`. They are used solely as the target of the
  inclusion `frame0Check13`, never for existence or uniqueness.

**(b) RUR**
* `S13 i = rurPoint M13 A13 Sm13 (X13 i) (Y13 i)` with `A13 = P13'(z13)` and `Sm13 = SM13c(z13)`. Since
  `SM13c = M²P'² − (nx₀ − nx₁)² = M²·S` is unreduced, this agrees at the root with the reference's reduced `S_num`.
  The coordinates are `x = nx/(M·A)` and `y = ny/(M·A) · √Sm/|M·A|`.
* So `y_ref = √S/|P'|` and `y_ref² = Sm/(M·A)²`, with the positive root (`y_sign = +1`). This is the reference's
  formula (lines 700–725).
* Kernel identity in ℤ[z]: `A2·dx² + SM·dy² = z^[diam]·A4 + Q·P`. Evaluated at `z13` (`rurEdgeCheck_sound`,
  `P13c_root`), it gives `(MA)²dx² + Sm·dy² = τ·(MA)⁴`. `distSq_rurPoint` turns that into `distSq = τ`, which I
  re-derived by hand.
* This needs `M·A ≠ 0`, from `A13_pos` and `M13_pos`, and `Sm ≥ 0`, from `Sm13_pos`, which is proved by the
  kernel-checked interval chain on the tight bracket.
* Non-edges: `pairs13` checks `1 < d²Iv.lo` and `d²Iv.hi < zTightLo` on dyadic boxes proven to contain `S13`. With
  `zTightLo ≤ z13`, this gives `1 < d² < z13`.
* The configuration is the paper's (see the Pass 2 paper comparison and the Z₂ check).

**(c) Frames**
* `qs13 f m = frameMap (S13 a_f) (S13 b_f) z13 (S13 m)`, which is the same labelled `S13` for every `f`.
  `qs13_frame` gives `‖q*_f v − q*_f w‖² = ‖S13 v − S13 w‖²/z13` for all `v, w`.
* `q*_0 ∈ Q_0^sym`: Lean computes its own RUR interval chain, rounds outward to dyadic boxes (inclusion
  kernel-checked), applies `frameIv`, and checks `⊆ Q0box13`. No fixed-point argument is involved.
* For `f ≥ 1`, `qs13_eq_prop` (from `propMap_frameMap` with `‖S13 0 − S13 11‖² = z13`) is exactly the reference's
  square-root-free quadratic propagation. `propIv_mem` gives outwardness, and `Q13_eq_ref` (kernel) proves that the
  generated numerators are that propagated box. Anchor boxes are exact.
* The Eisenstein 7×7 block and the √3 bracket enter only through the endpoints of `Q0z13`. They are enclosure data
  only (README "Not read by Lean" confirmed: the generator does not read the 7×7 preconditioner, the 23×23 block
  or `rabin_prime` — it only recomputes `Q_0^sym`).
* The reference proves that its fixed point lies in `Q_0^sym`. Lean instead proves that the exact RUR point lies
  there. My numeric check confirms the RUR point sits inside `Q_0^sym` with margin ≥ 1.19e-38. This is consistent
  with the reference: inside `Q_0^sym ⊂` its 23×23 Krawczyk box, the solution is unique.
* The `Frame31Z.check` → `Frame31.checkFast` → `check_sound` chain is the audited M4a core. `F13_check`,
  `lemma31_n13` and `boxClosed_local_n13` discharge every frame hypothesis (anchors, `q* ∈ Q`, unit/diameter
  lengths, frame identity).

**(d) `n13_conditional` and variants** (`l3_scratch/Statements.lean`, `pp.fullNames`):

```
N13Cert.n13_conditional : N13Cert.Cover13 →
  (∃ (z : ℝ), N13Cert.P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ (w : ℝ), 993 / 100 ≤ w → w ≤ 994 / 100 → N13Cert.P13 w = 0 → w = z) ∧ Erdos103.minDiam 13 = √z) ∧
    Erdos103.h 13 = 1
```

* `minDiam` and `h` resolve to the frozen `Erdos103` definitions.
* `#print N13Cert.P13` shows the explicit degree-18 expression. An `example` stated with the literal polynomial and
  `Erdos103.minDiam 13`, `Erdos103.h 13`, and proved by `n13_conditional hc`, type-checks.
* The `∃!` form (`n13_conditional_existsUnique`) and the certificate-bracket form (`n13_conditional_cert`) are
  present. So are `_of_bracket`, `_seal` and `_of_cover`.
* Hypotheses of `global_soundness_of_boxCover` other than the cover are all discharged: `U13_pos`, `z13_pos`,
  `S13_sep`, `S13_le_z13`, `S13_active`.
* **`Cover13` is not vacuous.** Map `S13` by the similarity `S13 0 ↦ (0,0)`, `S13 11 ↦ (U,0)` and swap labels
  1 ↔ 11. The result is `Admissible U13 (U13²/z13)`, because unit pairs give `s`, diameter pairs give `U²`, and
  all other pairs lie in between (`S13_pair`). So the antecedent is satisfiable.
* **`Cover13` is not impossible.** Suppose `D(13)² = z13` and every minimiser is congruent to `S13` (paper
  Theorem (c)). Then any admissible `X` with `s ≥ U²/z13` has minimum `d² = s = U²/z13` and maximum `U²`, so it is
  a scaled minimiser and therefore `FrameIdentified`. The single box `[−U, U]²` per vertex is then `BoxClosed`.
  Hence `Cover13` is equivalent to the mathematical claim, which is the right hypothesis to leave open.

---

## Pass 4 — Kernel cost and robustness

Each measurement is `/usr/bin/time -l lake env lean <file>`, run sequentially. The load average was 47–55 on
18 cores throughout. "Net" means CPU (user) minus the 1.06 s of an import-only file (`l3_scratch/ImportOnly.lean`:
3.91 s wall, 1.06 s user, 1.34 GB).

| File | Wall s | CPU (user) s | Net CPU s | Max RSS GB |
|---|---|---|---|---|
| `CheckF0.lean` | 55.15 | 25.67 | 24.6 | 3.08 |
| `CheckF1.lean` | 51.06 | 23.42 | 22.4 | 3.08 |
| `CheckF2.lean` | 55.65 | 26.74 | 25.7 | 3.08 |
| `CheckF3.lean` | 30.46 | 23.21 | 22.2 | 3.09 |
| `CheckF4.lean` | 66.36 / 61.67 | 36.49 / 37.14 | 35.4 / 36.1 | 3.10 |
| `CheckF5.lean` | 44.67 | 22.42 | 21.4 | 3.09 |
| `CheckEdges.lean` | 22.43 | 13.33 | 12.3 | 1.59 |
| `CheckEnclosure.lean` | 8.35 | 3.31 | 2.3 | 1.59 |
| `Candidate.lean` | 4.72 | 2.14 | 1.1 | 1.54 |
| `Tamper.lean` | 7.19 | 4.57 | 3.5 | 1.48 |

**Robustness**
* There is no `set_option` in any audited file, so every check runs under default options.
* Every `decide +kernel` is checked by the kernel; the axiom sweep shows no `Lean.ofReduceBool` and no
  `native_decide` auxiliary axioms.
* The kernel enforces `maxHeartbeats`: with `set_option maxHeartbeats 1000` (scratch only), `Z13_4.check` fails
  with `(kernel) deterministic timeout`. The threshold for the most expensive frame lies in (10 000, 20 000]: it
  fails at 10 000 and passes at 20 000, 50 000 and 100 000. The default 200 000 is therefore ≥ 10× above the need,
  and the bound is deterministic, independent of machine load.

---

## Pass 5 — Adversarial

`l3_scratch/Adversarial.lean` imports `N13Cert`. Each `adv_*` theorem asserts by `decide +kernel` that a tampered
object is rejected; if a tamper were accepted, the file would not compile. It compiles with exit 0 (52 s wall,
34.7 s CPU, 4.43 GB).

| # | Tamper | Lean result |
|---|---|---|
| T1 | `P13` coefficient of `z⁷` changed by +1 | Rejected: no sign change on the tight bracket (`adv_poly_bracket`); edge `(0,4)` identity fails (`adv_poly_edge`); `A2c13_check` fails (`adv_poly_A2`). Control `ctl_poly_edge` passes on the true `P13`. |
| T2 | Wrong `y_ref` sign (`y_sign = −1`, mirror image) | Rejected: the enclosure of `S13 0` leaves `C13box 0` (`adv_ysign_box`); mirrored frame-0 vertex 3 is not in `Q_0^sym` (`adv_ysign_frame0`). Control `ctl_ysign_frame0` passes. Edge lengths alone are mirror-invariant, so the y-sign is enforced by the label-sensitive frame-0 inclusion, as intended. |
| T3 | Swapped labels in one frame | Rejected: frame 1 with the `Q` rows of vertices 5 and 6 swapped fails `Q13_eq_ref` (`adv_swap_Qref`); frame 4 with anchors `(8,3)` fails `Z13_anchors` (`adv_swap_anchor`); frame 2 with unit edge `(1,5)` relabelled `(1,6)` fails `Z13_edges` (`adv_swap_edge`). |
| T4 | Brackets not containing the root | Rejected: `[9.93, zTightLo − 10⁻⁷⁰]` (`adv_bracket_left`); `[zCertHi + 10⁻⁶⁰, zCertHi + 3·10⁻³⁸]` (`adv_bracket_shift`); `[9.9, 9.94]`, outside the published interval (`adv_bracket_wide`). The author's `bracket_right_rejected` also passes. |
| T5 | Quotient witness off by one / wrong | Rejected: leading coefficient of edge 5's quotient +1 (`adv_quot_lead`); diameter edge `(0,11)` with the quotient of `(1,11)` (`adv_quot_wrong`); inactive pair `(0,2)` claimed as a unit edge (`adv_fake_edge`); zero-quotient unit edge `(1,2)` claimed as a diameter edge (`adv_kind_zeroQ`). |
| T6 | Enclosure / frame data | Rejected: `C13box 7` shifted by 3 grid units (`adv_C13_shift`); `Q_0^sym(9)` shrunk to its upper half in `x` (`adv_Q0_shrink`); frame 4 with `R_f = 1/100` (`adv_R100`). Informational: frame 4 with the vertex-0 box widened by ±0.005 is accepted by `check`, which is sound (ADV-7), but rejected by `Q13_eq_ref` (`adv_wideQ_Qref`). |

The author's 21 kernel rejections in `Tamper.lean` (3 per frame × 6, plus 2 identity tampers and 1 bracket) also
build. Each frame has ≥ 3 kernel-rejected tampers, as the spec requires.

---

## Commands (reproduction)

```
# build (from the packet root; no prior .lake/build)
/usr/bin/time -l lake build N101213Core N12Cert N10Cert N13Cert
# axioms, statements, adversarial (scratch files import N13Cert; nothing in the packet is modified)
lake env lean l3_scratch/Axioms.lean        # environment-wide collectAxioms sweep
lake env lean l3_scratch/AxCtl.lean         # negative control
lake env lean l3_scratch/Statements.lean
lake env lean l3_scratch/Adversarial.lean
lake env lean l3_scratch/HB_<N>.lean        # heartbeat headroom, N ∈ {2k,5k,10k,20k,50k,100k}
l3_scratch/timing.sh                        # per-file kernel cost
# data fidelity (auditor's own code) and paper comparison
python3 -I -B l3_scratch/l3_verify.py       # → SUMMARY: ALL OK
python3 -I -B l3_scratch/paper_cmp.py       # → paper table n=13: ALL MATCH
# regeneration
python3 -B -I gen_n10_12_13/gen_n13_lean.py --check     # → OK ×3, exit 0
```

Raw outputs: `l3_scratch/build.log`, `build.time`, `axioms.out`, `statements.out`, `adversarial.out`,
`timing.out`, `hb_*.out`, `l3_verify.out`.
