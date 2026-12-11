<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of M3a (N12Cert + N101213Core additions) at source commits cd80459..627fe54 (worker commits 37bab2f..e265e2e). Auditor scratch sources are in 025-l3-scratch/. -->

# L3 audit report: milestone M3a, round 1

Auditor: independent L3 verifier (Claude Opus 5.5, effort xhigh). Scope: the M3a additions to
`N101213Core` (`BoxRules.lean`, `Lemma31Fast.lean`, `Lemma31Int.lean`, `Sanity.lean`,
`N101213Core.lean`) and the new library `N12Cert`, against `M3A_SPEC.md`.
Isolation: everything I read or ran is inside `<l3-packet>`. I wrote only
`.lake/build`, `l3_scratch/` and this file.

```
L3_VERDICT: PASS
```

There are **0 blockers** and 10 advisories. None of the advisories affects soundness or the
truth of a stated theorem.

---

## 1. BLOCKERS

None.

## 2. ADVISORIES

| # | Where | Observation | Suggested action |
|---|---|---|---|
| ADV-1 | `N101213Core/Lemma31Fast.lean:6` (module title and doc) | The module is titled "a kernel-cheaper form of the Lemma 3.1 check", but `Frame31.checkFast` is **not** cheaper. My measurements on frame 0: `checkFast` 16.79 s user / 5.82 GB, `check` 17.17 s user / 5.94 GB. The author reports the same in the README. Only the integer form `Frame31Z.check` is cheaper: 5.55–5.87 s user and 2.61–2.62 GB per frame. | Reword the doc to "`W`-scaled intermediate form (proof device for `Frame31Z`)". |
| ADV-2 | `N101213Core/Lemma31Int.lean:285` `Frame31Z.setWeight` | A helper used only by the tamper tests sits in the size-generic core. Harmless. | Move it to `N12Cert/TamperData.lean` or a test namespace in a later milestone. |
| ADV-3 | Spec C.2 vs `N12Cert/CheckF*.lean` | The kernel evaluates the integer check `Z12_f.check`. `Frame31.check (F12 f) = true` is then *derived* by `F12_check` through `Frame31Z.check_toFrame31`. Spec A.3 permits this. As a cross-check I also evaluated `(F12 f).check = true` directly by `decide +kernel` for all 6 frames: all accepted, 13.65–17.17 s user and 5.93–5.95 GB each. These runs are not part of the build. | None required. |
| ADV-4 | `N12Cert/Candidate.lean` (README "What remains" item 4) | Lean proves that the listed 21 + 6 pairs are active and that every pair lies in `[1, z12]`. It does not prove that the other 39 pairs are inactive. My exact Python check confirms they are: each of the 39 has squared distance in `{2, 3, 2+√3, 4+√3, 4+2√3}`, matching the paper's eq. (n12-inactive-set). `global_soundness` does not need this, and Lemma 3.1 only needs the listed edges to be active in `q*`. | Optional: add a strict sign test (or injectivity of `q3`) and prove inactivity in Lean, so that "exactly the active edges" (spec C.1) becomes a theorem rather than a generator-level fact. |
| ADV-5 | Part A, `n = 13` only | The reference `sweep_row_2sweep_flat` (root pre-sweeps; `root_pre_sweeps = 0` at `n = 12`) is not a `pairStep`. It narrows one axis of one point at a time, sequentially, and its lower-trim guards use the *post-upper* endpoints. It still composes with the existing M2 single-axis rules: `boxClosed_narrowX/Y` with `(some up, none)` followed by `(none, some lk)`, plus `boxClosed_reach1_x/y` for `fx_v < 0`, `fy_v < 0` and `max_o < 0`. | Design note for the `n = 13` replay: do not route the pre-sweeps through `pairStep`. |
| ADV-6 | `N101213Core/BoxRules.lean` `NarrowWit.Valid` | Validity deliberately ignores the reference's `(ca, bd)` / `(bc, da)` guards. This is sound. A replay that applies a rule the reference skipped ends in a sub-box of the reference box. That still composes through `BoxClosed.mono` / `boxClosed_pairStep_of_subset`. | Replay design note: reproduce the reference's `some`/`none` choices so the boxes stay identical to the certificate's, which makes the split-cut checks `lo < cut < hi` match. |
| ADV-7 | `lakefile.toml` | The packet's lakefile is the trimmed one: git blob `77cc163`, while the patch post-image is `70070fc`, and it has `defaultTargets = ["N12Cert"]`. My build used the trimmed file. Its `leanOptions` are only `pp.unicode.fun`, `autoImplicit = false` and `relaxedAutoImplicit = false`, so nothing weakens checking. I could not inspect the committed lakefile; the patch hunk for it adds only `[[lean_lib]] name = "N12Cert"`. | At merge, confirm the committed lakefile has no `leanOptions` that weaken checking (for example `debug.skipKernelTC`). |
| ADV-8 | `N12Cert/Main.lean:14` | A line in the module docstring begins with `theorem is proved in …` at column 0. Lean is unaffected, but grep-based theorem extractors trip on it: my first axiom sweep produced a spurious `#print axioms N12Cert.is`. | Reflow the sentence. |
| ADV-9 | README "What remains" item 2 (`localCheck` kernel cost) | **Measured.** I replayed the 5 certificate `"L"` leaves of `n = 12` (all in root 71774, frame 0, `sx = 0`, `sy = 1`) with the reference functions. In Lean, `BoxClosed U12 z12 S12 B` follows from `boxClosed_local_n12 0 … (by decide +kernel)` for all 5. Including two negative controls, the file took 2.3 s wall, 1.1 s user and 2.6 GB. No integer form of `localCheck` is needed for `n = 12`. | Informational (positive). |
| ADV-10 | README "frozen paths: `git diff` empty" | In isolation I can only check this against `m3a_delta.patch`. The patch has no `Erdos103/` entries, and every packet file named in the patch matches its post-image blob hash. | None. |

---

## 3. Pass 1 — mechanical

### 3.1 Clean build
```
cd <l3-packet> && rm -rf .lake/build
/usr/bin/time -l lake build N101213Core N12Cert > l3_scratch/build.log 2> l3_scratch/build.time
```
- Result: `Build completed successfully (5087 jobs).`, exit 0.
- Time: **52.18 s wall** (84.31 s user).
- **Peak RSS 2,480,898,048 B (2.48 GB).**
- 30 modules built: `Erdos103.Defs`, `Erdos103.Minimiser`, 16 `N101213Core` modules and 12 `N12Cert` modules. Mathlib was taken from the prebuilt packages.
- Warnings: **0**. `grep -c "⚠\|warning"` returns 0, and the only line that is not a `✔` line is the final success line.
- When lake builds them in parallel, each `N12Cert.CheckF*` takes 11 s.

### 3.2 Forbidden tokens
```
grep -rnwE "sorry|native_decide|ofReduceBool|axiom|opaque|unsafe|partial|implemented_by|set_option|admit|maxRecDepth|maxHeartbeats" \
  --include=*.lean N101213Core N12Cert N101213Core.lean N12Cert.lean | wc -l      # -> 0
grep -rnE "debug\.|skipKernel|Lean\.Elab|Lean\.Meta|addDecl" --include=*.lean N101213Core N12Cert | wc -l   # -> 0
```
`decide +kernel` is the only evaluation mechanism. No `set_option` occurs anywhere.

### 3.3 `#print axioms` over every theorem
I generated `l3_scratch/Axioms.lean` mechanically: one `#print axioms` for each `theorem` declaration in `BoxRules`, `Lemma31Fast`, `Lemma31Int`, `Sanity` and every `N12Cert/*.lean`. That is 130 real theorems, plus one spurious entry caused by ADV-8. I ran it with `lake env lean l3_scratch/Axioms.lean`; a deliberately false control `example : (1 : Nat) = 2 := by decide` errors as expected.

| Axiom set | Theorems |
|---|---|
| `[propext, Classical.choice, Quot.sound]` | 88 |
| `[propext, Quot.sound]` | 1 |
| `[propext]` | 36 (all `decide +kernel` data facts, the 6 `Z12_f_check`, the 18 tamper rejections) |
| no axioms | 5 |

No theorem uses `sorryAx`, `ofReduceBool`, `trustCompiler` or any other non-standard axiom. Key results:
```
'N12Cert.n12_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.n12_global'      depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.boxClosed_local_n12', 'N101213Core.fbbt_pairStep_sound', 'N101213Core.BoxClosed.mono',
'N101213Core.Frame31Z.check_toFrame31', 'N101213Core.three_via_local_leaf': same three axioms
```

### 3.4 Line and file limits
Characters are counted with Python `len` on the UTF-8-decoded text, over all Lean files of both libraries and the three Python scripts:
- The longest line is 113 characters (`n12_lock4_diff.py`). The longest Lean line is 102 characters (`Farkas.lean`, pre-existing); among the new Lean files it is 101 (`BoxRules.lean`).
- No line exceeds 120 characters.
- The largest file is `FrameData.lean` at 1141 lines.

### 3.5 Delta
- `m3a_delta.patch` touches only the 26 paths in `m3a_changed_files.txt`. **No path under `Erdos103/` appears.**
- Pre-existing `N101213Core` files: `N101213Core.lean` only gains three `public import` lines. In `Sanity.lean` the single removed line is the module-doc title (`-# … non-vacuity smoke test`); `sanity_two` is untouched and `three_via_local_leaf` is new. `BoxRules.lean`, `Lemma31Fast.lean` and `Lemma31Int.lean` are new files. **No pre-existing statement changed.**
- Every packet file named in the patch has the post-image git blob hash (computed with `sha1("blob <len>\0"+data)`). The one mismatch is the trimmed `lakefile.toml` (ADV-7).
- `shasum -a 256 -c LEAN_SHA256.txt`: all 84 entries OK.

---

## 4. Pass 2 — data fidelity

I wrote my own Lean-literal parser (`l3_scratch/py/leanparse.py`) and checker (`l3_scratch/py/fidelity.py`). They decode `n12_certificate.json.gz` independently and do not import the author's generator or model.

```
python3 -I l3_scratch/py/fidelity.py l3_scratch/py        # -> FAILS: 0
```

Checked equal, exactly:
- `S12c` equals `core_algebra.unnorm_coords_q_sqrt3` (12 points).
- `unitEdges12` and `diamEdges12` equal the certificate's `unit_edges` (21) and `diam_edges` (6).
- `U12 = 2^25`.
- `L12 = L_n = 133020603725856`.
- `sqrt3Lo/Hi` equal `sqrt3_bracket`, with `s_lo² < 3 < s_hi²`.
- `z_q_sqrt3 = (5, 2)`.
- `D12 = 26 · 2^245`.

Checks for each frame `f` (anchors = `diam_edges[f]`):
- `qs12c_f` equals the exact frame realization computed in two ways: (i) directly, by the orientation-preserving similarity of `S` with `a_f → (0,0)` and `b_f → (1,0)`; (ii) by the reference chain (`frame0_coords_q_sqrt3`, then rotation by the unit vector `q0[b_f] − q0[a_f]`, as in `verify_header_and_frames`). The two agree.
- `Qz12_f / D12` equals `Q3.to_ratbox(s3_box)` of `q*_f`, endpoint for endpoint, for all 12 vertices and both axes.
- `edges12_f` is the 21 unit edges followed by the diameter edges other than the anchor pair, in reference order.
- `frame_id`, `anchor`, `moving_vertices`, `R_f = 1/100` and `weight_scale = 10^12` match the certificate.
- The 48 Lean weight rows satisfy: row `4m+2ax+sg` equals certificate row `4·pos(m)+2ax+sg` for every moving `m`, and the anchor rows are `[]`.
- `Z12_f` is the record `⟨a_f, b_f, edges12_f, D12, Qz12_f, 1, 100, 10^12, wt12_f⟩`.

The tamper definitions (`Z12_f_tw/tR/tW`) are what the README describes. In particular, the `tw` tamper zeroes the largest weight of certificate row 0, which is Lean row `4·mov[0]`.

Regeneration:
```
python3 -B -I gen_n10_12_13/gen_n12_lean.py --check                         # OK x3, exit 0
python3 -B -I gen_n10_12_13/gen_n12_lean.py --out-dir l3_scratch/regen      # then cmp: 3x identical
sha256: Data f63da701…, FrameData 8eb5fe7a…, TamperData 07344199… (= README, = LEAN_SHA256.txt)
certificate sha256 175e8867…24002 (= README)
```

Reference Lock 4 against my own transcription of the Lean integer check (`l3_scratch/py/lock4.py`):
- The frozen reference `verify_header_and_frames` returns PASS on the certificate.
- My independent transcription of `Frame31Z.check`, evaluated on the parsed Lean data, accepts all 6 frames.
- The maximum over directions of `E_v + R_f·qf_w_sum/W` is `0.680735444291` for every frame. This matches the README and the paper's uniform slack of 0.319264.

The author's differential script, run on a copy in `l3_scratch/diffrun` so that the packet's results file is not overwritten, reports `PASS`, with `all_agree: true`. Its output is identical to the packet's `results/n12_lock4_diff.json` once timing keys are removed.

---

## 5. Pass 3 — mathematical fidelity

**(a) `S12`.**
- My exact `ℚ(√3)` check (`l3_scratch/py/math12.py`) finds exactly 21 pairs at squared distance 1 and exactly 6 at `5+2√3`, and these are the listed edges. The other 39 pairs have values in `{2, 3, 2+√3, 4+√3, 4+2√3}`, and every pair lies in `[1, z]`.
- Active degrees are `[4,4,4,4,5,5,4,4,5,5,5,5]`, so the minimum is 4.
- `L12·z ≤ U² < (L12+1)·z` holds exactly, so `L12 = ⌊U²/z⌋`.
- `S12` is the paper's configuration. Parsing Table `tab:n12-coords` (`main.tex` lines 766–777) programmatically, all 12 coordinates `(x_i, y_i)`, all Frame-0 coordinates `q*_{0,i}`, the unit-neighbour lists and the diameter-neighbour lists equal `S12c`, `qs12c_0`, `unitEdges12` and `diamEdges12`.
- In Lean, `S12_sep`, `S12_le_z12` and `S12_active` come from kernel-evaluated finite statements over `S12c` (`q3le`, `dsq3`) and are transported to `ℝ` by `q3_add/sub/mul`. `q3_nonneg` (soundness only) is correct: each of its three cases is proved.

**(b) Lemma 3.1 frames.**
- `qs12_frame` holds for all `f` and all `v, w` with the identity labelling (`qs12c_frame`, a kernel statement). So all six frames realize the same labelled `S12`.
- `qs12_inQBox` comes from exact sign tests (`q3inBox`) and does not use the √3 bracket.
- `qs12_anchor0/1`, `qs12_unit` (`= 1/z12`) and `qs12_diam` (`= 1`) are exactly the hypotheses of `boxClosed_local`, and `boxClosed_local_n12` discharges them.
- The integer route `Frame31Z.check → Frame31.checkFast → Frame31.check` is sound. `Frame31Z.check_eq` is an equality of Booleans for `D, Rd > 0`, and `Z.check` itself tests both. `Frame31.checkFast_eq_check` is an equality under `lo ≤ hi`, which follows from `q* ∈ Q`. `F12_check` takes exactly this route.
- Independently of the route, I evaluated the M2 check `(F12 f).check` directly by `decide +kernel` for f = 0…5, and all six are accepted (ADV-3).

**(c) Outwardness.**
- For `n = 12` the Lock 4 computation of the reference is exact `Fraction` arithmetic.
- `RatBox.sqrt_outward`, the fixed-point `2^245` square root, is used only at `verify_exact_cert.py:718`, inside the Kronecker–RUR path for `n ∈ {10, 13}`. I confirmed this by grep.
- The only non-exact input for `n = 12` is the dyadic √3 bracket. `Q_f = a + b·[s_lo, s_hi]` is outward because `s_lo² < 3 < s_hi²`.
- Lean reproduces this box exactly (`Q12_eq_bracket`). Soundness does not depend on the bracket anyway, because `q* ∈ Q_f` is a Lean theorem proved with exact `ℚ(√3)` signs.
- The reference terms match Lean term by term:
  - edge coefficient: `RatBox(∓2)·(Q_i − Q_j)` ↔ `Edge.acoefIv`;
  - column accumulation of `col_inc` (`lo_acc`/`hi_acc` with the sign split) ↔ `colIv`;
  - `max_abs` of `t − [lo,hi]/W` ↔ `resBound`/`maxAbsQ`;
  - `qf ∈ {8, 2, 0}` ↔ `Edge.qe`;
  - direction `t_col = dir_k//2` with `t = +1` iff `dir_k` is even ↔ `tgt` with `sg = false ↦ +1`, row `4·pos + 2ax + sg`.
- No rounding step exists on either side.

**(d) `n12_conditional` / `n12_global`.** Pretty-printed with full names:
```
N12Cert.n12_conditional : N12Cert.Cover12 → Erdos103.minDiam 12 = √(5 + 2 * √3) ∧ Erdos103.h 12 = 1
def N12Cert.Cover12 : Prop := ∀ (s : ℝ) (X : Fin 12 → ℝ × ℝ), ↑U12 ^ 2 / z12 ≤ s → Admissible U12 s X →
  ∃ X', GridEquiv X X' ∧ Admissible U12 s X' ∧ ∃ B, InBoxes B X' ∧ BoxClosed U12 z12 S12 B
```
- `minDiam` and `h` are the canonical `Erdos103.Defs` definitions; `#print` confirms there is no shadowing.
- `n12_global` applies `global_soundness_of_boxCover` with `hU = U12_pos`, `hz = z12_pos`, `S = S12`, `hS1 = S12_sep`, `hS2 = S12_le_z12` and `hSact = S12_active`. Every hypothesis except the cover is discharged.
- `Cover12` is, syntactically, the cover hypothesis at `k = 10`. It is a statement a replay can supply:
  - V₄ images and sorted relabellings are `GridEquiv`.
  - Root boxes plus the `boxClosed_*` rules give `BoxClosed`.
  - The interval, FBBT and Farkas rules need only `cutoff12`; local leaves use `boxClosed_local_n12`.
  - I demonstrated this on the actual certificate leaves (§7, A12).
- `Cover12` is not vacuous. The normalized `S12` (scale `U²/z12`) satisfies the antecedent, and `BoxClosed` demands a cone- or frame-outcome on every admissible point of the box; `ConeImprovable` is a real constraint because the diameter pair `(0, 1)` forces `dotSub < 0`.
- It is not trivially true or impossible, and it is not circular: `Cover12` mentions only `U12`, `z12`, `S12` and core predicates.

---

## 6. Pass 4 — Part A against the reference

- **`pairStep` versus one inner pair step of `propagate_5sweep_flat`.**
  - `npx`, `npy`, `nqx` and `nqy` are all computed from the snapshot `px, py, qx, qy`. `pairStep` updates `i` and then `j` with `narrowXY (B i) (B j)` and `narrowXY (B j) (B i)`, both from `B`. This matches.
  - Upper rule: `upx = ⌈√rem_hi_x⌉` with `rem_hi_x = hi − ny²` and `ny` the clamped y-gap equal to `gap1`. Hence `0 ≤ upx`, `U² − gap² ≤ upx²`, and `max/min` equal `narrowUp`. ✓
  - Lower rule: it runs only if `zx > 0`, with `lkx = isqrt(zx)` and `zx = lo − fy²`, where `fy` is the unclamped y-reach equal to `reach1`. Hence `lkx² ≤ L − reach²`. The trims are guarded by the original `bc = px1 − qx0` and `da = qx1 − px0` and applied to the post-upper interval, which equals `narrowLk` exactly. ✓
  - The `q` side uses the same `ny`/`fy`, covered by `gap1_comm` and `reach1_comm` inside `Valid (B j) (B i)`. ✓
  - The reference guards only choose `some`/`none` (ADV-6).
- **Early exits inside a pair.**
  - `nx²+ny² > hi` maps to `boxClosed_interval_gap`.
  - `fx²+fy² < lo` maps to `boxClosed_interval_reach` (since `i ≠ j`).
  - `rem_hi_* < 0` is unreachable, because the gap exit fires first.
  - Each `np*0 > np*1` / `nq*0 > nq*1` maps to `pairStep` with only the witnesses already computed, followed by `boxClosed_empty_x/y`.
  - The full sweep is the composition of `pairStep`s for `i > j`, and `boxClosed_pairStep` chains backwards. In the reference's tree replay, `lo = L_n` and `hi = U2`, which matches `Valid L12 (U12^2)` together with `cutoff12`.
- **`BoxClosed.mono`.** It has the right direction: a closed box makes its sub-boxes closed. `IntBox ⊆` puts the smaller box on the left (`IntBox.subset_def`). `boxClosed_pairStep_of_subset` is sound.
- **`boxClosed_reach1_x/y`.** These match `fx_v < 0` / `fy_v < 0` in `sweep_row_2sweep_flat` and `max_o < 0` (reach is symmetric). `n = 13` note: ADV-5.
- **Cheaper `Frame31` forms.** These are equalities, not implications (ADV-1 on cost). `Frame31Z` is about 3× cheaper in the kernel than the rational check: 5.6–5.9 s user and 2.6 GB, against 13.7–17.2 s and 5.9 GB.
- **`three_via_local_leaf`.** Correct: the equilateral triangle, a genuine `"L"` leaf, `Frame31.check` and `localCheck` by kernel evaluation, and the `flipY` cover.
- **Composition with a 5-sweep replay.** No lemma fails to compose.

---

## 7. Pass 5 — adversarial attempts

Each attempt was run through three things:
1. the frozen reference: `verify_header_and_frames` on a mutated certificate copy (`l3_scratch/py/adv.py`);
2. my own Python transcription of `Frame31Z.check`;
3. the Lean kernel (`l3_scratch/Adversarial.lean`, `decide +kernel`; 29.6 s wall, 3.9 GB, exit 0).

`Adversarial2.lean` repeats the file with `#print axioms` for all 18 theorems and a must-fail control, `(Z12_0.setWeight 4 7 0).check = true`, which the kernel rejected. All theorems are within the standard axioms.

| ID | Attack | Reference | Lean |
|---|---|---|---|
| A1 | Frame 3, row 5, weight #7 doubled (`1170753175473 → 2341506350946`) | REJECT (frame 3, dir 5) | `P1: (Z12_3.setWeight 5 7 …).check = false` ✓ |
| A2 | Frame 4, `R_f` just below the exact threshold `R* ≈ 0.0146899946` (`459/31250`) | ACCEPT | `P2a: … = true` ✓ |
| A3 | Frame 4, `R_f` just above `R*` (`1469/100000`): an off-by-epsilon test | REJECT (dir 11) | `P2b: … = false` ✓ |
| A4 | Frame 1, `W = 10^12 + 1` | ACCEPT | `P3: … = true` ✓ |
| A5 | Frame 2, `+e`/`−e` rows of vertex 0 swapped (an off-by-one in the row index) | REJECT (dir 0) | `P4: … = false` ✓ |
| A6 | Frame 5, one weight `+1` | ACCEPT | `P5: … = true` ✓ |
| A7 | Frame 0, active unit edge `(5, 9)` missing (weights kept, or the weight column also dropped) | REJECT (`n=12 edge counts`) | `P6`, `P6b: … = false` ✓ |
| A8 | Frame 0, anchors swapped `(11, 0)` | — | The check **accepts** (`P7_check`, since the check is symmetric in `a, b`). The guard `qs F.a = (0,0)` of `boxClosed_local` fails (`P7_guard: qs12cF 0 11 ≠ origin`), so no `BoxClosed` follows. ✓ |
| A9 | Fake unit edge `(0, 1)` with weight 0 appended | — | The check **accepts** (`P8_check`). The guard `hunit` fails: `P8_guard: distSq (S12 0) (S12 1) = 3`, a real-valued theorem, so `= 1` is false. ✓ |
| A10 | Frame 0, vertex 1: x-enclosure collapsed to its upper endpoint, so `q*` lies outside | — | The integer check **accepts** (`P9_check`). The guard `q* ∈ Q` rejects: `P9_guard: q3inBox … = false`, so `qs12_inQBox` and `F12_check` cannot be proved. ✓ |
| A11 | Frame 2 relabelled consistently by the transposition (5 6), which is not an automorphism (interior vs hull) | — | The relabelled frame **passes** the check (`P10_check`). The identity-labelling frame equation against `S12` (`hframe`) is false (`P10_guard`). Cross-frame mislabelling is therefore blocked. ✓ |
| A12 | Cutoff off by one, `L12 + 1` | REJECT (Lock 1 floor check) | `P11: q3le … = false` and `P11_real: ¬ ((L12+1 : ℝ) ≤ U12²/z12)` ✓ |
| A13 | The 5 real certificate `"L"` leaves (root 71774, `[0,0,1]`), obtained by reference replay (`l3_scratch/py/lleaves.py`) | ACCEPT | `leaf0..4_closed : BoxClosed U12 z12 S12 B_k` through `boxClosed_local_n12` ✓. Controls: `τ` with a transposed pair, `localCheck … = false`; box widened by `⌊U/100⌋+1`, `= false`. ✓ |

Conclusion: the Lean integer check agrees with the reference on every Lock 4 perturbation I tried, in both directions (accept and reject). Tampers that the integer check alone does not see — anchors (A8), extra edges (A9), enclosures (A10), labelling (A11) — are each blocked by a hypothesis of `boxClosed_local` that M3a discharges only for the genuine data.

---

## 8. Kernel cost

Each row is a separate `lake env lean` run under `/usr/bin/time -l`.

| Run | Wall | User | Peak RSS |
|---|---|---|---|
| `N12Cert/CheckF0..5.lean` (integer check, one frame each) | 7.19–7.80 s | 5.55–5.87 s | 2.61–2.62 GB |
| `N12Cert/Tamper.lean` (18 rejections) | 4.83 s | 3.46 s | 1.46 GB |
| `(F12 0).check` by `decide +kernel` (M2 rational check) | 19.94 s | 17.17 s | 5.94 GB |
| `(F12 0).checkFast` by `decide +kernel` | 19.26 s | 16.79 s | 5.82 GB |
| `(F12 1..5).check` by `decide +kernel` | 15.07–19.41 s | 13.65–16.81 s | 5.93–5.95 GB |
| 5 real `"L"` leaves + 2 controls (`localCheck`) | 2.31 s | 1.13 s | 2.61 GB |
| `import N12Cert` only | 6.44 s (first, cold) | 1.11 s | 2.57 GB |

---

## 9. Commands run (summary)

```
rm -rf .lake/build && /usr/bin/time -l lake build N101213Core N12Cert            # §3.1
grep -rnwE "<forbidden list>" --include=*.lean N101213Core N12Cert …             # §3.2 -> 0
lake env lean l3_scratch/Axioms.lean                                              # §3.3
python3 -I <line/file-length script>                                              # §3.4
python3 -I <blob-hash check of m3a_delta.patch>; shasum -a 256 -c LEAN_SHA256.txt # §3.5
python3 -I l3_scratch/py/fidelity.py l3_scratch/py                                # §4 -> FAILS: 0
python3 -B -I gen_n10_12_13/gen_n12_lean.py --check                               # §4 -> OK x3
python3 -B -I gen_n10_12_13/gen_n12_lean.py --out-dir l3_scratch/regen; cmp …     # §4 -> identical
python3 -I l3_scratch/py/lock4.py l3_scratch/py                                   # §4 -> ref PASS, 6/6 accept
(cd l3_scratch/diffrun && python3 -B -I gen_n10_12_13/n12_lock4_diff.py)          # §4 -> PASS
python3 -I l3_scratch/py/math12.py l3_scratch/py                                  # §5(a)
python3 -I <paper table parser>                                                   # §5(a) -> all match
python3 -I l3_scratch/py/adv.py l3_scratch/py                                     # §7 (reference side)
lake env lean l3_scratch/Adversarial.lean; lake env lean l3_scratch/Adversarial2.lean   # §7 (Lean side)
python3 -I l3_scratch/py/lleaves.py; lake env lean l3_scratch/Leaves.lean         # §7 A13
l3_scratch/kt/run.sh; lake env lean l3_scratch/kt/RatF{1..5}.lean                 # §8
```

Housekeeping: importing the reference verifier through `importlib` created `gpu_certified/phase1/__pycache__/` (13:38). I deleted that artifact; afterwards `shasum -c LEAN_SHA256.txt` reports 84/84 OK and every patch post-image blob hash matches except the trimmed lakefile.

All scripts, Lean scratch files and raw outputs (`build.log`, `axioms.out`, `adversarial.out`,
`leaves.out`, `kt/*.time`, `adv_python.json`, `lleaves.json`) are in `l3_scratch/`.
