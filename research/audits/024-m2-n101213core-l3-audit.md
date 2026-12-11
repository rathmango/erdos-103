<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of N101213Core M2 at source commit 418d7ef. Auditor scratch Lean files are referenced by name only. -->

# L3 Independent Verification Report — Milestone M2 (`N101213Core`), Round 1

L3_VERDICT: PASS

- Auditor: independent L3 verifier (Claude Opus 5.5, effort xhigh), dispatched worker, task `task_5c7ca0684c2f`.
- Scope: the audit packet `<l3-packet>` only. No file outside the packet was read, nothing was fetched from the web, and no packet file was modified. My only outputs are `.lake/build`, the scratch directory `l3_scratch/` and this report.
- Code under audit: `N101213Core.lean` and `N101213Core/*.lean`. The packet copy is byte-identical to the result of applying `m2_delta.patch` (checked; see §1.4).

**BLOCKERS: 0.** **ADVISORIES: 12** (none affects soundness, statement fidelity, or whether the closing theorem can be discharged).

---

## 0. Summary

| Gate (M2_SPEC) | Result |
|---|---|
| Clean `lake build N101213Core` | PASS: `Build completed successfully (5050 jobs).`, exit 0, 0 warnings |
| 0 `sorry` / `native_decide` / `ofReduceBool` / `axiom` / `opaque` / `unsafe` / `partial` / `implemented_by` / `set_option` | PASS: 0 hits in any Lean source |
| `#print axioms` ⊆ {propext, Quot.sound, Classical.choice} for **every** theorem | PASS: 133/133 named theorems (131 use all three; 2 use `[propext]` only); an environment-wide scan of all 252 theorems and 161 defs in `N101213Core*` modules finds no other axiom and no declared `axiom`/`opaque` |
| Line length ≤ 120, file length ≤ 10k | PASS for all Lean files (max 102 chars per line, longest file 859 lines). README has 3 markdown lines over 120 chars (cosmetic; ADV-12) |
| `Erdos103/` unchanged; only one `[[lean_lib]]` added | PASS: the patch touches only new `N101213Core*` files plus a 3-line `lakefile.toml` hunk adding `[[lean_lib]] name = "N101213Core"`. All 69 entries of `LEAN_SHA256.txt` (all of `Erdos103/`) verify |
| Statement fidelity to the paper and to `verify_exact_cert.py` | PASS (§2). The arithmetic of every check matches the reference exactly. Wherever Lean accepts more than the reference, the extra inputs are either impossible on a box containing an admissible configuration or still covered by the proof |
| Closing theorem: canonical conclusion, satisfiable, dischargeable hypotheses | PASS (§3). I re-checked the n = 2 instance and added a **non-degenerate n = 3 end-to-end instance through a real Lemma 3.1 `"L"` leaf** (`minDiam 3 = 1 ∧ h 3 = 1`). I also proved that `hcover` is *refutable* when `z` is wrong, so it is not vacuous |
| Interface adequacy for the out-of-scope items | Adequate (§4). Useful helper lemmas are listed as advisories; no interface change is required |
| Adversarial spot checks (at least 3) | 9 attacks, all rejected by the Lean check or excluded by the hypotheses (§5) |

---

## 1. Mechanical pass

### 1.1 Build (clean)
There was no top-level `.lake/build` before the run. Only `.lake/packages` with prebuilt Mathlib was present, and Mathlib was not rebuilt.

```
$ cd <l3-packet> && time lake build N101213Core
✔ [5026/5050] Built Erdos103.Defs (4.2s)
✔ [5028/5050] Built Erdos103.Minimiser (3.6s)
✔ [5030/5050] Built N101213Core.Basic (1.8s)
✔ [5032/5050] Built N101213Core.Interval (2.3s)
✔ [5034/5050] Built N101213Core.Congruence (2.4s)
✔ [5036/5050] Built N101213Core.Cone (2.2s)
✔ [5038/5050] Built N101213Core.Farkas (2.0s)
✔ [5040/5050] Built N101213Core.Lemma31 (8.1s)
✔ [5042/5050] Built N101213Core.LocalLeaf (5.8s)
✔ [5044/5050] Built N101213Core.Global (6.9s)
✔ [5046/5050] Built N101213Core.Sanity (29s)
✔ [5048/5050] Built N101213Core (23s)
Build completed successfully (5050 jobs).
lake build N101213Core  28.36s user 12.15s system 42% cpu 1:35.95 total
EXIT=0          (grep -ci warning build.log → 0)
```

### 1.2 Forbidden tokens
```
$ grep -nwE "sorry|native_decide|ofReduceBool|axiom|opaque|unsafe|partial|implemented_by|set_option|admit|
             decide\s*\+kernel|extern|macro|elab|syntax|run_cmd|#eval|debug" N101213Core/*.lean N101213Core.lean
(no output, exit 1)
$ grep -rn "sorry\|native\|reduceBool\|Lean.ofReduce\|trustCompiler" N101213Core N101213Core.lean
N101213Core/README_M2.md:11:  ... (prose only)
N101213Core/README_M2.md:371: ... (prose only)
```
Imports: `Basic.lean` imports `Erdos103.Minimiser` plus Mathlib tactics. Every other file imports only `N101213Core.*` and Mathlib.

### 1.3 Axioms
I wrote my own file `l3_scratch/Axioms.lean`. It contains one `#print axioms` for each of the **133** top-level `theorem` declarations in all nine source files, not just the author's list of 33. It also has an independent environment scan: every constant whose defining module is `N101213Core*` goes through `Lean.collectAxioms`, and the scan reports any axiom outside the allowed three.

```
$ lake env lean l3_scratch/Axioms.lean > l3_scratch/axioms_out.txt ; echo $?   → 0
$ grep -c "depends on axioms" axioms_out.txt                                     → 133
$ grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]"         → 131
other two lines:
'N101213Core.zero_ne_one_fin' depends on axioms: [propext]
'N101213Core.gap1_nonneg' depends on axioms: [propext]
environment scan:
N101213Core constants: theorems=252 defs=161 other=18 axioms/opaques declared=[]
constants with non-standard axioms: []
```
The full output is reproduced in Appendix A.

### 1.4 Delta and frozen base
- `m2_delta.patch` lists 12 files: 11 new files (`N101213Core.lean`, `N101213Core/{Basic,Cone,Congruence,Farkas,Global,Interval,Lemma31,LocalLeaf,Sanity}.lean`, `README_M2.md`) and one modified file, `lakefile.toml`. **No path under `Erdos103/` appears, and neither does `Erdos103.lean`.**
- `lakefile.toml` hunk (`@@ -26,3 +26,6 @@`): exactly `+` blank line, `+[[lean_lib]]`, `+name = "N101213Core"`. That is one `[[lean_lib]]` entry and nothing else.
- I applied the patch with `git apply` to an empty scratch directory (`l3_scratch/patchcheck`). All 11 resulting files are byte-identical (`cmp`) to the packet copies.
- `shasum -a 256 -c LEAN_SHA256.txt` → 69/69 OK. This covers `Erdos103.lean` and all 59 files of `Erdos103/`, plus the 10 Lean files of `N101213Core`.

---

## 2. Statement fidelity

### 2.1 Proposition `interval-farkas` vs `propagate_5sweep_flat`, `verify_farkas_flat`
- **(a) Interval leaf.**
  - `interval_leaf_gap` (`Interval.lean:114`) corresponds to `nx²+ny² > hi`.
  - `interval_leaf_reach` (`:125`, requires `i ≠ j` and `L ≤ s`) corresponds to `fx²+fy² < lo`.
  - `interval_leaf_empty_x/y` (`:134`, `:141`) correspond to `npx0 > npx1`, etc.
  - `interval_leaf_reach1_x/y` (`:148`, `:154`) correspond to `fx_v < 0` and `max_o < 0` in `sweep_row_2sweep_flat`.
  - `gap1` and `reach1` are literally the reference's `max(0, a0-b1, b0-a1)` and `max(a1-b0, b1-a0)`.
- **FBBT narrowing** (`narrow1`, `Interval.lean:241`).
  - Upper rule: `[max p0 (q0-u), min p1 (q1+u)]`, with hypothesis `0 ≤ u ∧ U² − gap_o² ≤ u²`. The reference's `upx = 0 if rem==0 else isqrt(rem-1)+1` satisfies this. The `0 ≤ u` conjunct is essential and present (with `u < 0` the rule would empty valid boxes).
  - Lower one-sided trims: `if q1 − p0 < l then max · (q0+l)` and `if p1 − q0 < l then min · (q1−l)`, guarded by the **pre-upper-rule** endpoints, with hypothesis `l² ≤ L − reach_o²`. This is the reference's `da < lkx → npx0 = max(npx0, qx0+lkx)` and `bc < lkx → npx1 = min(npx1, qx1−lkx)`, where `bc = px1−qx0` and `da = qx1−px0` use the original endpoints, and `lkx = isqrt(zx)` satisfies the hypothesis.
  - The reference's extra decision guard (`bc<=0 or da<=0 or (bc+1)²<=zx …`) only decides whether to apply a rule. In Lean it becomes `none`, which is always sound.
  - Composition differs only in evaluation order (ADV-2).
- **(b) Farkas** (`Farkas.lean`).
  - Secant row: `fx = −w·s_x`, `rhs = −wL − w(α_xβ_x + α_yβ_y)`.
  - Tangent row: `fx = 4w·s_x`, `rhs = 4wU² + w(s_x² + s_y²)`.
  - Aggregation: `coef[i] += f`, `coef[j] −= f`.
  - Box minimum: `c ≥ 0 → lo`, else `hi`. The test is the strict `rhs < boxMin`.
  - All of this is identical to `verify_farkas_flat`.
  - Lean requires `i ≠ j` where the reference requires `i < j`, and Lean does not require `w > 0` or a non-empty list. Each relaxation is harmless (ADV-1). The `i ≠ j` guard is necessary and present (attack A1).

### 2.2 Lemma `cone` vs `verify_cone_flat`
- `sMax` (`Cone.lean:124`): minimum of `reachSq` over all pairs `i < j` of all `n` boxes, anchors included. This is the reference's `s_max` range exactly.
- `coneCheckS` (`:138`):
  - Candidate U: `gapSq(point p_a, B_j) ≤ S`, which is the reference's non-strict `<= s_max`; it then requires `minDot > 0` (strict).
  - Candidate D: `U² ≤ reachSq(point p_a, B_j)`, the reference's `>= U2`; it then requires `maxDot < 0` (strict).
  - `minDot`/`maxDot` are the reference's corner formulas term for term.
- Not checked in Lean: the reference's `(hx,hy) ≠ 0` and "fixed anchors" tests. Both are unnecessary. `Admissible` pins the anchors. With `h = 0` the check always fails on any box containing an admissible configuration, because the opposite anchor is always a candidate-D contact and `maxDot = 0` is not `< 0` (attack A2). ADV-1.
- `ConeImprovable` (semantic, exact contacts at `s` and `U²`) and `cone_perturb` follow the paper's first-order argument.
- `cone_step` (`Global.lean:432`) gives `∃ A', IsMinimiser A' ∧ z0 A < z0 A'`. `z0` is defined on `Finset Plane` (labelling-free) and proved congruence-invariant (`z0_eq_of_congruent`). The paper's extra conclusion `m(A') ≤ m(A) − 1` is not formalized, and it is not needed by the synthesis.

### 2.3 Lemma `lemma31` (a), and Lock 4 in `verify_header_and_frames`
- `Edge.qe` (`Lemma31.lean:61`) is `0` for a diameter edge, `2` for a unit edge with an anchor endpoint, `8` otherwise. This matches the reference's `qf = 2 if (ia or ja_anc) else 8` and `0` for diameter edges.
- `Edge.acoefIv` (`:371`): `RatBox(∓2)·(Q_i − Q_j)`, the same endpoints as the reference (unit `−2`, diameter `+2`).
- `colIv` (`:394`) is the reference's `lo_acc`/`hi_acc` with `sw = ±w`.
- `resBound`/`EvQ` (`:459`, `:466`) compute `max|t − [lo,hi]/W|` summed over the moving columns only (`m' ∉ {a, b}`). The target is `±1` at column `(m, ax)` and `0` elsewhere. This is the reference's `r_vm.max_abs()` with `t_col = dir_k//2` and `t_val = ±1`.
- `dirCheck` (`:517`): `E_v + R·qwSum/W < 1`, strict, identical to the reference.
- `Frame31.check` (`:523`) requires `W > 0`, `0 < R < 1`, at least one unit edge, and all **4 signed directions of every moving vertex** (= 4k directions).
- The real-number core `lemma31_real` (`:292`) proves the paper's Hölder argument, with `r = ‖δ‖∞` and the per-edge bound `A_e·δ ≤ q_e r²` (`Edge.dot_le`).
- `Frame31.check_sound` (`:551`) has the paper's hypotheses and concludes `q = qs ∧ u = un`, i.e. scale recovery.
- The proof uses only `R ≥ 0`. The `R < 1` test mirrors the reference but is not needed (ADV-9).
- I confirmed by kernel evaluation that a genuine certificate passes (toy frame, §5 A3). The check therefore cannot reject every certificate.

### 2.4 Lemma `lemma31` (b) vs `verify_local_flat`
- `reflQ` (`LocalLeaf.lean:48`) is `tilde_q[sx][sy]`: `[1−hi, 1−lo]` when `sx`, and `[−hi, −lo]` when `sy`.
- `localCheck` (`:63`) tests `B.hi/U − q̃_lo ≤ R_f` and `q̃_hi − B.lo/U ≤ R_f` on both axes of every free index, the same as the reference.
- `τ` is required to be injective (via `List.ofFn τ`.Nodup) with `τ 0 = (sx ? b : a)` and `τ 1 = (sx ? a : b)`. This matches the paper: `g` swaps `(0,0)` and `(1,0)` when `sx = 1`. The reference's `pi` (a bijection on free slots, indexing `expected_mov`) maps to `τ(2+s) = expected_mov[pi[s]]`.
- A frame with `a = b` is automatically rejected (attack A6).
- `local_leaf_sound` concludes `s = U²·u_n`, that `τ` is bijective, `X_i = U·g(q*(τ i))`, and the distance identity. This is the paper's (b).

### 2.5 Theorem `global-soundness` and Lemma `v4-roots` (transport part)
- `flipX` swaps the labels `0 ↔ 1` and maps `x ↦ U − x`. `flipY` maps `y ↦ −y`. `relabel` uses a permutation fixing `0` and `1`.
- `Admissible.flipX/flipY/relabel`, `inBoxes_flipX/flipY` (`IntBox.flipX = ⟨U−xHi, U−xLo, ·,·⟩`), `GridEquiv` with `.trans`, and `IsFrameOf.of_gridEquiv` together provide the paper's transport part.
- The proof of `global_soundness` (`Global.lean:760`) follows the paper's two-stage argument line by line: a z0-maximal minimiser lands in an `"L"` leaf, which gives `D² = z` and `≅ S`; then `z0 ≡ 0`, so the cone outcome is impossible for every minimiser.

---

## 3. Closing theorem

**Conclusion over the canonical definitions.** I checked this with `pp.fullNames` (`l3_scratch/Statements.lean`):
```
N101213Core.global_soundness : … →
  Erdos103.minDiam (k + 2) = √z ∧ Erdos103.IsMinimiser (k + 2) (N101213Core.candidateSet S) ∧
  (∀ A, Erdos103.IsMinimiser (k + 2) A → Erdos103.Congruent A (N101213Core.candidateSet S)) ∧
  Erdos103.h (k + 2) = 1
```
`#print Erdos103.h/minDiam/IsMinimiser/Congruent` shows the definitions of `Erdos103/Defs.lean`, which the patch leaves unchanged (§1.4). `global_soundness_of_boxCover` has the same conclusion.

**Joint satisfiability.**
1. `sanity_two` (author, n = 2) compiles. It only exercises the degenerate path: no free points, `FrameIdentified` with `τ = id`, and no Lemma 3.1.
2. **Added by me:** `l3_scratch/LocalLeafInstance.lean` proves `theorem three_via_local_leaf : minDiam 3 = 1 ∧ h 3 = 1`.
   - It instantiates **`global_soundness_of_boxCover`** at n = 3, U = 1000, z = 1, with S the equilateral triangle `(0,0), (1,0), (1/2, √3/2)`.
   - The cover is the identity or `flipY`, into one leaf box `⟨500,500,866,867⟩`.
   - That box is closed by **`boxClosed_local`** with a genuine Lemma 3.1 certificate: 4 edges, `R = 1/2`, `W = 10⁴`. `Frame31.check` and `localCheck` are discharged by `decide +kernel`. The exact real frame is shown to lie in the enclosure through `√3` bounds.
   - Axioms: `[propext, Classical.choice, Quot.sound]`.
   - This shows the hypotheses are jointly satisfiable in a non-degenerate case and that an `"L"` leaf really yields `FrameIdentified`.
3. **Non-vacuity of `hcover`.** In `l3_scratch/Adversarial.lean`, `hcover_refutable_wrong_z` proves `¬ hcover` at n = 2 with the wrong `z = 2`. The check point is `s = U²`, where neither `ConeImprovable` nor `FrameIdentified` holds. So `hcover` is a real constraint.

**Dischargeability for the real n = 10, 12, 13 data.**
- `hS1`, `hS2`: Lock 1/3 checks in the reference: unit edges exactly 1, diameter edges exactly z, inactive pairs strictly inside (1, z) or (u, 1). These must still be formalized per n (out of scope), but they are true statements of the right shape.
- `hSact` asks only for at least one unit or diameter partner per vertex. That is weaker than the paper's "min active degree ≥ 3 (so z0(S*) = 0)", and the reference checks `min_active_degree ≥ 3`. Consistent, and it is exactly what the synthesis uses (`hz0S`, `Global.lean:805`).
- `hcover` over **every** `s ≥ U²/z`: every leaf rule is valid uniformly in such `s`.
  - Interval and Farkas leaves and the FBBT steps need only `L ≤ U²/z ≤ s`. The reference certifies `L_n·z_hi.num ≤ U²·z_hi.den`, which gives `L ≤ U²/z_hi ≤ U²/z`.
  - The cone leaf works at any `s` (`le_sMax`).
  - The local leaf gives `s = U²/z`, and otherwise the box is empty for that `s`.
  - The root cover uses only `s ≥ L > Δx² + Δy²` (cell exclusivity) and `s ≤ U²` (lens). So it does not need any a-priori upper bound on `s`.
  - There is no circularity: `hcover` never mentions `minDiam`.
- `FrameIdentified` from an `"L"` leaf: `boxClosed_local` (`Global.lean:667`) produces it, given `hQ`, the anchors, `hunit`/`hdiam`, and `hframe` (`dist² q*_f = dist² S / z` with the **same labels**). The reference's frames are labelled similarity images of the single candidate, which is what the Kronecker RUR guarantees. So `hframe` is satisfiable for each frame `f` by taking `q*_f` as the anchored similarity image of `S`, oriented to match `Q_f`.

No vacuity, hidden circularity, or undischargeable hypothesis was found.

---

## 4. Interface adequacy for the out-of-scope items

| Out-of-scope item | Can it plug into the M2 interface? | Notes |
|---|---|---|
| V4 root cover over sorted cliques (Lock 1/2) | Yes | `flipX/flipY/relabel`, `inBoxes_flipX/flipY/relabel`, `Admissible.*`, `GridEquiv.trans` cover the transport. The cell maps are `IntBox.flipX/flipY` because `U = n_x·Δx` and `n_y·Δy = 2·y_max`. With closed cells, two points of an admissible `X` can never share a cell (`Δx²+Δy² < L ≤ s`), so any choice of a containing cell gives distinct cells. The n = 13 2-sweep pre-filter is expressible by `boxClosed_narrowX/Y` with **separate** up and lower steps, because its lower-trim guard uses post-upper endpoints, plus `boxClosed_of_empty` for its `return False` exits |
| VM / tree induction composing `boxClosed_*` | Yes | The leaf rules match the 0/F/C/L leaves. `boxClosed_split_x/y` matches the reference split (`left[hi]=cut`, `right[lo]=cut` on the propagated box). The reference's 5-sweep updates **both** boxes of a pair from a pre-pair snapshot; the Lean primitives update one box at a time. A faithful replay needs either the InBox-level lemmas `fbbt_narrowX/Y_sound` on the snapshot plus intersection, or sequential steps plus monotonicity via `BoxClosed.of_imp` (sequential Lean results are always ⊆ the reference result). Both work; helper lemmas are recommended (ADV-2, ADV-3) |
| Per-n exact candidate frames with `q* ∈ Q` | Yes | `S` is any real configuration, so it may be noncomputable, e.g. from a Krawczyk existence lemma. Each frame needs `hQ` and `hframe`. `Frame31` stores exact `ℚ` enclosures, so the reference's `RatBox` data can be loaded verbatim |
| Cutoff `L ≤ U²/z` | Yes | Hypothesis form `(L : ℝ) ≤ U²/z` in every rule that needs it |
| Kernel-scale evaluation of `Frame31.check` | Feasible, with the caveats in ADV-4 | Plain `decide` cannot reduce the checks (stuck on `Rat` normalization). `decide +kernel` works and adds no axioms. Synthetic n = 13-sized run (`l3_scratch/ScaleKernel.lean`: 13 points, 24 edges, 10⁻⁴⁰-denominator enclosures, `W = 10¹²`, random weights): kernel evaluation of all 44 values `E_v + R·qw/W` took **26.3 s wall (18.6 s user)**; `#eval` took 6 s. Per-frame cost is therefore fine. A full tree replay (~10⁵ roots) is a separate, untested engineering question |

No interface change is required.

---

## 5. Adversarial spot checks (`l3_scratch/Adversarial.lean`, `l3_scratch/LocalLeafInstance.lean`)

All examples compile with exit 0. A negative-control copy (`AdversarialControl.lean`) asserts two false claims and fails on both, as it should, which shows the checks are really evaluated.

| # | Attack | Outcome |
|---|---|---|
| A1 | Farkas row with `i = j` (lower secant on `(0,0)`). On its own its inequality `rhs = −wL < 0 = boxMin` would refute **every** box | `decide (farkasRhs … < boxMin …) = true`, but `farkasCheck … = false`: the `i ≠ j` guard (`Farkas.lean:181`) rejects it. Empty Farkas list: `false` |
| A2 | Cone direction `h = 0` on the anchored box | `coneCheck 10 B 0 0 0 = false` and `… 1 0 0 = false`; also `false` on an n = 3 box. Non-anchor `a = 2`: `false`. Positive control `h = (1,1)` on `X₂ = (6,8)`: `true` |
| A3 | Frame with `R = 1` (and `R = 0`) | `Frame31.check = false` for both, while the unmutated toy frame gives `true` (`decide +kernel`). Note: soundness would survive even without the `R < 1` test (ADV-9) |
| A4 | `τ` not a bijection (`![0,1,1]`, `![0,0,2]`), anchors not swapped under `sx = 1`, `U = 0`, box farther than `R_f` | `localCheck = false` in every case. Positive controls `(sx,sy) = (0,0)` and `(1,1)` with the correct swap: `true` |
| A5 | Empty edge list; all-diameter edge list (no scale recovery); weights too small | `Frame31.check = false` in all three cases |
| A6 | Frame with `a = b` | `∀ τ, localCheck … = false`, proved by `decide +kernel` over all 27 maps |
| A7 | Wrong `z` in the closing theorem | `hcover_refutable_wrong_z`: `hcover` is provably false, so the wrong conclusion cannot be derived |
| A8 | Negative FBBT upper witness `u < 0` | Excluded: the hypothesis `0 ≤ u` (`Interval.lean:356`) is required |
| A9 | Degenerate unit edge `i = j` in a frame | Excluded by hypotheses: `hunit` would force `u_n = 0`, contradicting `hun : 0 < u_n` (`local_leaf_sound`) and `1/z > 0` (`boxClosed_local`) |

---

## BLOCKERS

None.

## ADVISORIES

1. **Acceptance supersets that are still sound.** These are not defects; they are listed so the VM author does not rely on them.
   - `coneCheckS` (`Cone.lean:138`) does not require `(hx,hy) ≠ 0` or point anchor boxes.
   - `farkasCheck` (`Farkas.lean:180`) does not require `w > 0`, `i < j`, or a non-empty list.
   - `Frame31.check` (`Lemma31.lean:523`) does not check that `edges` equals `U(S) ∪ D(S)∖{(a,b)}`, that anchor enclosures are points, or that no unit edge equals the anchor pair.
   - In each case the reference rejects inputs that Lean accepts, but Lean's acceptance is either vacuous on boxes containing admissible configurations, or covered by the proved theorem through its use-site hypotheses (`hQ`, `hunit`, `hdiam`, `hframe`).
2. **FBBT composition order** (`Interval.lean:226–242`, `Global.lean:701–725`). The reference's `propagate_5sweep_flat` narrows both boxes of a pair from the pre-pair snapshot. `sweep_row_2sweep_flat` applies the lower trim with **post**-upper endpoints. `narrow1` guards with pre-upper endpoints and updates one box at a time. Every behaviour is reproducible, as described in §4, but the VM must handle it. Recommend adding:
   - (i) `BoxClosed.mono` stated for box inclusion (`∀ i, B' i ⊆ B i`);
   - (ii) a pair-simultaneous narrowing lemma mirroring one inner step of `propagate_5sweep_flat`.
3. No `boxClosed_*` wrapper exists for `interval_leaf_reach1_x/y` (`Interval.lean:148,154`). It is trivial through `boxClosed_of_empty`.
4. **Kernel evaluation.**
   - `decide` fails on `Frame31.check` and `localCheck`: reduction gets stuck in `Rat` normalization. Use `decide +kernel`, which is axiom-free, or reflection.
   - `resBound` (`Lemma31.lean:459`) evaluates `colIv` twice per coordinate, and `maxAbsQ` repeats its arguments up to 3 times. Computing each column interval once would reduce kernel cost.
   - Real enclosures for frames `f ≥ 1` come from interval products and may carry much larger denominators than my 10⁻⁴⁰ synthetic data.
   - The weight field `wt : Fin n → Bool → Bool → List ℕ` needs a table lookup (I used `List.getD`).
   - Tree-scale replay is untested.
5. `hSact` (`Global.lean:764`) is deliberately weaker than the paper's "min active degree ≥ 3". This is fine and sufficient. Record in the paper-to-Lean map that only `z0(S*) = 0` is used.
6. `Sanity.lean:23` (n = 2) does not exercise Lemma 3.1 or any box rule. Consider adding an n = 3 instance like `l3_scratch/LocalLeafInstance.lean::three_via_local_leaf` (about 80 lines, standard axioms) as a stronger non-vacuity witness.
7. README "What remains" item 3 is correct and important: `Frame31.check_sound` gives uniqueness near `q*`, not existence. The per-n development must prove `q*_f ∈ Q_f` for the **same** labelled `S` across all frames, which is the Lean counterpart of the Kronecker RUR / single-class check.
8. `ConeImprovable` (`Cone.lean:49`) allows `h = 0`, while the paper requires `h ≠ 0`. This is harmless: the opposite anchor is always a diameter contact, so `h = 0` never satisfies it for an admissible `X`.
9. The `R < 1` and `R > 0` tests in `Frame31.check` are not used by the proof (`Frame31.check_sound` destructs `R < 1` as unused, and `lemma31_real` needs only `0 ≤ R`). This is faithful to the reference, so no action is needed.
10. `FrameIdentified` and `GridEquiv` are distance-matrix statements, and congruence is recovered through `Congruence.lean`. This is correct, but the paper's "isometric `V₄`-image" wording maps to `GridEquiv` plus `Admissible`. Mention it in the paper-to-Lean map.
11. The packet's `lakefile.toml` is a trimmed copy (`defaultTargets = ["N101213Core"]`, no `Solution`/`N11Gate2` libs). The real-lakefile delta in the patch is exactly the 3 added lines. Informational.
12. `README_M2.md` lines 19, 26 and 307 exceed 120 characters. This is markdown only; every Lean line is ≤ 102 characters.

---

## Commands run (key outputs)

```
lake build N101213Core                                   → Build completed successfully (5050 jobs). exit 0
grep -nwE "<forbidden tokens>" N101213Core/*.lean        → no hits
python3 line/length scan                                  → Lean max 102 chars/line, max 859 lines/file
git apply (patch → l3_scratch/patchcheck) ; cmp           → 11/11 MATCH
shasum -a 256 -c LEAN_SHA256.txt                          → 69/69 OK
lake env lean l3_scratch/Axioms.lean                      → 133 #print axioms lines ⊆ standard; env scan: [] non-standard
lake env lean l3_scratch/Statements.lean                  → conclusion over Erdos103.{minDiam,IsMinimiser,Congruent,h}
lake env lean l3_scratch/Adversarial.lean                 → exit 0 (all attacks rejected/excluded)
lake env lean l3_scratch/AdversarialControl.lean          → the two deliberate false claims fail (controls OK);
                                                            'hcover_refutable_wrong_z' depends on axioms: [propext, Classical.choice, Quot.sound]
lake env lean l3_scratch/LocalLeafInstance.lean           → 'Bt_closed' and 'three_via_local_leaf' depend on axioms:
                                                            [propext, Classical.choice, Quot.sound]
python3 -I l3_scratch/gen_scale.py {eval,kernel}; lake env lean l3_scratch/Scale{Eval,Kernel}.lean
                                                          → #eval 6.1 s; decide +kernel 26.3 s wall, exit 0
```

## Appendix A — full `#print axioms` output (`l3_scratch/axioms_out.txt`)

```
'N101213Core.distSq_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.distSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.distSq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.eq_of_distSq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.distSq_smulPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_point_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.zero_ne_one_fin' depends on axioms: [propext]
'N101213Core.Admissible.distSq_anchors' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.ofPlane_toPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.toPlane_ofPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.dist_toPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.dist_toPlane_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.dist_sq_eq_distSq_ofPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gap1_nonneg' depends on axioms: [propext]
'N101213Core.gap1_le_abs_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.abs_sub_le_reach1' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gap1_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sq_le_reach1_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.reach1_nonneg_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gapSq_le_distSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.distSq_le_reachSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_empty_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_empty_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_reach1_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_reach1_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.narrow_upper_1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.narrow_lower_hi_1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.narrow_lower_lo_1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.narrow1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_clampX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_clampY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_narrowX_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_narrowY_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_stepX_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_stepY_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_split_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_split_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_split_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_split_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_secant' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.FarkasEntry.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxMin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sum_farkasCoef_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cast_list_sum_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sq_le_sq_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sq_sub_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Edge.dot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sum_incidence_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cast_nat_list_sum_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.dir_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.lemma31_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.qcoord_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Edge.acoef_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cast_rat_list_sum_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.colSum_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.maxAbsQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.abs_le_maxAbsQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.tgtQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.resL1_le_EvQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.reflPt_reflPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.distSq_reflPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.reflQ_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.localCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.abs_sub_le_of_outward' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.local_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cone_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.le_foldl_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.le_reachSq_of_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.le_sMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.corner_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.coneCheckS_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.coneCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.planeIso_toPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_normalizing_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_isometryEquiv_of_distSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_isometryEquiv_of_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.congruent_image_of_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.eq_of_sq_eq_sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.dist_le_diam_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.diam_image_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.mem_separatedSets_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.one_le_minDiam' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.z0_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.z0_image_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.z0_eq_of_congruent' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.z0_image_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_max_z0' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.GridEquiv.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.GridEquiv.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.IsFrameOf.of_gridEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.IsFrameOf.exists_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_dist_eq_diam_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_perm_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_normalized_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.of_gridEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gridEquiv_flipX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gridEquiv_flipY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gridEquiv_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.flipX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.flipY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_flipX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_flipY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cone_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.FrameIdentified.of_gridEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.frame_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.BoxClosed.of_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_interval_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_interval_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_empty_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_empty_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_farkas' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_split_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_split_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_narrowX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_narrowY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.candidateSet_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.global_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.global_soundness_of_boxCover' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sanity_two' depends on axioms: [propext, Classical.choice, Quot.sound]
N101213Core constants: theorems=252 defs=161 other=18 axioms/opaques declared=[]
constants with non-standard axioms: []
```
