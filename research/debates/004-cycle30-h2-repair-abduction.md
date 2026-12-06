# Debate 004: Post-Audit 006 `n = 11` External B&B Completeness & Closure — Cross-Family Blind Abduction (`I3`)

- Date (UTC): 2026-12-06T23:30Z
- Trigger: `I3.a` — Gate 1B-v2 verifier disagreement and structural non-termination finding in `research/audits/006-cycle30-h2-killtest-l3-audit.md` (`C032`–`C034`, `research/decisions/007-cycle30-option1-h2-verdict.md`).
- Mode: `SEARCH` (cross-family blind abduction + anonymized seeded-shuffle non-author critique).
- Protocol & Isolation (`I2.b`, `I3.b`, `abduction-protocol`):
  - De-anchored Phase-1 brief (`scratch/cycle30_d004_r1_brief.md`, SHA-256 `3374138608ea60be05fa0099d283696a1b0266213a9aa184100f320cc17ba325`) passed mechanical `lint-brief --domain math` with `0` violations (raw `[V]` facts, capabilities, and prior kills only; zero candidate mechanisms, zero file paths, zero Palomar prose).
  - Coordinator frozen independent scratch note (`scratch/cycle30_d004_r1_proposer.md`, SHA-256 `68ed4429af4499f81b9ce3ed84e6bfe222fc73abdcb31050ab57a11a79c328b8`) frozen before dispatching generators.
  - Fresh cross-family generators launched in parallel under strict `0`-tool brief-only isolation (`roles.abductor_a` = `Carbon High`, `roles.abductor_b` = `Astra High`), pooled/anonymized with `seed = 565168648` (`POOL_CLEAN`, `3` cards, `0` redactions, `0` abstentions), cross-examined strictly by non-authors under `0`-tool isolation, and released upon round close.
  - Independent `L3` Verifier (`roles.verifier`): **100% excluded** from this debate (`I2.b`).

## 1. Phase-1 Blind Slates (Unblinded After Phase 2, `seed = 565168648`)

### Card-1 (`Carbon High`, SHA `bfe21b86...`) — Extremal Diameter-Multiplicity WLOG Reduction + Anchor Active-Cone Pruning + Core-Priority Rattler Freeze
- Restrict WLOG to a minimum-diameter-edge-count global minimizer `A* ∈ argmin_{A ∈ Ω(D(11))} m(A)` (guaranteed to exist by compactness and well-ordering of `m(A) ∈ {1..55}`, isometry-invariant so Grid B `y`-flip and `x`-mirror remain zero-loss).
- Prune any box `B` where an anchor `p_a ∈ {(0,0), (U,0)}` admits an integer vector `h ≠ 0` strictly separating all candidate unit neighbors `Cand_U(p_a, B)` (`d_min^2 <= S_max(B) := min_{i<j} d_max^2(B_i, B_j)`) from all candidate diameter neighbors `Cand_D(p_a, B)` (`d_max^2 >= U^2`), eliminating the `m = 7` `(p_11, v_4)` rattler-anchor continuum at macroscopic box width without `isqrt`/division interval wrapping.
- Pair with **Core-Priority Rattler Freeze** (withholding midpoint splits on the 9th unconstrained box whenever 8 free boxes overlap a coarse `B_10*` capture neighborhood and exceed `R_10`) to eliminate the 2D `F_1` pocket-tiling blowup on core-anchored roots.

### Card-2 (`Astra High`, SHA `adb0c8b8...`) — Frame-Independent `Sim(2)` Core Re-Normalization Covering Maximizing-Pair Ties
- For an input box, identify a candidate 10-point subset and cover every surviving maximizing-pair branch `(u, v)`, re-normalizing `(u, v) -> (0,0), (1,0)` via exact rational outward interval bounds on dot products and determinants divided by `‖p_v - p_u‖^2`.
- If every surviving maximizing-pair branch lands inside its certified `B_10*` Lemma 3.1 neighborhood, then under global diameter normalization (`c <= 1`), core separation `>= 1/(z_11* c^2) >= 1/z_11*` forces `c = 1` and `D >= sqrt(z_11*)` using the exact algebraic threshold `1/z_11*` (not relaxed `L_11/U^2`).

### Card-3 (`Carbon High`, SHA `48953108...`) — Intrinsic `E(2)` Moving-Frame 17-Variable Subconfiguration Rigidity
- Augment core-anchored matching with a 1-anchor + 9-free isometric `E(2)` projection (translating a core diameter vertex `p_u` to `(0,0)` and rotating `p_v - p_u` onto `(r, 0)` via exact integer `isqrt` intervals) into the `18 × 17` `E(2)`-reduced `B_10*` Jacobian (`rank 17/17`, positive self-stress) to close the `SO(2)` rotational continuum without dropping `m = 7` configurations, paired with Core-Priority Rattler Freeze.

## 2. Phase-2 Non-Author Checkable Attacks

### Astra High on Card-1 (`SURVIVES conditional`)
- **Sharp checkable catches:**
  1. **Degree-`< 3` shortcut is FALSE for first-order cones:** `p=(0,0), u=(1,0), v=(D,0)` (`D >= 2`) has only 2 contacts (1 unit, 1 diameter) yet admits NO strict first-order separating velocity `h` (requires a 2nd-order curved perturbation along the unit circle). **Fix:** Omit the degree-only shortcut; rely strictly on an explicit certified integer separator `h ≠ 0` verified uniformly over `B`.
  2. **Rigorous arc distance bound needed:** The identity `2(p - u)·(c - p) = |c - u|^2 - 1 - |c - p|^2` requires certifying an exact upper bound (e.g. `|c - p| <= 8/25` across the entire closed `0.106748 rad` arc) rather than using approximate pocket diameter, and converting pointwise margins into uniform box certificates.
  3. **Discriminator tightening:** A single open root at `50,000` leaves does not separate `> 10^8` from `50,001`; full deterministic closure of all `37` roots is the true decisive test.

### Astra High on Card-3 (`SURVIVES conditional`)
- **Sharp checkable catches:**
  1. The lifted `18 × 17` `E(2)` radius `R_iso` does not follow automatically from the 6 normalized `16`-coord frames; must certify the lifted 1D stress kernel, nonlinear remainder, and `isqrt` interval map distortion before assuming `R_iso >= 4e-4`.
  2. `O(arc_angle / R_iso)` counts 1D curve segments, not 18D axis-aligned B&B leaves with transverse contraction.

### Carbon High on Card-2 (`SURVIVES conditional`)
- **Sharp checkable catches:**
  1. **6-Branch Tie + Naive `Sim(2)` Quotient Wrapping (`~8.5×` width loss):** Because `B_10*` has 6 simultaneous diameter edges, all 6 maximizing-pair branches survive around `B_10*`; naive outward division `((p_k - p_u)·b) / ‖b‖^2` inflates box width `~8.5×`, forcing `w <= 1.94e-4` (`3–4` extra halving scales = `35–50` extra splits). Requires centered/mean-value interval bounds if used.
  2. **Unaddressed 2D Pocket Tiling:** Leaving widest-coordinate splitting untouched fails to cure the depth-72 `F_1` tiling blowup already observed on core-anchored roots (`348` local leaves within `B_cap = 5,000`).
  3. **Non-discriminating 0-budget test:** Existence of *some* finite cover of the compact arc is guaranteed a priori by Heine-Borel; only top-down 18D B&B leaf counts discriminate tractability from blowup.

## 3. Coordinator Unblinded Synthesis & Ranking

- **Coordinator Pre-Generation Alignment (`68ed4429...`):** Independently anticipated `Sim(2)` re-normalization + Core-Priority Rattler Freeze and flagged the **30 non-arc open roots** (`D(10)`-slack / competing-basin rival) as the decisive remaining unknown. Carbon High's `Card-1` (`m(A)`-minimality + exact integer Anchor Active-Cone Pruning) strictly dominated the Coordinator's own `Sim(2)` idea by eliminating moving-frame interval wrapping completely.
- **Final Ranking:**
  1. **Rank 1 (Primary — Advance to Sealed `Spec 005 v3`):** **Refined `Card-1`** — `A* ∈ argmin_{A ∈ Ω(D(11))} m(A)` WLOG reduction + exact integer **Anchor Active-Cone Pruning** (omitting the flawed degree-`< 3` shortcut caught by Astra High, certifying explicit integer `h ≠ 0` uniformly over all 4 corners of `Cand_U` and `Cand_D` at `p_0` and `p_1`, preserving exact `1/z_11*` discipline on Lemma 3.1 leaves) + **Core-Priority Rattler Freeze** branching. Directly solves BOTH the 7 non-terminating `(p_11, v_4)` arc roots AND the 2D `F_1` pocket-tiling blowup, with a 4-line Lean-4-formalizable soundness proof and zero `isqrt`/division wrapping.
  2. **Rank 2 (Fallback Only):** Centered-interval `Sim(2)` (`Card-2`) or `17`-variable `E(2)` (`Card-3`) moving-frame subcore rigidity — needed only if `Card-1` leaves any unpruned arc endpoint or if unconditional `B_10*` uniqueness over all `m = 7` configurations is later sought.
  3. **Binding Rival Tested Directly (Zero Knuth Guessing):** Across the **exact `37` remaining open Grid B roots** (`75,753/75,790` already closed in `334,014` exact leaves `[V]`), directly measure exact deterministic closure at `B_cap = 50,000` leaves/root (plus exact certification of `|c - p| <= 8/25` over the entire closed `diam(4)` arc and `0` false exclusions on `m = 6` `B_10*` placements).
