# Decision 008: Advance Refined `Card-1` (Anchor Active-Cone Pruning + Core-Priority Rattler Freeze) to Sealed `Spec 005 v3`

- Status: accepted (authorized under PI Branch 1 selection; pre-registered execution sealed in `research/specs/005-cycle30-h2-killtest-v3.spec.md`)
- Date (UTC): 2026-12-06T23:32Z
- Trigger: Convergence of cross-family blind abduction `research/debates/004-cycle30-h2-repair-abduction.md` (`seed = 565168648`) following `L3` Audit 006 (`research/audits/006-cycle30-h2-killtest-l3-audit.md`).
- Facts used: `C029`–`C034` (`research/ledger.md`), `research/oracle.md`, `research/audits/006-cycle30-h2-killtest-l3-audit.md`.
- Mechanisms evaluated (`>= 3`):
  - `Card-1` (`Carbon High`, refined by `Astra High` Phase-2 check): `m(A)`-minimality WLOG reduction + exact integer Anchor Active-Cone Pruning (explicit certified integer separator `h ≠ 0`, degree-`< 3` shortcut OMITTED) + Core-Priority Rattler Freeze.
  - `Card-2` (`Astra High`, critiqued by `Carbon High`): `Sim(2)` maximizing-pair interval re-normalization (wrapping ~8.5× unless centered; 2D pocket tiling unaddressed).
  - `Card-3` (`Carbon High`, critiqued by `Astra High`): `17`-variable `E(2)` moving-frame `isqrt` rigidity (`R_iso` uncertified; 18D transverse wrapping).
  - Null/infeasibility rival (`Card-P2` / `Card-1` rival): Non-`B_10*` residual-tail / `D(10)`-slack explosion across the `30` non-arc open roots among the `37` roots remaining open at `B_cap = 5,000`.
- Decision:
  - Execute **`Spec 005 v3`** (sealed before code/run, addressing every `L3` Audit 006 §8 item) implementing **Refined `Card-1`**:
    1. **Stage 3A (0-Budget Mathematical & Soundness Prerequisites):**
       - Certify the exact closed-arc upper bound `|c - p| <= 8/25` over the entire `0.106748 rad` `diam(4)` arc (`[V]` margin `(8/25)^2 < (1 + 0.052310187)^2 - 1`), and verify uniform exact-integer Anchor Active-Cone Pruning on all `41` sampled `(p_11, v_4)` arc placements at box widths `w ∈ {2^-8, 2^-7, 2^-6}` (and across a complete finite interval cover of the closed arc).
       - Verify **zero false exclusions** on all `m = 6` core-anchored `B_10* ∪ {p_11^cert}` and `n = 11` figure (`row["packing"]`) placements, plus exact `n = 9` full-tree verification (`true_our_engine = 27,126` baseline, verifying `0` false exclusions of `S*` under Anchor Active-Cone Pruning on `n = 9`!).
    2. **Stage 3B (Exact Deterministic Closure Test on ALL `37` Open Grid B Roots — Zero Knuth Guessing):**
       - Run the exact integer engine (`propagate_exact` + `matches_rigidity_core` + `anchor_active_cone_prune_exact` + `farkas_prunable_exact` + `Core-Priority Rattler Freeze`) deterministically on ALL `37` open Grid B roots at `B_cap = 50,000` leaves/root (also verifying exact root-set completeness across all `75,790` roots).
       - **PASS (Complete Finite `D(11) & h(11) = ∞` Certificate Ready):** `37/37` open roots close completely with `0` unresolved `w <= 1` boxes, `0` false exclusions, and total forest leaves across all `75,790` roots `<= 10^7` (enabling standalone zero-dependency exact verifier + Lean 4 formalization of the abstract WLOG/cone/rigidity lemmas + `L3` full clean-room verification!).
       - **PARTIAL / DIAGNOSTIC:** All `7/7` arc roots close (`0` non-termination), while `>= 1` non-arc root exceeds `50,000` leaves → inspect deepest surviving boxes to determine competing-basin existence vs compiled C/Rust scaling vs clean `KILL`.
       - **KILL:** Anchor Active-Cone Pruning fails to close the `7` arc roots (or produces a false exclusion) or non-arc roots exhibit `> 10^7` deterministic explosion.
- Exposure impact: `N_DEV` only (`n ∈ {9, 11}`); `N_CONFIRM` untouched (`confirm_peeks = 1/1`, `evaluated_confirm_sizes = []`); zero edits to frozen Lean modules (`S1`–`S4` intact).
- Verification: `Spec 005 v3` sealed via `assay seal --anchor-git` before code execution; all results audited by the unexposed `L3` Verifier (`Claude Code Opus xhigh`).
