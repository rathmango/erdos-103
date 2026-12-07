# Debate 005: Blind Cross-Family Abduction on Standalone `n = 11` Manuscript Title, Scope & Publication Architecture

- Date (UTC): 2026-12-07T01:23Z
- Protocol: Two-stage blind cross-family abduction (`abduction-protocol` + `AGENTS.md` Rule 1), Mode `SEARCH`
- Phase-1 Brief Lint: `abduction_tool.py lint-brief --domain math` -> `0 violations` (withheld user's working title draft during Phase 1 to prevent anchoring; introduced on equal footing in Stage 2)
- Pooling & Anonymization: `abduction_tool.py pool` -> `POOL_CLEAN`, `seed = 889787863`, `4` cards, `0` redactions
- Unblinding Key (`scratch/cycle30_d005_p2_keymap.json`):
  - **Generator A (Carbon High):** authored `Card-2`, `Card-3`; critiqued `Card-1`, `Card-4`
  - **Generator B (Astra High):** authored `Card-1`, `Card-4`; critiqued `Card-2`, `Card-3`
- Round Workers: both Phase-1/2 generators operated under `0`-tool isolation and were cleanly released after Phase 2.

---

## 1. Raw Verified Facts Sent in Phase 1 (Zero Anchoring)

- Exact `[V]` `n = 11` theorem (`C035`–`C037`): `D(11) = sqrt(z_11*)` (`P_11(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19`, irreducible over `Q, F_5, F_7`, Sturm length 5) and `h(11) = infinity` via exact `Q(z_11*)` core `B_10*` (`12` unit, `6` diam, `27` interior pairs, `7` hull / `3` interior vertices forming `1` unit equilateral triangle `(7,8,9)`, active degrees `[3,4,3,3,4,3,3,5,4,4]`, `d_f = 0`, `|Sym(B_10*)| = 1`) and open rattler disk `B_{1/20}(p_11^cert)` (interval clearances `>= 0.052310187`).
- Complete `[V]` exact proof tree: Grid B (`75,790` canonical roots, `0` unresolved), `877,040` leaves (`281,255` interval, `128,574` cone, `467,159` Farkas, `52` pure-integer Lemma 3.1 across all `6` frames, `801,250` splits, `max_depth = 66`), `22.95 MB` gzipped, `695`-line zero-dependency CPython `-B -I -S` stdlib verifier (`PASS` in ~6 min), clean-room `100%` replay (`0` failures), `138/138` non-exclusion, `10/10` pocket-arc `m: 7 -> 6` descent, `39/39` surgical tamper rejections.
- Honest scope boundary & audit notes: audited proof directly establishes `D(11) = sqrt(z_11*)`, `h(11) = infinity`, and core `B_10*` for `m`-minimal / locally single-anchor `m`-minimal optimizers (not full classification of non-`m`-minimal sets without extra argument); non-blocking O2 notes `sx`/`sy`/`axis`/`nd == 0` use `in (0, 1)` / `== 0`; `|Sym(B_10*)| = 1` proof sits outside verifier script.
- Literature baseline: Bateman–Erdős (`n <= 7`, `h = 1`), Bezdek–Fodor (`n = 8`, `h = infinity`), same-author Paper 1 (Lean 4 `n <= 8`), Huang (2026: `D(9), h(9) = 1`, `n_0 >= 10` for Erdős #99, numerical upper-bound boxes for `10 <= n <= 20`).

---

## 2. Phase-1 Unanchored Blueprints (Unblinded)

| Card | Author | Target Venue | Proposed Title | Core Scope & Packaging |
|---|---|---|---|---|
| **Card-1** | Astra High | *Discrete & Computational Geometry* (`math.MG`/`math.CO`) | *"The Exact Minimum Diameter and Infinitely Many Optimal Eleven-Point Sets: Erdős Problem #103"* | Result-first geometry paper; frozen audited verifier/certificate; restricted `m`-minimal core theorem; explicit paper proof of `|Sym(B_10*)| = 1` & injectivity; 3 figures. |
| **Card-2** | Carbon High | *Discrete & Computational Geometry* (`math.MG`/`math.CO`) | *"Exact Minimum Diameter, Recurrent Continuum Multiplicity, and Optimal Configuration Moduli at $n = 11$ for Erdős Problem #103"* | Adds 1-page **Active-Degree-0 Monotonicity Lemma** + corner check to claim full moduli homeomorphism `Ω(D(11))/E(2) ≅ P̄(B_10*)` (2-disk) + universal triangle `(7,8,9)`; issues `verifier.py` v1.1 (`~735` lines) on frozen tree. |
| **Card-3** | Carbon High | *Math. Comp.* / *Exp. Math.* (`math.MG`/`cs.SC`/`math.CO`) | *"Anchor Active-Cone Pruning for Continuum-Rattler Packings: Exact Solution of Erdős Problem #103 at $n = 11$"* | Methods-first paper framing naive B&B non-termination on rattler pockets (`n = 11, 18, 20`); bit-frozen `695`-line verifier + decoupled `<120`-line `verify_core_algebra.py`; strict `m`-minimal scope. |
| **Card-4** | Astra High | *Experimental Mathematics* (`math.MG`/`math.CO`) | *"Extremal Diameter-Pair Reduction and an Exact Solution for Eleven-Point Planar Diameter Minimization"* | Reduction & replayable-proof paper explaining `m`-minimal exclusion vs. geometric infeasibility; bit-frozen baseline; optional supplementary symmetry checker. |

---

## 3. Phase-2 Non-Author Checkable Critiques

### Astra High critiquing `Card-2` & `Card-3`
- **`Card-2` -> `KILL` as asserted full-moduli / topological-2-disk blueprint, while extracting a valid conditional sub-theorem:**
  - *(i) Active-degree inequality:* Single-anchor contact-deleting move yields **`z_0(A') >= z_0(A) + 1`** (not `=`, because other vertices can also lose their sole active edge — which helps rather than hurts the bound!).
  - *(ii) Valid 1-step core-presence bridge (conditional on leaf-quantifier audit):* If every optimal `A ∈ Ω(D(11))` enters either an `"L"` leaf (giving `B_10* ⊂ A`) or a sound contact-deleting `"C"` leaf (decreasing `m` by `>= 1` and increasing `z_0` by `>= 1`), then finite `m`-descent ends at `A_k ⊃ B_10*` with `z_0(A_k) <= 1` (all core vertices have active degree `>= 3`). Thus `k <= 1`, and if `k = 1`, the unique degree-0 vertex is the moved anchor `a_1`, forcing `A_0 \ {a_0} = A_1 \ {a_1} ≅ B_10*`! **This genuinely extends core presence AND universal presence of equilateral triangle `(7,8,9)` to ALL optimal 11-point sets — with zero corner checks and zero B&B regeneration!**
  - *(iii) Core presence != full boundary injectivity:* `p ↦ [B_10* ∪ {p}]` is surjective from `P̄(B_10*)` and injective on interior & `deg <= 2` boundary points, but `deg >= 3` boundary corners (like `p_H`) would require separate replacement checks before claiming a homeomorphism on all of `P̄(B_10*)`.
  - *(iv) Closed pocket != automatic topological 2-disk:* Not proved connected, simply connected, or Jordan-bounded — **drop any 2-disk topology claim**.
- **`Card-3` -> `SURVIVES` conditional on deleting overclaims:**
  - Finite failed descents (`41/41` hitting `w <= 1` at depths `253–298`) prove failure of one specific core-only baseline, NOT a universal "divergence theorem" over all anchored B&B algorithms.
  - Delete any claim that the method "resolves `n = 18, 20`" (label as open future directions only).

### Carbon High critiquing `Card-1` & `Card-4`
- **`Card-1` -> `SURVIVES` conditional on:**
  - Explaining `m`-minimal scoping visually with a zoomed pocket-boundary-arc + anchor-cone figure (so `m`-minimality does not look like an arbitrary proof artifact to *DCG* referees), OR deductively upgrading core presence via the 1-step active-degree-0 lemma.
  - Providing an inspectable paper proof of `|Sym(B_10*)| = 1` (noting `v_7` is unique of degree 5 and `(7,8,9)` is the unique unit equilateral triangle) and documenting JSON type cleanliness for Audit 007 O2.
  - Fixing the incomplete title T1 (omits "planar" and "unit-separated").
  - *(Coordinator factual clarification on Carbon High's brief-only assumption: `verify_n11_certificate.py` `d856fec6...` ALREADY verifies `P_11` irreducibility, Sturm isolation, exact `L_11`, all 45 pairs of `B_10*` in `Q[z]/(P_11)`, AND outward-interval clearances of `B_{1/20}(p_11^cert)`! Only `|Sym(B_10*)| = 1` sat outside the verifier.)*
- **`Card-4` -> `SURVIVES` conditional on:**
  - Explicitly proving scale-free active-cone capture (`U^2 / D(11)^2 <= S_max(B)` for arbitrary unknown `D(11) <= sqrt(z_11*)`, avoiding any circularity).
  - Including the concrete `7`-root / depth `253–298` core-only failure motivation and replacing T4 (which omits both "unit-separated" and multiplicity `h(11) = infinity`).

---

## 4. Stage-2 Title Cross-Examination (`T1`–`T5` on Equal Footing)

Both generators independently evaluated T1–T4 plus the user's withheld draft **T5** (*"The Minimum Diameter of Eleven Planar Points and the Infinite Multiplicity of Optimal Configurations"*):
- **Unanimous rejection of T1–T4 as primary title:** T1–T3 omit "planar" and/or "unit-separated"; T2 overclaims "Recurrent" + "Moduli" and embeds `$n = 11$`; T3 leads with solver jargon and invites plural-`n` referee pushback; T4 omits both "unit-separated" and `h(11) = infinity`.
- **Unanimous praise + exact surgical fix for T5:** Both generators identified **T5** as having the cleanest classical discrete-geometry cadence, and BOTH independently identified the exact same mathematical gap: omitting **"Unit-Separated"** (without a lower distance bound, minimum diameter is trivially `0`).
- **Two converged top title recommendations:**
  - **Astra High top pick (10 words, ultra-crisp, zero colons/IDs):**
    > *"Minimum Diameter and Infinite Multiplicity for Eleven Unit-Separated Planar Points"*
    *(Identify Erdős Problem #103 in the abstract.)*
  - **Carbon High top pick (14 words, explicitly indexed to Erdős #103 & continuum):**
    > *"Exact Minimum Diameter and Continuum Multiplicity of Eleven Unit-Separated Planar Points: Erdős Problem #103"*
  - **Hybrid T5-faithful variant (13–14 words, closest to user's original phrasing):**
    > *"The Minimum Diameter of Eleven Unit-Separated Planar Points and Continuum Multiplicity"* (or with *": Erdős Problem #103"*).

---

## 5. Immediate 0-Budget Verification Checks Executed Post-Debate

1. **Pure 3-Line Graph-Theoretic Proof of `|Sym(B_10*)| = 1` (Zero Coordinate Arithmetic Required!):**
   From the `verify_n11_certificate.py`-certified contact graph of `B_10*`:
   - `v_7` is the unique vertex of unit degree `5` (`unit_nbrs = [3,5,6,8,9]`), so every `φ ∈ Sym(B_10*)` fixes `v_7`.
   - `v_8` and `v_9` are the only two vertices of unit degree `4`. Outside `{v_7, v_8, v_9}`, `v_8`'s unit neighbors `{v_0, v_4}` have diameter degrees `{2, 2}`, whereas `v_9`'s unit neighbors `{v_1, v_2}` have diameter degrees `{3, 1}`. Hence `φ` fixes `v_8` and `v_9`.
   - Since `{v_7, v_8, v_9}` forms a unit equilateral triangle (non-collinear), `φ = id`. Thus `|Sym(B_10*)| = 1` unconditionally in 3 lines!
2. **JSON Literal Type Scan on Frozen `n11_certificate.json.gz` (`7daa2ece...`):**
   - `bad = {'sx': 0, 'sy': 0, 'axis': 0, 'nd0': 0}` — **100% of fields are exact JSON integers** (`0` booleans, `0` floats), neutralizing Audit 007 O2 without touching a single byte of the audited verifier or certificate!
3. **Status of Active-Degree-0 Monotonicity Extension (Full Core-Presence + Universal Triangle Corollary):**
   - Currently **`[U]`** pending an independent `L3` deductive audit verifying that every component of `verify_n11_certificate.py` (`Grid B`, `propagate`, `"F"`, `"C"`, `"L"`) applies without `m`-minimality to arbitrary `A ∈ Ω(D(11))`, yielding the 1-step descent `z_0(A') >= z_0(A) + 1` -> `A ≅ B_10* ∪ {p}` and universal unit equilateral triangle `(7,8,9)` (Erdős #99 contrast with `n = 9`).
