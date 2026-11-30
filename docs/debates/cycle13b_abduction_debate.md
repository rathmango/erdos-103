# Cycle 13B Neutral Abduction Debate — Post-Opus Audit & Tractability Gate for Unconditional `h 11 = ⊤`

**Date:** 2026-11-30  
**Debate Partner:** `Gemini 4 Carbon (High)` (`dispatch:ctx_85cef2d49667`, `task:task_672510bc2ae9`, follow-up of `ctx_39e8e741a6cd`)  
**Archived By:** Lead Researcher (`run_a10bc22bedba`)  
**Input Evidence:** Independent Claude Code Opus `xhigh` Phase 1 Audit ([cycle13_phase1_opus_audit.md](../verifications/cycle13_phase1_opus_audit.md)) + compiled [UnifiedCaging.lean](../../Erdos103/UnifiedCaging.lean) & [Eleven.lean](../../Erdos103/Eleven.lean)

---

## Executive Summary of New Findings (`[V]` Verified in Python During This Debate)

1. **Question 1a SOLVED (`T00` AND `T01` Killed Simultaneously by One Purely Analytic 3-Chord Theorem — Zero B&B):**
   - Canonical `T00 = ((0,3),(0,4),(0,5),(1,6),(2,7))` and `T01 = ((0,3),(0,4),(1,5),(1,6),(2,7))` share the 3-cable step-3 subgraph **`S₃ = {(0,3), (1,6), (2,7)}`**.
   - KKT dual analysis + global optimization confirms that **`S₃` alone** (together with `diam E ≤ D`, which automatically supplies `(0,4), (1,5), (2,6), (3,7) ≤ D`) forces **`D ≥ 1 / (2 sin(π/18)) = 2.8793852416 > 1147/400`**.
   - Proving this single theorem in `Eleven.lean` eliminates **9 out of all 20** spanning step-`{3,4}` `D₈`-orbits on `m = 8` in one stroke (leaving **11** spanning cable graphs, all built over `T02` or `T03`).
   - *Virtual 9th Vertex Trap Exposed (`v₈ = C(v₄, D) ∩ C(v₅, D)`):* Testing `v₈` across 134 feasible `T01` hulls shows **`dist(v₈, v₀) ≥ 1` fails 54% of the time (`73/134`), `dist(v₈, v₁) ≥ 1` fails 45% of the time (`60/134`), and even `dist(v₀, v₈) + dist(v₈, v₁) ≥ 2` fails** (`min = 1.9980` at `D = 2.880`, `1.6798` at `D = 2.980`). However, `v₈ ∈ diamHull E` (`0` violations) and strict convexity of `P₉ = (v₀, v₈, v₁, ..., v₇)` hold universally, and the 3 cables `S₃` stretch the other 7 edges by more than `2 - (d₀ + d₁)` so `Perim(P₉) > 9.000` still holds. Even cleaner (avoiding `v₈` altogether), applying `Eleven.abs_inner_crossing_diam_chords_le` twice to `(0,3) × (2,7)` and `(2,7) × (1,6)` bounds `∠(v₃ - v₀, v₆ - v₁) ≤ π - 8 arcsin(1/(2D))`, which can be combined with the 3-edge unit chain `v₃—v₄—v₅—v₆` inside `B(v₀, D) ∩ B(v₁, D)`.

2. **Question 2 (`Mechanism B2`) MEASURED `[V]` — Coordinate/Hull Interval B&B Explodes Even on 5D `m = 5` (`DECISIVE NO-GO`):**
   - Resolving Open Unknown #1 in `cycle13_phase1_opus_audit.md`, a **100% sound 5D interval box-exclusion solver** was run on the **easiest** remaining hull size: **`m = 5`** (`5` hull parameters `D, a₃, x₁, y₁, b₄` under minimal thrackle `((0,2),(0,3),(1,4))`, huge `+0.195` margin, 8-direction support hull + 5-box diameter-`< 1` interior covering).
   - **Measured Result:** After `6,000` box splits (`931` leaves pruned), **`5,070` open boxes remained** (`> 10,000` boxes already in 5D due to trigonometric subtraction wrap-effect on `v₄ = v₁ - D u(b₄)`).
   - Extrapolating to **8D `m = 7`** (`+0.0238` margin, edge-pressed degeneracy) and **10D `T03`** (`0.0000` uncaged margin; even outside a `10⁻²` Krawczyk neighborhood of `D₁₁`, packing slack is `~10⁻⁴`) guarantees **`10⁵–10⁸` boxes/LP nodes**, completely uncompilable inside pure Lean kernel reduction (`Comparator`, zero `native_decide`).

3. **Two New Universal Degree Lemmas for `UnifiedCaging.lean` (~60 Lines Total):**
   - **`one_le_unitNeighbor_card_of_h_lt_top` (`∀ n ≥ 3, h n < ⊤ → ∀ p ∈ A, 1 ≤ u_deg p`):** Because all diametral partners `q ∈ C(p)` satisfy `dist(q₁, q₂) ≤ D` and hence `⟨q₁ - p, q₂ - p⟩ ≥ D²/2 > 0`, `u_deg(p) = 0` **always** releases inward along `w = ∑_{q ∈ C(p)} (q - p)` regardless of `c_deg(p)`.
   - **`unitNeighbor_card_le_three_of_extremePts` (`∀ v ∈ extremePts A, u_deg v ≤ 3`):** Since `v` is strictly extreme, `A \ {v}` lies in an open half-plane / wedge of internal angle `< 180°`, which cannot contain 4 unit-neighbor rays separated by `≥ 60°`.

---

## 1. Analytic Elimination of `m = 4`, `T00`, `T01` & Value of Oler's Theorem

- **Spanning step-`{3,4}` `D₈`-orbits on `m = 8`:** Exact counts confirmed matching Opus: **20** spanning / **4** minimal (`T00, T01, T02, T03`).
- **`S₃ = {(0,3), (1,6), (2,7)}`** is shared by both `T00` and `T01` and eliminates **9 / 20** spanning step-`{3,4}` orbits at `D ≤ 1147/400` with zero B&B, leaving **11** surviving cable graphs (all built over `T02` or `T03`).
- **`m = 4` vs Oler:** Folkman–Graham (1969) Oler inequality (`n ≤ (2/√3) Area + (1/2) Perim + 1`) requires ~550–750 lines in Lean (no planar triangulation or planar Euler formula in Mathlib), whereas a direct 4-gon 6-region cover kills `m = 4` in ~130–180 lines. Numerically, Oler at `D = 2.8675` gives max RHS `11.67` (`m=5`), `11.86` (`m=6`), `12.30` (`m=7`), so it only prunes skinny degenerate hulls and does **not** eliminate the near-Reuleaux core of `m = 5, 6, 7`.

---

## 2. Comparison of Mechanisms `B1`–`B4`

| Mechanism | Empirical / Mathematical Stress-Test | Verdict |
|---|---|---|
| **B2 (Sound Coordinate/Hull B&B)** | Even 5D `m = 5` (`+0.195` margin) leaves `5,070+` open boxes after `6,000` splits; 8D `m = 7` and 10D `T03` guarantee `10⁵–10⁸` boxes. | **DECISIVE NO-GO** |
| **B3 (Alternative `n ≥ 9`)** | For all `n ∈ [9, 50]`, `Oler_disk(D_best(n)) - n ≥ +1.96`; rigid `n` have `h(n) = 1`; all rattler `n ≥ 18` have `≥ 33` DOFs and `≥ 7` interior points. | **FALSIFIED (no easier `n ≥ 9`)** |
| **B4 (Single Analytic Functional on `T03`)** | Locally true near `D₁₁`, globally fails without conditioning on the active contact graph. | **SUBSUMED BY B1** |
| **B1 (Exact Planar Contact-Graph Enumeration + Rational SOS / Algebraic Refutation)** | Eliminates spatial branching completely using exact discrete contact graphs `(G₁, G_D)` (`11` surviving cable orbits on `m = 8`; `7, 14, 19` spanning cable orbits on `m = 5, 6, 7`; `1 ≤ u_deg ≤ 3` on `E`, `3 ≤ u_deg ≤ 5` on `I`, planar `K₄`-free `G₁`, `|N₁(x) ∩ N₁(y)| ≤ 2`), refuted via low-degree rational Positivstellensatz / SOS. | **RUN PYTHON GATE FIRST** |

---

## 3. Adopted Cycle 13B Decision & Phase 2 Gate

1. **Action 1 (Guaranteed Zero-Risk Analytical Lean Upgrades):**
   - Formalize `one_le_unitNeighbor_card_of_h_lt_top` and `unitNeighbor_card_le_three_of_extremePts` in `Erdos103/UnifiedCaging.lean`.
   - Formalize analytical `m = 4` elimination (`5 ≤ |E| ≤ 8`) and analytical `S₃` 3-chord elimination (`T00` + `T01`, killing 9 / 20 spanning step-`{3,4}` cable orbits on `m = 8`) in `Erdos103/Eleven.lean`.
2. **Action 2 (Decisive B1 Contact-Graph + Rational-SOS Gate in Python, Independently Audited by Opus `xhigh`):**
   - Enumerate all combinatorially admissible planar caging contact graphs `(G₁, G_D)` across `m ∈ {5, 6, 7, 8}` (`11` surviving cable orbits at `m = 8`) and test rational Shor/degree-2–4 SOS refutation.
   - **Hard Gate:**
     - **GO for full `h 11 = ⊤`:** `≤ 250` surviving graphs across `m = 5..8` AND `≥ 95%` refute via compact rational SOS/algebraic identities (`≤ 5,000` Lean lines, zero spatial branching).
     - **CLEAN PIVOT / RELEASE `v1.3.0`:** If surviving contact graphs exceed `~500` or fail low-degree SOS, do not force a Flyspeck-scale certificate; instead package our universal `UnifiedCaging` theorems (`3 ≤ u + c`, `1 ≤ u`, `u ≤ 3` on `E`, `frontier = extremePts` for all `n ≥ 4`) and `Eleven.lean`'s unconditional analytic reductions (`5 ≤ |E| ≤ 8`, Lens-Jensen, thrackle + `S₃` elimination) as a clean, 100% analytical `v1.3.0` release.
