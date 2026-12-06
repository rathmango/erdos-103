# Spec 001: Cycle 28 Deductive Lean 4 Blueprint (`Erdos103/PocketSwitchObstructions.lean`)

- Version: v1 (supersedes: none)
- Date (UTC): 2026-12-06T01:42Z
- Regime: `deductive` (`domains-math.md`, `I5.b`)
- Question: Under `h(n) < ⊤` (`n ≥ 3`), is the single-vertex free space `F(A \ {p})` necessarily finite, path-disconnected, open-segment obstructed, subunit/antipodal dichotomous, and subject to the sharp `√3 < dist b₁ b₂` crossing-bridge threshold?
- Hypothesis family: `H2` (Single-vertex pocket-switch obstructions under `h(n) < ⊤`, selected in `research/decisions/001-cycle28-direction.md`).
- Inputs: Frozen Lean 4 codebase (`Erdos103/Defs.lean`, `Erdos103/Tensegrity2.lean`, `Erdos103/NearPlanarityAndHarborthStability.lean`, `Challenge.lean`, `Solution.lean`).
- Oracle / metric: Lean 4 `v4.36.0` kernel (`lake build Erdos103.PocketSwitchObstructions`), `#print axioms`, zero `sorry`, zero `Lean.ofReduceBool` / `native_decide`, zero-line diff on all 56 pre-Cycle-28 `Erdos103/*.lean` modules plus `Challenge.lean` and `Solution.lean`.
- Allowed axioms: `{propext, Classical.choice, Quot.sound}` only.

## Locked Statement Suite (Zero-Amendment Lock, `I5.b`)

All declarations live in new module `Erdos103/PocketSwitchObstructions.lean` inside `namespace Erdos103`:

1. **Definition (`singleVertexFreeSpace`):**
   ```lean
   def singleVertexFreeSpace (B : Finset Plane) (D : ℝ) : Set Plane :=
     {x : Plane | (∀ b ∈ B, 1 ≤ dist x b) ∧ (∀ b ∈ B, dist x b ≤ D)}
   ```
2. **Theorem 1 (`finite_singleVertexFreeSpace_of_h_lt_top`):**
   ```lean
   theorem finite_singleVertexFreeSpace_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
       (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A) :
       (singleVertexFreeSpace (A.erase p) (minDiam n)).Finite
   ```
3. **Theorem 2 (`not_joinedIn_singleVertexFreeSpace_of_h_lt_top`):**
   ```lean
   theorem not_joinedIn_singleVertexFreeSpace_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
       (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
       {p₁ p₂ : Plane} (hp₁ : p₁ ∈ singleVertexFreeSpace (A.erase p) (minDiam n))
       (hp₂ : p₂ ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) (hne : p₁ ≠ p₂) :
       ¬ JoinedIn (singleVertexFreeSpace (A.erase p) (minDiam n)) p₁ p₂
   ```
4. **Theorem 3 (`exists_openSegment_lt_one_of_h_lt_top`):**
   ```lean
   theorem exists_openSegment_lt_one_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
       (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
       {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) (hne : p' ≠ p) :
       ∃ b ∈ A.erase p, ∃ x ∈ openSegment ℝ p p', dist x b < 1
   ```
5. **Theorem 4 (`dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace`):**
   ```lean
   theorem dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace {n : ℕ} (hn : 3 ≤ n)
       (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
       {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) :
       dist p p' < 1 ∨ minDiam n < dist p p'
   ```
6. **Theorem 5 (`dist_lt_one_of_mem_convexHull_erase`):**
   ```lean
   theorem dist_lt_one_of_mem_convexHull_erase {n : ℕ} (hn : 3 ≤ n)
       (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
       (hconv : p ∈ convexHull ℝ (A.erase p : Set Plane))
       {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) :
       dist p p' < 1
   ```
7. **Theorem 6 (`four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter`):**
   ```lean
   theorem four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter {p₁ q₁ p₂ q₂ : Plane}
       (h12 : 1 ≤ dist p₁ p₂) (h22 : 1 ≤ dist q₁ q₂)
       (h1q : 1 ≤ dist p₁ q₂) (hq2 : 1 ≤ dist q₁ p₂)
       (hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty) :
       4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2
   ```
8. **Theorem 7 (`sqrt_three_lt_dist_of_crossing_pocket_bridge`):**
   ```lean
   theorem sqrt_three_lt_dist_of_crossing_pocket_bridge {B : Finset Plane} {D : ℝ}
       {p p' b₁ b₂ : Plane}
       (hp : p ∈ singleVertexFreeSpace B D) (hp' : p' ∈ singleVertexFreeSpace B D)
       (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hlt : dist p p' < 1)
       (hinter : (segment ℝ p p' ∩ segment ℝ b₁ b₂).Nonempty) :
       Real.sqrt 3 < dist b₁ b₂
   ```

## Gates & Decision Rule

- **PASS:** All 7 theorems compile cleanly via `lake build Erdos103.PocketSwitchObstructions` with `0` `sorry`, axioms subset of `{propext, Classical.choice, Quot.sound}`, `0`-line diff on all 56 pre-Cycle-28 `Erdos103/*.lean` modules + `Challenge.lean` + `Solution.lean`, and independent `L3` verification (`research/audits/001-cycle28-l3-audit.md`) confirms exact match against this locked spec (`statement_amendments = 0`).
- **KILL / AMEND:** Any theorem requiring a hypothesis weakening triggers an explicit logged amendment in `research/oracle.md` before re-sealing (`I5.b`).
- **Unknown handling (`I6`):** None (deductive binary verification).
