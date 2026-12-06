# Spec 003: Cycle 29 Deductive Lean 4 Blueprint (`Erdos103/SectorPatchSwitch.lean`)

- Version: v1 (supersedes: none)
- Date (UTC): 2026-12-06T04:30Z
- Regime: `deductive` (`domains-math.md`, `I5.b`)
- Question: Under `h(n) < ⊤`, is every `k`-vertex collective free space `F_k(B)` (`2 ≤ |B|`) finite and path-disconnected (with strict collective clearance forcing `h(n) = ⊤`), AND do `k` locally reflection-symmetric chiral mantle patches on a fixed scaffold `B` generate `2^k` exact equal-diameter minimisers yielding unconditional symmetry-breaking `2 ≤ h(n)` and `2^k ≤ M · h(n)`?
- Hypothesis family: `P1_collective_FS` + `H5` (`D_3` antipodally decoupled chiral mantle-sector isomers), selected in `research/decisions/003-cycle29-direction.md`.
- Inputs: Frozen Lean 4 codebase (all 57 existing `Erdos103/*.lean` modules including `PocketSwitchObstructions.lean`, plus `Challenge.lean` and `Solution.lean`).
- Oracle / metric: Lean 4 `v4.36.0` kernel (`lake build Erdos103.SectorPatchSwitch`), `#print axioms`, zero `sorry`, zero `Lean.ofReduceBool` / `native_decide`, zero warnings, zero-line diff on all 57 pre-Cycle-29 `Erdos103/*.lean` modules plus `Challenge.lean` and `Solution.lean`.
- Allowed axioms: `{propext, Classical.choice, Quot.sound}` only.

## Locked Statement Suite (Zero-Amendment Lock, `I5.b`)

All declarations live in new module `Erdos103/SectorPatchSwitch.lean` inside `namespace Erdos103`:

1. **Definition (`collectiveFreeSpace`):**
   ```lean
   def collectiveFreeSpace (B : Finset Plane) (k : ℕ) (D : ℝ) : Set (Fin k → Plane) :=
     {x : Fin k → Plane |
       (∀ i : Fin k, ∀ b ∈ B, 1 ≤ dist (x i) b ∧ dist (x i) b ≤ D) ∧
       (∀ i j : Fin k, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D)}
   ```
2. **Theorem 1 (`finite_collectiveFreeSpace_of_h_lt_top`):**
   ```lean
   theorem finite_collectiveFreeSpace_of_h_lt_top {n k : ℕ}
       (hh : h n < ⊤) {A B : Finset Plane} (hA : IsMinimiser n A)
       (hBA : B ⊆ A) (hcard : B.card + k = n) (hB2 : 2 ≤ B.card) :
       (collectiveFreeSpace B k (minDiam n)).Finite
   ```
3. **Theorem 2 (`not_joinedIn_collectiveFreeSpace_of_h_lt_top`):**
   ```lean
   theorem not_joinedIn_collectiveFreeSpace_of_h_lt_top {n k : ℕ}
       (hh : h n < ⊤) {A B : Finset Plane} (hA : IsMinimiser n A)
       (hBA : B ⊆ A) (hcard : B.card + k = n) (hB2 : 2 ≤ B.card)
       {x₁ x₂ : Fin k → Plane} (hne : x₁ ≠ x₂) :
       ¬ JoinedIn (collectiveFreeSpace B k (minDiam n)) x₁ x₂
   ```
4. **Theorem 3 (`h_eq_top_of_strict_collective_clearance`):**
   ```lean
   theorem h_eq_top_of_strict_collective_clearance {n : ℕ}
       {A S : Finset Plane} (hA : IsMinimiser n A) (hSA : S ⊆ A)
       (hSne : S.Nonempty) (hB2 : 2 ≤ (A \ S).card)
       (hclr : ∀ p ∈ S, ∀ b ∈ A \ S, 1 < dist p b ∧ dist p b < minDiam n) :
       h n = ⊤
   ```
5. **Definitions (`patchState`, `IsSectorPatchFamily`, `HasOrderThreeSymmetry`):**
   ```lean
   noncomputable def patchState (B : Finset Plane) {k : ℕ}
       (P : Fin k → Finset Plane) (σ : Fin k → (Plane ≃ᵢ Plane))
       (ε : Fin k → Bool) : Finset Plane :=
     B ∪ Finset.univ.biUnion fun j => if ε j then (P j).image (σ j) else P j

   structure IsSectorPatchFamily (B : Finset Plane) (k : ℕ) (D : ℝ)
       (P : Fin k → Finset Plane) (σ : Fin k → (Plane ≃ᵢ Plane)) : Prop where
     scaffold_fixed : ∀ j : Fin k, (σ j) '' (B : Set Plane) = (B : Set Plane)
     patch_chiral : ∀ j : Fin k, (P j).image (σ j) ≠ P j
     disjoint_scaffold : ∀ j : Fin k, Disjoint (P j) B
     disjoint_slots : ∀ i j : Fin k, i ≠ j →
       Disjoint (P i ∪ (P i).image (σ i)) (P j ∪ (P j).image (σ j))
     cross_sep : ∀ i j : Fin k, i ≠ j → ∀ (bi bj : Bool),
       ∀ x ∈ (if bi then (P i).image (σ i) else P i),
       ∀ y ∈ (if bj then (P j).image (σ j) else P j),
         1 ≤ dist x y ∧ dist x y ≤ D

   def HasOrderThreeSymmetry (X : Finset Plane) : Prop :=
     ∃ ρ : Plane ≃ᵢ Plane, (∃ x : Plane, ρ x ≠ x) ∧ (∀ x : Plane, ρ (ρ (ρ x)) = x) ∧
       ρ '' (X : Set Plane) = (X : Set Plane)
   ```
6. **Theorem 4 (`isMinimiser_of_sectorPatchSwitch`):**
   ```lean
   theorem isMinimiser_of_sectorPatchSwitch {n k : ℕ} {B : Finset Plane}
       {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
       (hfam : IsSectorPatchFamily B k (minDiam n) P σ)
       (hmin0 : IsMinimiser n (patchState B P σ (fun _ => false)))
       (ε : Fin k → Bool) :
       IsMinimiser n (patchState B P σ ε)
   ```
7. **Theorem 5 (`patchState_injective`):**
   ```lean
   theorem patchState_injective {B : Finset Plane} {k : ℕ} {D : ℝ}
       {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
       (hfam : IsSectorPatchFamily B k D P σ) :
       Function.Injective (patchState B P σ)
   ```
8. **Theorem 6 (`two_le_h_of_orderThree_chiral_sectorSwitch`):**
   ```lean
   theorem two_le_h_of_orderThree_chiral_sectorSwitch {n : ℕ} {A₀ A₁ : Finset Plane}
       (hA₀ : IsMinimiser n A₀) (hA₁ : IsMinimiser n A₁)
       (hsym₀ : HasOrderThreeSymmetry A₀) (hnsym₁ : ¬ HasOrderThreeSymmetry A₁) :
       ¬ Congruent A₀ A₁ ∧ (2 : ℕ∞) ≤ h n
   ```
9. **Theorem 7 (`pow_two_le_mul_h_of_scaffold_stabilizer_bound`):**
   ```lean
   theorem pow_two_le_mul_h_of_scaffold_stabilizer_bound {n k M : ℕ} {B : Finset Plane}
       {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
       (hfam : IsSectorPatchFamily B k (minDiam n) P σ)
       (hmin0 : IsMinimiser n (patchState B P σ (fun _ => false)))
       (G : Finset (Plane ≃ᵢ Plane)) (hGcard : G.card ≤ M)
       (hanchor : ∀ ε₁ ε₂ : Fin k → Bool, ∀ f : Plane ≃ᵢ Plane,
         f '' ((patchState B P σ ε₁ : Finset Plane) : Set Plane) =
           ((patchState B P σ ε₂ : Finset Plane) : Set Plane) → f ∈ G) :
       ((2 ^ k : ℕ) : ℕ∞) ≤ (M : ℕ∞) * h n
   ```

## Gates & Decision Rule
- **PASS:** All 7 theorems compile cleanly via `lake build Erdos103.SectorPatchSwitch` with 0 warnings, 0 `sorry`, 0 `native_decide`, axioms subset of `{propext, Classical.choice, Quot.sound}`, 0-line diff on all 57 pre-Cycle-29 `Erdos103/*.lean` modules + `Challenge.lean` + `Solution.lean`, and independent `L3` verification confirms `statement_amendments = 0`.
- **KILL / AMEND:** Any hypothesis weakening requires an explicit amendment entry in `research/oracle.md` before re-sealing (`I5.b`).
