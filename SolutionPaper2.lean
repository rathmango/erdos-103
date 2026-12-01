module

public import Erdos103

@[expose] public section

namespace Erdos103.Paper2

open BezdekFodor8 (extremePts cyclicNext)

def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

theorem card_le_sharp_oler {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hm : 3 ≤ m) (v : Fin m → Plane)
    (v_mem : ∀ i, v i ∈ extremePts A)
    (v_inj : Function.Injective v)
    (v_surj : ∀ x ∈ extremePts A, ∃ i, v i = x)
    (det_edge_pos : ∀ i : Fin m,
      0 < det2 (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i) - v i)
               (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm)
                    (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)) -
                v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)))
    (support_nonneg : ∀ i : Fin m, ∀ p ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      0 ≤ det2 (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i) - v i) (p - v i))
    (perim_le : ∀ D : ℝ, 0 ≤ D → (∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) →
      ∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)) ≤
        2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ)))) :
    (A.card : ℝ) ≤
      (2 / Real.sqrt 3) *
        (∑ k : Fin (m - 2),
          det2 (v ⟨k.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 1)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) (m - 2))
                    (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hm)).le)⟩ -
                v ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩)
               (v ⟨k.1 + 2, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
                  (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hm)).le⟩ -
                v ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩) / 2) +
      (1 / 2) *
        (∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i))) + 1 :=
  Erdos103.SharpOler.card_le_sharp_oler hsep
    ⟨hm, v, v_mem, v_inj, v_surj, det_edge_pos, support_nonneg, perim_le⟩

theorem secondOrderDefect_le_sqrt3_div_two_add_inv {n : ℕ} (hn : 3 ≤ n) :
    (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) ≤
      Real.sqrt 3 / 2 + 3 / (16 * minDiam n) :=
  Erdos103.SharpOler.secondOrderDefect_le_sqrt3_div_two_add_inv hn

theorem eventually_secondOrderDefect_lt_sqrt3_div_two_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) < Real.sqrt 3 / 2 + ε :=
  Erdos103.SharpOler.eventually_secondOrderDefect_lt_sqrt3_div_two_add hε

theorem zero_le_secondOrderDefect (n : ℕ) :
    0 ≤ (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) :=
  Erdos103.zero_le_secondOrderDefect n

theorem secondOrderDefect_le_eleven_tenths (n : ℕ) :
    (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) ≤ 11 / 10 :=
  Erdos103.secondOrderDefect_le_eleven_tenths n

theorem eventually_secondOrderDefect_ge :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (1 / 100000 : ℝ) ≤ (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) :=
  Erdos103.eventually_secondOrderDefect_ge

theorem eventually_uniform_lattice_configSecondOrderDefect_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₁ v₂ : Plane),
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
      ∀ S : Finset Plane, S.card = n → (S : Set Plane) ⊆ planarLattice v₁ v₂ →
        (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (S.card : ℝ)) - Metric.diam (S : Set Plane)) < ε :=
  Erdos103.eventually_uniform_lattice_configSecondOrderDefect_lt hε

end Erdos103.Paper2
