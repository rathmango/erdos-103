module

public import Erdos103.Defs
public import N11Gate2.Multiplicity11
public import N11Gate2.N11Root

/-!
# Erdős Problem #103 at `n = 11` — Exact Minimal Diameter & Continuum Multiplicity (Solution)

Complete `sorry`-free Lean 4 proof over standard axioms `{propext, Quot.sound, Classical.choice}`:
1. `erdos103_minDiam_11`: unconditional exact value `Erdos103.minDiam 11 = √z`.
2. `erdos103_h_11`: unconditional continuum multiplicity `Erdos103.h 11 = ⊤`.
-/

namespace N11Gate2

public section

public theorem erdos103_minDiam_11 :
    ∃ z : ℝ,
      9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
      8 ≤ z ∧
      (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
      (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
      z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
      Erdos103.minDiam 11 = Real.sqrt z :=
  (erdos103_n11_of_prefixCovered prefix_root_covered).1

public theorem erdos103_h_11 :
    Erdos103.h 11 = ⊤ :=
  (erdos103_n11_of_prefixCovered prefix_root_covered).2

end

end N11Gate2
