# Structural Anatomy of Finite Multiplicity ($h(n) < \infty$) in `Naveen18888/Erdos-99-Partial`

Read-only primary-source extraction from Palomar Registry entry `PALOMAR-2026-10-16-000010` (`Naveen18888/Erdos-99-Partial`, commit `d2bab08b0fbd5537310ec2e859107bbc042dd64d`, Lean 4 machine-checked). All implications below hold unconditionally for any diameter minimiser $X \subset \mathbb{R}^2$ of cardinality $n \ge 2$ whenever $h(n) < \infty$ (`numOptimalClasses n < ⊤`).

## 1. Release Mechanisms (Each Forces $h(n) = \infty$ via `sqSum` Injectivity)

1. **`false_of_release` (`Core01.lean:6739`):** Any 1-parameter family $F : (0, \delta) \to \text{Finset }\mathbb{R}^2$ of optimal $n$-point sets with `sqSum` injective on $(0, \delta)$ contradicts $h(n) < \infty$.
2. **`exists_diam_partner_of_frontier` (`Core01.lean:6807`):** Every point $x \in X \cap \partial\operatorname{conv}(X)$ (for non-collinear $X$) MUST have a diametral partner $y \in X$ with $d(x,y) = D(n)$. *(Proof: otherwise translate $x$ outward along a supporting normal $\nu$.)*
3. **`pinned_locking` & `pinned_count_of` (`Core01.lean:6948, 7075`):** Fixing all hull vertices $\text{hullVertices}(X)$ leaves NO nonzero first-order non-contracting velocity on the interior $I = X \setminus \text{hullVertices}(X)$. By Farkas/Carathéodory (`finrank_add_one_le_of_cone_trivial`), when $|I| > 0$, the number of unit edges incident to $I$ is at least $2|I| + 1$:
   $$|E_1(X)| - |E_1(\text{hullVertices } X)| \ge 2|I| + 1.$$
4. **`false_of_strict_velocity` (`Core03.lean:1408`):** Any non-constant velocity field $v : X \to \mathbb{R}^2$ with $\langle p - q, v(p) - v(q) \rangle \ge 0$ on all unit edges and either $v(p)=v(q)$ or $\langle p - q, v(p) - v(q) \rangle < 0$ on all diametral pairs contradicts $h(n) < \infty$.
   - **Immediate Corollary (`exists_release_C`, `Core03.lean:1194`):** If $h(n) < \infty$, the unit-distance graph $G_1(X)$ MUST be **connected** (otherwise a proper union of components translates strictly inward on cross-diameters with zero unit-edge obstruction).
5. **`false_of_shore_rotation` (`Core03.lean:1564`):** No proper subset $S \subsetneq X$ without internal diametral pairs can rigidly rotate around a pivot $a$ without contracting cross-boundary unit edges while strictly contracting cross-boundary diametral pairs.
6. **Second-Order Locking (`Core01.lean:7401+`, `hoffman_bound`, `exists_secondOrder_solution`):** Combines Hoffman's linear-inequality error bound with a quadratic implicit-function iteration to lift second-order flexes to true nonlinear curves.

## 2. Global Density & Face-Budget Chain (How Erdős #99 Under $h(n)<\infty$ Closes)

- **Diameter Sandwich (`Core01.lean:6408` + Oler/Folkman–Graham `Core01.lean:4141`):**
  $$D_{\text{Oler}}(n) \le D(n) \le \sqrt{\frac{2\sqrt{3}}{\pi} n}.$$
- **Boundary Bounds (`Core01.lean:570, 2161`):**
  - $|\text{diamPairs}(X)| \le |\text{hullVertices}(X)| \le \pi D(n)$.
- **Triangle-Free Bottleneck (Why Erdős #99 Breaks Under $h(n) < \infty$):**
  - If $X$ has no unit triangle, Euler + planar unit-graph bounds give $|E_1(X)| \le 2n - 2$ (`unitEdges_rhombi_counts`), while `pinned_count_of` forces $|E_1(X)| \ge 2|I| + 1 = 2n - O(\sqrt{n})$, trapping almost all faces as unit rhombi organized into parallel "tracks", whose crossing & shore-rotation releases ultimately force a contradiction for large $n$.
- **Crucial Lesson for Erdős #103 (When Unit Triangles ARE Allowed!):**
  - Once unit equilateral triangles are present (as our $n = 10..20$ probe confirms, e.g., $n=19$ has 12 unit triangles, $n=12$ has 7!), $|E_1(X)|$ can reach $3n - O(\sqrt{n})$, so the simple edge-count squeeze $2n - O(\sqrt{n}) \le |E_1| \le 2n - 2$ **disappears completely**.
  - Any proof of $h(n) \to \infty$ (or $h(n) = \infty$) MUST therefore either exploit a genuine **crystalline-bulk vs. curved-boundary frustration / defect release** (using `false_of_strict_velocity`, `false_of_shore_rotation`, or discrete vacancy swaps under **H5**), OR account for whether rigid isolated optima (`h(n) = 1`) persist infinitely often (**H3**).
