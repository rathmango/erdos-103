# Debate 007: Blind Cross-Family Title Abduction for Upgraded `n = 11` Global Structure Theorem (Post-Audit 008)

- Date (UTC): 2026-12-07T02:08Z
- Protocol: Two-stage blind cross-family abduction (`abduction-protocol` + `AGENTS.md` Rule 1), Mode `SEARCH`
- Phase-1 Brief Lint: `abduction_tool.py lint-brief --domain math` -> `0 violations` (withheld user's upgraded draft `T5` during Phase 1; introduced on equal footing in Stage 2)
- Pooling & Anonymization: `abduction_tool.py pool` -> `POOL_CLEAN`, `seed = 310426114`, `4` cards, `0` redactions
- Unblinding Key (`scratch/cycle30_d007_p2_keymap.json`):
  - **Generator A (Carbon High):** authored `Card-1`, `Card-3`; critiqued `Card-2`, `Card-4`
  - **Generator B (Astra High):** authored `Card-2`, `Card-4`; critiqued `Card-1`, `Card-3`
- Round Workers: both Phase-1/2 generators operated under `0`-tool isolation and were cleanly released after Phase 2.

---

## 1. Phase-1 Unanchored Title Candidates (Unblinded)

- **T1 (`Card-1`, Carbon High, 19 words):** *"Diameter-Minimizing Sets of Eleven Unit-Separated Planar Points: Exact Diameter, Common Rigid Core, Continuum Multiplicity, and Forced Unit Equilateral Triangles"*
- **T2 (`Card-2`, Astra High, 16 words):** *"Eleven Unit-Separated Planar Points: Exact Minimum Diameter, a Rigid Core in Every Minimizer, and Continuum-Many Optimal Configurations"*
- **T3 (`Card-3`, Carbon High, 15 words):** *"Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum Multiplicity"*
- **T4 (`Card-4`, Astra High, 16 words):** *"Eleven Unit-Separated Planar Points: Exact Minimum Diameter, the Structure of All Minimizers, and Infinitely Many Noncongruent Optima"*
- **T5 (User Upgraded Draft, withheld in Phase 1, 14 words):** *"The Minimum Diameter of Eleven Unit-Separated Planar Points and the Structure of All Optimal Configurations"*

---

## 2. Phase-2 Non-Author Checkable Critiques & Unanimous Convergence on `T3`

### Key Attacks Caught Across Models
- **On `T2` (`Card-2`):** Carbon High exposed a subtle $\forall\exists$ quantifier inversion (*"a Rigid Core in Every Minimizer"* allows minimizer-dependent cores of unspecified size rather than ONE shared 10-point core $B_{10}^*$) and unquotiented $E(2)$-motion ambiguity in *"Continuum-Many Optimal Configurations"*.
- **On `T4` (`Card-4`):** Carbon High caught terminological misuse (*"Noncongruent Optima"* applies congruence to *optima* [objective values] rather than configurations/minimizers) and weakening of continuum to *"Infinitely Many"*.
- **On `T1` (`Card-1`):** Astra High flagged the 4-item post-colon enumeration (`A, B, C, and D`) as overly catalog-like and elevating the corollary to the same grammatical level as Theorems 1–3.
- **On `T3` (`Card-3`):** Astra High selected **`T3` as Rank #1** (even though it was a non-authored card!), with ONE precision refinement: replacing *"Continuum Multiplicity"* by *"Continuum-Many Noncongruent Minimizers"* if one wishes to rule out trivial $E(2)$ translations explicitly without relying on the Erdős #103 convention that "multiplicity" means modulo $E(2)$, while strictly keeping *"Common"* interpreted up to isometry without overclaiming unique embedding at `deg >= 3` boundary corners.
- **On `T5` (User Draft):** BOTH models independently praised `T5` as having the **#1 classical colon-free Springer/DCG prose cadence** (14 words), AND BOTH independently identified the same substantive drawback: `T5` **completely omits infinite/continuum multiplicity (`h(11) = infinity`)** from the title (making it look indistinguishable on arXiv/MathSciNet scan from a uniqueness theorem like $h(9) = 1$), conceals the concrete $10+1$ rigid-core mechanism behind generic *"the Structure"*, and invites mild referee scrutiny on uncertified `deg >= 3` boundary identifications / pocket connectedness under broad *"Structure of All"*.

### Unanimous Cross-Family Rank #1 Convergence
- **Carbon High Rank #1 (`T3` verbatim, 15 words):**
  > **Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum Multiplicity**
- **Astra High Rank #1 (`T3` + explicit noncongruence, 16 words):**
  > **Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum-Many Noncongruent Minimizers**
- **User's Classical Colon-Free Option (`T5`, 14 words, preserved for final user discretion):**
  > **The Minimum Diameter of Eleven Unit-Separated Planar Points and the Structure of All Optimal Configurations**
