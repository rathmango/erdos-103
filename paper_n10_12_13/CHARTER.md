# Publication Charter: `erdos103-n10-12-13`

- **Title:** *Exact Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar Points: Algebraic Realizations and Congruence Uniqueness*
- **Runner-Up Candidate Title (recorded for Human Gate sign-off):** *Exact Minimum Diameters and Unique Optimal Configurations of Ten, Twelve, and Thirteen Unit-Separated Planar Points*
- **Adapter:** `generic_latex` (`tectonic`)
- **Release Class:** `paper`
- **Tier:** `2`
- **Export Mode:** `clean-room-repo` (`[clean_room] source_repo = "../103-gpu"`)
- **Environment Check (`pub doctor`):** `PASS`

## 1. Verified Results & Worthiness

All theorems are backed by the bit-frozen exact integer/rational certificates under `proofs/n{10,12,13}_exact/`, independently replayed at `tol = 0` by two standalone zero-float Layer-1 verifiers (`gpu_certified/phase1/verify_exact_cert.py` in pure Python standard library and `gpu_certified/phase1/cert_engine.cpp` in streaming C++20 with `< 14 MiB` `-O3` peak RSS) and audited with zero blockers in blind independent `L3` Audit 022:

1. **Theorem 1.1 (Exact Minimum Diameters and Congruence Uniqueness for $n \in \{10, 12, 13\}$):**
   - **$n = 10$:** $D(10) = \sqrt{z_{10}^*} \in [2.777310779181221175204608873968,\; 2.777310779181221175204608873969]$, where $z_{10}^*$ is the unique real root in $(7.71, 7.72)$ of the monic irreducible degree-$22$ polynomial $P_{10}(z) \in \mathbb{Z}[z]$, and $h(10) = |\Omega(D(10))/E(2)| = 1$ ($61{,}726$ canonical roots, $328{,}224$ leaves; certificate SHA-256 `696c8bcd9bd7dbbc5955907c9bd166b14fd72b0e14812c5612f4a66d2b7f67aa`).
   - **$n = 12$:** $D(12) = \sqrt{5 + 2\sqrt{3}} \in [2.909312911176409464609799132020,\; 2.909312911176409464609799132021]$, where $z_{12}^* = 5 + 2\sqrt{3}$ is the larger root of $P_{12}(z) = z^2 - 10z + 13$ with pure $\mathbb{Q}(\sqrt{3})$ coordinates, and $h(12) = |\Omega(D(12))/E(2)| = 1$ ($75{,}114$ canonical roots, $89{,}824$ leaves; certificate SHA-256 `175e88672382823f2184c9def4302f167331235c6bd74c4f8fc2f59b29324002`).
   - **$n = 13$:** $D(13) = \sqrt{z_{13}^*} \in [3.151195929924547059988555239524,\; 3.151195929924547059988555239525]$, where $z_{13}^*$ is the unique real root in $(9.93, 9.94)$ of the monic irreducible degree-$18$ polynomial $P_{13}(z) \in \mathbb{Z}[z]$, and $h(13) = |\Omega(D(13))/E(2)| = 1$ ($4{,}534{,}920$ compatible $11$-cliques $\to 1{,}133{,}982$ $V_4$-canonical $\to 132{,}528$ post-2-sweep FBBT roots, $1{,}357{,}092$ leaves; certificate SHA-256 `f7f7a74890610092decab54ec89403ddc510c06bc26097456fb13985245e658c`).
2. **Theorem 1.2 (Exact Symmetry Groups, Chirality at $n = 10$, and Non-Hereditary Core Contrast):** $\operatorname{Sym}_{E(2)}(S_{10}^*) \cong C_1$ (making $S_{10}^*$ the smallest *unique* optimal configuration that is chiral, splitting into $h_{SE(2)}(10) = 2$ enantiomorphs while $h(10) = 1$, and satisfying $S_{10}^* \not\cong B_{10}^*$ relative to the companion $n = 11$ universal ten-point core), $\operatorname{Sym}_{E(2)}(S_{12}^*) \cong D_3$ (order $6$), and $\operatorname{Sym}_{E(2)}(S_{13}^*) \cong \mathbb{Z}_2$ (order $2$).
3. **Corollary 1.3 (Exact Unit Equilateral Triangle Counts and $2 \le n \le 13$ Landscape):** The unique minimizers $S_{10}^*, S_{12}^*, S_{13}^*$ contain exactly $2$, $7$, and $2$ unit equilateral triangles, establishing exact every-minimizer instances of Erdős Problem #99 at $n = 10, 12, 13$.

## 2. Scope Restrictions, Companion Overlap Disclosure, & Artifact Budgets

- **Bit-Frozen Proof & Verifier Artifacts:** Zero modifications to any of the $15$ Spec 008 proof/verifier files or to the frozen companion `paper_n11/` and `proofs/n11_exact/` artifacts. All numeric constants inside claim scopes are compiled unidirectionally from `research/seals/009-spec008-n10-12-13-paper-constants.seal.json`.
- **Self-Contained Proofs & Companion Disclosure:** Section 1.2 transparently discloses chronology and thematic separation relative to the companion $n = 11$ manuscript (`Jeong2026n11`, prepared for *Discrete & Computational Geometry*), while Section 2 provides completely self-contained proofs of diameter normalization, scale-free Anchor Active-Cone Pruning, and global zero-rattler soundness ($z_0(S_n^*) = 0$) with zero logical proof dependency on unpublished manuscripts.
- **Explicit Non-Claims:** Asymptotic Erdős Problem #99 and Erdős Problem #103 remain open; $D(n)$ and $h(n)$ for $n \ge 14$ are not claimed; Lean 4 formalization of $n \in \{10, 12, 13\}$ is not claimed; for cited $n = 8$ and companion $n = 11$, unit-triangle counts are stated strictly within proved scope ($\{0, 1\}$ for $n = 8$; $\ge 1$ for $n = 11$, with $1$ on the certified open disk and $3$ at corner $p_H$).
- **Split Archival Budget:**
  - Zenodo / clean-room release archive: includes full manuscript + all $3$ bit-frozen `.json.gz` certificates (`36.494 MiB` total, each blob `< 50 MiB`) + receipts + dual Python/C++20 verifiers + `reproduce_verify.py`.
  - arXiv source tarball: `< 1 MiB` deterministic `mtime=0` tarball (TeX + `.bbl` + `generated/pub_macros.tex` + 4 vector TikZ figures + `reproduce_verify.py` + `verify_exact_cert.py`, referencing Zenodo for the `36.494 MiB` compressed certificates).

## 3. Target Venues & Release Policy

- **Primary Journal Target:** *Mathematics of Computation* (American Mathematical Society).
- **Preprint & Permanent Archive:** arXiv (`math.MG` primary, `math.CO` secondary) + Zenodo archival deposit.
- **Two-Zone Clean-Room Policy:** Draft in `paper_n10_12_13/`, export orphan clean-room repository to `../erdos103-n10-12-13-clean-room` via `pub export`, pass cold `pub check --stage release --cold` and blind `L3` manuscript audit, run `pub stage`, and stop cleanly at Human Gate 2 before `pub publish`.
