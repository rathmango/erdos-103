# Publication Charter: `erdos103-n11`

- **Title:** *Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum-Many Noncongruent Minimizers*
- **Adapter:** `generic_latex` (`tectonic`)
- **Release Class:** `paper`
- **Tier:** `2`
- **Export Mode:** `clean-room-repo`
- **Environment Check (`pub doctor`):** `PASS`

## 1. Verified Results & Worthiness

All results are backed by the bit-frozen exact certificate (`proofs/n11_exact/n11_certificate.json.gz`, SHA-256 `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b`) and zero-dependency stdlib verifier (`proofs/n11_exact/verify_n11_certificate.py`, SHA-256 `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d`):

1. **Theorem 1.1 (Exact Minimum Diameter):** $D(11) = \sqrt{z_{11}^*} \in [2.867454500369003359448492764825,\; 2.867454500369003359448492764826]$, where $z_{11}^*$ is the unique root in $(8.22, 8.23)$ of the irreducible quartic $P_{11}(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19$.
2. **Theorem 1.2 (Global Core Presence for All Optimal Configurations):** Every $A \in \Omega(D(11))$ (without any diameter-count minimality hypothesis) is isometric to $B_{10}^* \cup \{p\}$ for some $p \in \overline{\mathcal{P}}(B_{10}^*)$.
3. **Theorem 1.3 (Trivial Core Symmetry and Continuum Multiplicity):** $|\mathrm{Sym}(B_{10}^*)| = 1$ (three-line contact-graph proof), so $p \mapsto [B_{10}^* \cup \{p\}]$ is surjective onto $\Omega(D(11))/E(2)$ and injective at every $p \in \overline{\mathcal{P}}(B_{10}^*)$ of active degree at most two (in particular on $B_{1/20}(p_{11}^{\mathrm{cert}})$), giving $h(11) = \infty$ and non-monotonic multiplicity $h(7)=1, h(8)=\infty, h(9)=1, h(10)\text{ open}, h(11)=\infty$ (with $n \le 8$ and $n = 9$ cited from prior literature).
4. **Corollary 1.4 (Exact $n = 11$ Instance of Erdős Problem #99):** Every $A \in \Omega(D(11))$ contains the unit equilateral triangle $(v_7, v_8, v_9) \subset B_{10}^*$ (an exact verified $n = 11$ every-minimizer instance, not an asymptotic resolution).

## 2. Scope Restrictions & Artifact Budgets

- **Bit-Frozen Proof Artifacts:** Zero modifications to `proofs/n11_exact/n11_certificate.json.gz`, `verify_n11_certificate.py`, or `n11_verification_receipt.json`.
- **Explicit Non-Claims:** Exact injectivity at the two active-degree-3 corners of $\overline{\mathcal{P}}(B_{10}^*)$ is not claimed; 2-disk topology of $\overline{\mathcal{P}}(B_{10}^*)$ is not claimed; Lean 4 end-to-end formalization is not claimed.
- **Split Archival Budget:**
  - Zenodo / clean-room release archive: includes full manuscript + bit-frozen `22.95 MB` `.json.gz` certificate + verifier + receipt.
  - arXiv source tarball: `< 1 MB` deterministic `mtime=0` tarball (TeX + `.bbl` + `generated/pub_macros.tex` + vector TikZ figures + `anc/verify_n11_certificate.py` + Zenodo provenance manifest).

## 3. Target Venues & Release Policy

- **Journal Target:** *Discrete & Computational Geometry* (DCG).
- **Preprint & Permanent Archive:** arXiv (`math.MG` primary, `math.CO` secondary) + Zenodo archival deposit.
- **Two-Zone Clean-Room Policy:** Draft in `paper_n11/`, export orphan clean-room repo via `pub export`, pass full `pub check --stage release` and cold blind L3 manuscript audit, stop cleanly before Gate 2 (`pub publish`).
