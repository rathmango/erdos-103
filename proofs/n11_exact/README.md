# Exact Computer-Assisted Proof Certificate for `D(11) = √z_11*` and `h(11) = ∞`

This directory contains the complete, self-contained, exact integer/rational computer-assisted proof certificate and zero-dependency standard-library verifier accompanying `paper_n11/main.tex` (*Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum-Many Noncongruent Minimizers*):

- **Exact minimum diameter (`D(11)`):**
  $$D(11) = \sqrt{z_{11}^*} \in [2.867454500369003359448492764825,\; 2.867454500369003359448492764826],$$
  where $z_{11}^*$ is the unique root in $(8.22, 8.23)$ of the irreducible quartic
  $$P_{11}(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19.$$
- **Global core presence, continuum multiplicity (`h(11) = ∞`), and universal unit equilateral triangle:**
  Every optimal $11$-point configuration $A \in \Omega(D(11))$ is isometric to $B_{10}^* \cup \{p\}$ for $p \in \overline{\mathcal{P}}(B_{10}^*)$, where $B_{10}^*$ has Eisenstein coordinates in $\mathbb{Q}(z_{11}^*)$, active degrees $[3,4,3,3,4,3,3,5,4,4]$, trivial symmetry group $|\mathrm{Sym}(B_{10}^*)| = 1$, and unique unit equilateral triangle $(v_7, v_8, v_9)$. The quotient map $p \mapsto [B_{10}^* \cup \{p\}]$ is surjective onto $\Omega(D(11))/E(2)$ and injective at every $p$ of active degree at most two (in particular on the certified open disk $B_{1/20}(p_{11}^{\mathrm{cert}})$ centered at $(451103/10^6, 950717/10^6)$).

## Independent Verification (Zero External Dependencies)

Run the standalone verifier using **only** the Python standard library (zero third-party packages, zero floating-point proof decisions):

```bash
python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py
```

Expected output: `PASS` (exit code `0`, ~6 minutes single-threaded on CPython 3.14), validating all `75,790` canonical Grid B roots and all `877,040` leaves (`281,255` interval, `128,574` anchor active-cone, `467,159` Farkas, `52` pure-integer subcore rigidity across all 6 diameter frames, `801,250` splits, `max_depth = 66`).

## Files, Exact Sizes, & SHA-256 Digests

| File | Role | Size (bytes) | SHA-256 |
|---|---|---:|---|
| `verify_n11_certificate.py` | Zero-dependency stdlib exact verifier (`695` lines) | `27,472` | `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d` |
| `n11_certificate.json.gz` | Complete exact proof certificate (`85,932,420` B raw JSON) | `22,946,705` | `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b` |
| `n11_verification_receipt.json` | Verification receipt (`status: PASS`) | `949` | `8b0d04b920b834fffd48a7d191b2388af260a5d8b44eb68496d024834ab5a4df` |

Raw decompressed `n11_certificate.json` SHA-256: `8e021e833a9c7b47ec730314615653779b9ee2c72019669bc8d1072fbc04eb64`.

*Note:* The untrusted upstream search script that generated `n11_certificate.json.gz` is not required for verification and is intentionally excluded from the clean-room verification bundle.

## Archival Access and Licensing

- **Permanent Zenodo Archive (v1.0.0):** `https://doi.org/10.5281/zenodo.24939551`
- **Companion GitHub Repository:** `https://github.com/rathmango/erdos-103` (release tag `n11-v1.0.0`)
- **Dual Licensing:** The verification code (`verify_n11_certificate.py`), exact proof certificate (`n11_certificate.json.gz`), and verification receipt (`n11_verification_receipt.json`) are licensed under **Apache-2.0**; the accompanying manuscript and figures (`paper_n11/`) are licensed under **CC-BY-4.0**.

## Trusted Computing Base

- **Trusted base:** CPython arbitrary-precision `int` and `fractions.Fraction` arithmetic, standard-library `__future__`, `collections.Counter`, `gzip`, `hashlib`, `itertools.combinations`, `json`, `math.isqrt`, `pathlib`, `sys`, `time`, and the short pen-and-paper reductions in `paper_n11/main.tex` Sections 2–6 (including Proposition 2.2 on $|\mathrm{Sym}(B_{10}^*)| = 1$, Lemma 4.1 on Anchor Active-Cone Pruning, Lemma 5.2 on pure-integer subcore rigidity adapting Huang's Lemma 3.1, and Lemma 6.1 on Active-Degree-0 Monotonicity).
- **Not claimed:** End-to-end Lean 4 kernel formalization of the `n = 11` proof tree.
