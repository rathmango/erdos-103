# Exact Computer-Assisted Proof Certificate for `D(11) = √z_11*` and `h(11) = ∞`

This directory contains the complete, self-contained, exact integer/rational computer-assisted proof certificate and zero-dependency standard-library verifier for **Erdős Problem #103 at `n = 11`**:

- **Theorem 1 (`D(11)` exact):**
  $$D(11) = \sqrt{z_{11}^*} = 2.86745450036900335944849276482504976378\dots,$$
  where $z_{11}^*$ is the unique root in $(8.22, 8.23)$ of the irreducible quartic
  $$P_{11}(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19.$$
- **Theorem 2 (`h(11) = ∞`):**
  There exist continuum-many pairwise non-congruent $11$-point unit-separated planar sets of diameter $D(11)$, realized by $B_{10}^* \cup \{p\}$ for all $p$ in the certified open disk $B_{1/20}(p_{11}^{\mathrm{cert}})$ with $p_{11}^{\mathrm{cert}} = (451103/10^6, 950717/10^6)$. Because the exact $\mathbb{Q}(z_{11}^*)$ core $B_{10}^*$ has active degrees $[3,4,3,3,4,3,3,5,4,4]$ and trivial symmetry group $|\mathrm{Sym}(B_{10}^*)| = 1$ while $p$ has active degree $0$, the map $p \mapsto [B_{10}^* \cup \{p\}]$ is injective on $B_{1/20}(p_{11}^{\mathrm{cert}})$.

## Independent Verification (Zero External Dependencies)

Run the standalone verifier using **only** the Python standard library (zero third-party packages, zero floating-point decisions):

```bash
python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py
```

Expected output: `PASS` (exit code `0`, ~6 minutes single-threaded on CPython 3.14), validating all `75,790` canonical Grid B roots and all `877,040` leaves (`281,255` interval, `128,574` anchor active-cone, `467,159` Farkas, `52` Lemma 3.1 core-rigidity across all 6 diameter frames, `801,250` splits, `max_depth = 66`).

## Files & SHA-256 Digests

| File | Role | SHA-256 |
|---|---|---|
| `verify_n11_certificate.py` | Zero-dependency stdlib exact verifier | `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d` |
| `n11_certificate.json.gz` | Complete exact proof certificate (`22.9 MB` gz, `85.9 MB` raw) | `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b` |
| `n11_verification_receipt.json` | Verification receipt (`status: PASS`) | `8b0d04b920b834fffd48a7d191b2388af260a5d8b44eb68496d024834ab5a4df` |
| `generate_n11_certificate.py` | Certificate generator (untrusted search; not needed for verification) | `7f92ca9909395fd1c9c74f05fa746dbc4b02cdf80bd602945af7a1357e55a8eb` |

## Independent Audit & Trusted Verification Base

- Independently verified in `research/audits/007-cycle30-n11-proof-l3-audit.md` (`VERDICT: PASS [V]`): first-principles proof audit, line-by-line code audit, isolated `-B -I -S` replay, 100% clean-room verifier (zero author imports), `138/138` optimal-configuration non-exclusion + `10/10` pocket-arc descent checks, and `39/39` adversarial tamper rejections.
- **Trusted base:** CPython arbitrary-precision integer/`Fraction` arithmetic + short pen-and-paper reductions documented in `research/audits/007-cycle30-n11-proof-l3-audit.md` §1 (not yet formalized in Lean 4).
