# Standalone `n = 11` Manuscript (`erdos103-n11`)

This directory contains the publication-ready LaTeX source, exact vector TikZ figures, primary-source locked bibliography, and SSOT metadata for:

> **Minimum Diameter of Eleven Unit-Separated Planar Points: The Common Rigid Ten-Point Core and Continuum-Many Noncongruent Minimizers**  
> Mingyu Jeong (ORCID: `0009-0004-7781-2004`)  
> **Zenodo Archive (v1.0.0):** `https://doi.org/10.5281/zenodo.24939551`

## Licensing

- **Manuscript text and figures (`paper_n11/`):** Creative Commons Attribution 4.0 International (**CC-BY-4.0**)
- **Verification code and exact proof artifacts (`proofs/n11_exact/`):** **Apache-2.0** (see repository root `LICENSE`)

## Companion Bit-Frozen Exact Proof Artifacts

All theorems in this manuscript are backed by the bit-frozen exact integer/rational proof artifacts under `proofs/n11_exact/`:

- `proofs/n11_exact/n11_certificate.json.gz` (SHA-256 `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b`, `22,946,705` bytes compressed, `85,932,420` bytes raw JSON)
- `proofs/n11_exact/verify_n11_certificate.py` (SHA-256 `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d`, `695` lines, pure Python stdlib)
- `proofs/n11_exact/n11_verification_receipt.json` (SHA-256 `8b0d04b920b834fffd48a7d191b2388af260a5d8b44eb68496d024834ab5a4df`)

Independent replay requires zero third-party packages:

```bash
python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py
```

## Deterministic LaTeX Build

From the `paper_n11/` directory:

```bash
SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs --keep-intermediates main.tex
```

All numeric constants inside claim scopes are pre-compiled from `research/seals/007-cycle30-n11-paper-constants.seal.json` into `paper_n11/generated/pub_macros.tex` (upstream build context via the `pub-protocol` CLI configured in `paper_n11/pub.toml`; standalone LaTeX compilation and proof replay do not require `pub` or the upstream development workspace).
