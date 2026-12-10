# Exact Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar Points: Algebraic Realizations and Congruence Uniqueness

This directory contains the self-contained manuscript (`main.tex`, `main.pdf`), programmatic vector TikZ figures (`figures/*.tex`), primary-source locked bibliography (`references.bib`, `.bib.lock.json`), SSOT publication manifest and pre-compiled constant macros (`pub.toml`, `generated/pub_macros.tex`), zero-HiGHS standalone streaming C++20 Layer-1 verifier (`verify_exact_cert_streaming.cpp`), and portable zero-dependency verification harness (`reproduce_verify.py`) determining the exact minimum diameters $D(n)$ and Euclidean congruence uniqueness $h(n) = 1$ for $n \in \{10, 12, 13\}$ (fixed-$n$ cases related to Erdős Problems #99 and #103, both of which remain open asymptotically).

## Permanent Archival Release (Zenodo v1.0.0 & GitHub)

- **Zenodo Version DOI (v1.0.0):** `10.5281/zenodo.25035738` (https://doi.org/10.5281/zenodo.25035738)
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.25035737` (https://doi.org/10.5281/zenodo.25035737)
- **Zenodo Public Record:** https://zenodo.org/records/25035738
- **Hexagon Preprint:** `hexagon:2612.01031` (https://hexagonmath.org/2612.01031, HEX 1.0)
- **Direct Manuscript PDF:** https://zenodo.org/records/25035738/files/main.pdf?download=1
- **GitHub Release Tag:** `n10-12-13-v1.0.0` (https://github.com/rathmango/erdos-103/releases/tag/n10-12-13-v1.0.0)

## Main Certified Theorems

Let $D(n)$ denote the minimum Euclidean diameter of $n$ points in $\mathbb{R}^2$ at pairwise distances $\ge 1$, and let $h(n) := |\Omega(D(n)) / E(2)|$ count noncongruent minimizers modulo the full planar isometry group $E(2)$ (including reflections):

1. **Theorem 1.1(a), Theorem 1.2(a), & Corollary 1.3 ($n = 10$, degree $22$, chiral $C_1$):**
   - **Theorem 1.1(a):** $D(10) = \sqrt{z_{10}^*} \in [2.777310779181221175204608873968, 2.777310779181221175204608873969]$, where $z_{10}^* \in (7.71, 7.72)$ is the unique real root in that interval of the monic irreducible degree-$22$ polynomial $P_{10}(z) \in \mathbb{Z}[z]$, and $h(10) = 1$ ($328{,}224$ terminal leaves across $61{,}726$ canonical $4 \times 8$ Grid B roots).
   - **Theorem 1.2(a) & Corollary 1.3:** The unique minimizer $S_{10}^*$ has trivial symmetry $\operatorname{Sym}_{E(2)}(S_{10}^*) \cong C_1$ (chiral: $h_{SE(2)}(10) = 2$, splitting into two mirror-image enantiomorphs) and contains $\#K_3(S_{10}^*) = 2$ unit equilateral triangles. **Remark 1.4** contrasts $S_{10}^*$ against the non-isometric ten-point rigid core $B_{10}^*$ of the companion $n = 11$ classification ($S_{10}^* \not\cong B_{10}^*$).

2. **Theorem 1.1(b), Theorem 1.2(b), & Corollary 1.3 ($n = 12$, degree $2$, dihedral $D_3$):**
   - **Theorem 1.1(b):** $D(12) = \sqrt{5 + 2\sqrt{3}} \in [2.909312911176409464609799132020, 2.909312911176409464609799132021]$ ($P_{12}(z) = z^2 - 10z + 13$), with exact coordinates in $\mathbb{Q}(\sqrt{3})^2$, and $h(12) = 1$ ($89{,}824$ terminal leaves across $75{,}114$ canonical $4 \times 8$ Grid B roots).
   - **Theorem 1.2(b) & Corollary 1.3:** The unique minimizer $S_{12}^*$ has symmetry group $\operatorname{Sym}_{E(2)}(S_{12}^*) \cong D_3$ (order $6$, transitive on all $6$ diameter edges) and contains $\#K_3(S_{12}^*) = 7$ unit equilateral triangles.

3. **Theorem 1.1(c), Theorem 1.2(c), & Corollary 1.3 ($n = 13$, degree $18$, reflection $\mathbb{Z}_2$):**
   - **Theorem 1.1(c):** $D(13) = \sqrt{z_{13}^*} \in [3.151195929924547059988555239524, 3.151195929924547059988555239525]$, where $z_{13}^* \in (9.93, 9.94)$ is the unique real root in that interval of the monic irreducible degree-$18$ polynomial $P_{13}(z) \in \mathbb{Z}[z]$, and $h(13) = 1$ ($1{,}357{,}092$ terminal leaves across $132{,}528$ post-2-sweep FBBT canonical $4 \times 9$ non-dyadic grid roots).
   - **Theorem 1.2(c) & Corollary 1.3:** The unique minimizer $S_{13}^*$ has symmetry group $\operatorname{Sym}_{E(2)}(S_{13}^*) \cong \mathbb{Z}_2$ (order $2$) and contains $\#K_3(S_{13}^*) = 2$ unit equilateral triangles.

*Scope boundary:* Nothing in the proofs of Theorems 1.1–1.2 or Corollary 1.3 depends logically on the companion $n = 11$ manuscript. Together with cited prior results for $2 \le n \le 9$ and the companion $n = 11$ continuum classification, $D(n)$ and $h(n)$ are now completely determined for all $2 \le n \le 13$. Both $n \ge 14$ and the asymptotic formulations of Erdős Problem #99 and Erdős Problem #103 remain open.

## Quick Clean-Room Verification (`reproduce_verify.py`)

`reproduce_verify.py` requires **only the Python 3 standard library** (zero third-party Python packages), disables Python bytecode emission (`sys.dont_write_bytecode = True`), and requires zero external data downloads. It verifies all 12 sealed verification file SHA-256 digests and all 3 decompressed raw certificate JSON digests against `research/seals/009-spec008-n10-12-13-paper-constants.seal.json`, compiles `verify_exact_cert_streaming.cpp` inside an isolated temporary directory using only a C++20 compiler and `zlib` (`-lz`, zero HiGHS or external solver headers, with optional OpenMP), verifies `tol = 0` parity across all structured mathematical invariant fields (including all 15 proof-count fields per certificate, while treating top-level `"theorem"` prose strings and `"elapsed_ms"` timings explicitly as uncertified non-proof metadata), and optionally runs the self-contained 68-placement $V_4$ non-exclusion check and 8-class adversarial tamper suite without modifying any repository file:

```bash
# Fast dual verification of n = 12 and n = 10 (Python -B -I -S + zero-HiGHS C++20 -O3, ~75 s):
python3 paper_n10_12_13/reproduce_verify.py --fast

# Fast streaming C++20 -O3 verification of n = 13 (~30-45 s on 18 threads, < 10 MiB 1t / < 18 MiB 18t RSS):
python3 paper_n10_12_13/reproduce_verify.py --sizes 13 --skip-python

# Dual verification + 44-placement non-exclusion + 8-class tamper suite on n = 12, 10:
python3 paper_n10_12_13/reproduce_verify.py --sizes 12,10 --non-exclusion --tamper-suite

# Streaming C++20 verification + 24-placement non-exclusion + 8-class tamper suite on n = 13:
python3 paper_n10_12_13/reproduce_verify.py --sizes 13 --skip-python --non-exclusion --tamper-suite

# Full 5-mode verification (-O3 1t/18t, UBSan 1t/18t, Python) + 68-placement non-exclusion + 360-run tamper suite:
python3 paper_n10_12_13/reproduce_verify.py --ubsan --all-cpp-threads --non-exclusion --tamper-suite

# Pure-Python stdlib-only replay (no C++ compiler needed):
python3 paper_n10_12_13/reproduce_verify.py --skip-cpp
```

*Memory footprint note:* The standalone zero-HiGHS streaming C++20 verifier (`verify_exact_cert_streaming.cpp`) peaks below `10 MiB` RSS on 1 thread and below `18 MiB` RSS at 18 threads even on `n = 13`. By contrast, the isolated pure-Python verifier (`verify_exact_cert.py`) parses the decompressed JSON DOM in memory (`~1.5 GiB` RSS on `n = 13`), and running the optional Python `--non-exclusion` step on `n = 13` peaks at `~4 GiB` RAM in the parent Python process (`< 0.4 GiB` on `n = 12, 10`).

## Direct Layer-1 Verifier Replay Commands

To compile and run the zero-HiGHS standalone C++20 streaming verifier directly (requires only a POSIX C++20 compiler and `zlib`):

```bash
c++ -O3 -std=c++20 paper_n10_12_13/verify_exact_cert_streaming.cpp -lz -o /tmp/verify_exact_cert
/tmp/verify_exact_cert verify proofs/n12_exact/n12_certificate.json.gz
/tmp/verify_exact_cert verify proofs/n10_exact/n10_certificate.json.gz
/tmp/verify_exact_cert verify proofs/n13_exact/n13_certificate.json.gz
```

Or to run the isolated zero-dependency Python Layer-1 verifier directly (`-B -I -S` disables bytecode writes, user site-packages, and `site` initialization):

```bash
python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py proofs/n12_exact/n12_certificate.json.gz
python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py proofs/n10_exact/n10_certificate.json.gz
python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py proofs/n13_exact/n13_certificate.json.gz
```

*(Note: In both certificates and JSON receipts, top-level `"theorem"` is an uncertified human-readable summary label and `"elapsed_ms"` is wall-clock runtime; all machine-verified mathematical invariants are the structured fields `n`, `k_free`, `grid_U`, `L_n`, `core_algebra.*`, `local_frames.*`, `global_proof.*`, `active_degrees`, `min_active_degree`, `z0_active_degree_zero_vertices`, `k3_unit_triangles`, `frame_radii_R_f`, and SHA-256 digests.)*

## Sealed Proof Artifact Provenance (SHA-256)

All 12 zero-HiGHS verification files are cryptographically sealed in `research/seals/009-spec008-n10-12-13-paper-constants.seal.json`:

| Artifact | Size (bytes) | SHA-256 |
|---|---:|---|
| `proofs/n10_exact/n10_certificate.json.gz` | `6,841,118` | `696c8bcd9bd7dbbc5955907c9bd166b14fd72b0e14812c5612f4a66d2b7f67aa` |
| `proofs/n10_exact/n10_certificate.json` (raw) | `24,340,645` | `d4598ed1717bba855e81ac5917ea14d83f1559067662e368912a03073b5f7576` |
| `proofs/n12_exact/n12_certificate.json.gz` | `323,867` | `175e88672382823f2184c9def4302f167331235c6bd74c4f8fc2f59b29324002` |
| `proofs/n12_exact/n12_certificate.json` (raw) | `1,042,301` | `d64c195a5c8ff2a91458ec0b4b25c4b8f70c6faa6d0048325005412771fec4cd` |
| `proofs/n13_exact/n13_certificate.json.gz` | `31,101,366` | `f7f7a74890610092decab54ec89403ddc510c06bc26097456fb13985245e658c` |
| `proofs/n13_exact/n13_certificate.json` (raw) | `101,933,643` | `e508dd55eea769ce62afa363fe8a58d4c278de09395e7104962d07e7c1c970ce` |
| `gpu_certified/phase1/verify_exact_cert.py` | `79,205` | `925176669d42595db08c64f5f5ed61ffafd62f183aa17b5530e70e507520c78a` |
| `paper_n10_12_13/verify_exact_cert_streaming.cpp` | `128,151` | `35a4072802fdbcf2ba6b33231c84d9a7e52e2837dfea8f1e7b522df39ebd0351` |

## Standalone Deterministic Manuscript Build

`generated/pub_macros.tex` is pre-compiled and included directly in this directory, so `main.pdf` compiles standalone with `tectonic` (requiring no custom build tool):

```bash
cd paper_n10_12_13
SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs --keep-intermediates main.tex
rm -f main.aux main.blg main.out
```
