# Decision 009: Cycle 30 `n = 11` Exact Theorem (`D(11) = √z_11*`, `h(11) = ∞`) — Independently Verified `[V]`

- Date (UTC): 2026-12-07T00:41Z
- Spec & Seal: `research/specs/006-cycle30-n11-full-certificate.spec.md`, `research/seals/006-cycle30-n11-full-certificate.seal.json`
- Independent `L3` Audit: `research/audits/007-cycle30-n11-proof-l3-audit.md` (**`VERDICT: PASS [V]`**)
- Ledger entries: `C035` (`D(11)` exact `[V]`), `C036` (`h(11) = ∞` `[V]`), `C037` (`138/138` non-exclusion + `10/10` arc descent + `39/39` tamper controls `[V]`)
- Holdout accounting: `N_CONFIRM` untouched (`confirm_peeks = 1/1`, spent; `evaluated_confirm_sizes = []`).

## 1. Verified Theorem Statement

1. **Exact Minimum Diameter (`C035` `[V]`):**
   $$D(11) = \sqrt{z_{11}^*} = 2.86745450036900335944849276482504976378\dots,$$
   where $z_{11}^*$ is the unique root in $(8.22, 8.23)$ of the irreducible quartic
   $$P_{11}(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19.$$
2. **Uncountable Multiplicity (`C036` `[V]`):**
   $$h(11) = \infty.$$
   Specifically, the exact $\mathbb{Q}(z_{11}^*)$ algebraic $10$-point core $B_{10}^*$ has active degrees $[3,4,3,3,4,3,3,5,4,4]$ and trivial symmetry group $|\mathrm{Sym}(B_{10}^*)| = 1$, while every point $p$ in the certified open disk $B_{1/20}(p_{11}^{\mathrm{cert}})$ ($p_{11}^{\mathrm{cert}} = (451103/10^6, 950717/10^6)$) has active degree $0$ inside $B_{10}^* \cup \{p\}$. Therefore $p \mapsto [B_{10}^* \cup \{p\}]$ is injective on $B_{1/20}(p_{11}^{\mathrm{cert}})$, yielding continuum-many pairwise non-congruent optimal $11$-point configurations.
3. **First Certified $n \ge 9$ with $h(n) = \infty$ & Non-Monotonicity:**
   Combined with previously verified $h(1)=\cdots=h(7)=1, h(8)=\infty$ (`C002`) and Huang (2026) $h(9)=1$ (`C029` `[V]`), this proves the first post-$n=8$ infinite-multiplicity size and establishes alternating non-monotonicity:
   $$h(7) = 1,\quad h(8) = \infty,\quad h(9) = 1,\quad \dots,\quad h(11) = \infty.$$

## 2. Proof Method & Trusted Verification Base

- **Key Mathematical Breakthrough (from Debate 004 Refined Card-1):**
  - Restrict WLOG to $A^* \in \arg\min_{A \in \Omega(D(11))} m(A)$ (minimizing the number of diameter pairs $m(A)$ among global diameter minimizers). Because $m(A)$ is isometry-invariant, Grid B (`4 × 8` rect `dx = 1/4, dy = 7/32`, `75,790` canonical roots) is zero-loss, and any box admitting an explicit integer anchor direction $h \in \mathbb{Z}^2 \setminus \{(0,0)\}$ separating all candidate unit edges (`d_min^2 <= S_max(B)`) from all candidate diameter edges (`d_max^2 >= U^2`) at anchor $a \in \{0, 1\}$ is rigorously pruned in pure integer arithmetic (`"C"` leaves). This resolves the 1-parameter `(p_11, v_3)` rattler-anchored pocket-arc continuum that caused earlier core-anchored engines to fail to terminate (`C033`).
  - Core-priority rattler-freeze branching (soundness-neutral) isolates the rigid 10-point core into `52` pure-integer Lemma 3.1 `"L"` leaves hitting all `6` diameter frames (`{0:9, 1:2, 2:6, 3:7, 4:14, 5:14}`).
- **Verification Summary (`L3` Audit 007):**
  - Official verifier (`proofs/n11_exact/verify_n11_certificate.py`, SHA `d856fec6...`): `python3 -B -I -S` stdlib-only replay `PASS` (`359.3s`), zero floats in any proof decision.
  - Clean-room `L3` verifier (zero author imports): `75,790 / 75,790` roots (`fb41485f...`) and `877,040 / 877,040` leaves (`281,255` interval, `128,574` cone, `467,159` Farkas, `52` local, `801,250` splits, `max_depth = 66`, `n_unknown = 0`), all `6 × 32` Lemma 3.1 frames verified against true interval Jacobian `J(X*)`.
  - Stress & tamper checks: `138 / 138` optimal `m = 6` placements hit `"L"`; `10 / 10` `m = 7` pocket-arc placements hit `"C"` with valid `m: 7 -> 6` descent directions; `39 / 39` genuine surgical corruptions rejected.
- **Trusted Base (Honest Disclosure):** CPython arbitrary-precision integer/`Fraction` arithmetic + short pen-and-paper reductions verified in Audit 007 §1. **Not yet formalized in Lean 4.**
- **Non-Blocking Audit 007 Notes (O1–O8):** Optionally tighten `sx`/`sy`/`axis`/`nd == 0` checks to `type(x) is int` in a future revision (harmless today per O2/B02; verifier kept untouched at audited SHA `d856fec6...`).

## 3. Next Strategic Options (Pending User Choice)

No next branch is committed until the user selects:
- **Option A — Lean 4 Formalization of the `n = 11` Proof Theory (`Erdos103/`):** Formalize the exact $\mathbb{Q}(z_{11}^*)$ algebraic core $B_{10}^*$, open rattler disk + `|Sym(B_10*)| = 1` $\Rightarrow$ `D(11) = √z_11* → h(11) = ∞`, Grid B soundness, pure-integer Lemma 3.1, and the `argmin m(A)` Anchor Active-Cone Pruning soundness theorem in Lean 4 (`sorry`-free, standard axioms only), positioning for a high-notability Palomar + paper release.
- **Option B — Apply the Same Exact Engine to `n = 10` (and `n = 12`) to Complete `h(7) = 1, h(8) = ∞, h(9) = 1, h(10) = 1?, h(11) = ∞, h(12) = 1?`:** Since `n = 10` (`d_f = 0`, 5 frames, `min R >= 64,001`, 0 rattlers) is strictly smaller than `n = 11` and has no rattler pocket, run an exact certificate proof for **`D(10)` and `h(10) = 1`** (closing the `...` gap to establish exact consecutive `h(1..11)`!) — and assess `n = 12` (`D^2 = 5 + 2√3`, `min R >= 322,256`, 0 rattlers).
- **Option C — Standalone Paper & Zenodo/arXiv Preprint Package:** Draft a concise, self-contained publication-grade paper proving `D(11) = √z_11*` and `h(11) = ∞` (or `n = 10, 11` together if paired with Option B) with the `22.9 MB` zero-dependency certificate archive.
