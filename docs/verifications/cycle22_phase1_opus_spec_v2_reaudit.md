# Cycle 22 Track 2: Spec v2 Re-Audit (`cycle22-vacancy-d6-cliff-v2`)

- **Target:** `docs/specs/cycle22_vacancy_d6_cliff_spec.md` (141 lines) on `research/cycle22` at HEAD `e441398`.
- **Diff from `20a4510`:** only two files change, the spec and the archived Phase 1 audit.
  - The archive is identical to my Phase 1 report except for one hygiene edit: the scripts path was replaced by `<local-audit-dir>`. That edit is fine.
- **Role:** independent, read-only verifier.
  - `git status --short` stays empty.
  - No run touched 217 c0, 697 c2 or any integer in [1100, 1600]. No N_confirm file was opened.
  - I only read the exposed `cycle16_h5_scaling.json` (n ∈ {331, 506, 697, 902, 1057}, no N_confirm overlap) and the sealed Cycle 19 script, and ran one algebraic toy check (`grid228_integrality.py`).

## Verdict: **READY TO IMPLEMENT & SEAL**, with one required one-line pin (R1) in the co-seal commit

- All 7 blockers and all 14 pins are resolved.
- No gate logic needs to change.
- R1 is a reference-value inconsistency in the calibration control. It feeds no gate, but leaving it open would allow a post-hoc choice.

| Item | Status | Check |
|---|---|---|
| **T2-B1** overflow | ✅ | `int64` is banned. Coordinates are exact Python big ints; the limb split is base 2²⁰ × 3 = 60 bits, against an asserted bound \|Δ\| < 2⁵² (actual ≈ 2^45.4). Limb products of at most 5·2⁴⁰ stay below 2⁵³. A 200-pair `Fraction` cross-check (including the argmin and argmax pairs) runs on every configuration. The certified object is (P_int, Q, min_d2, max_d2). |
| **T2-B2** Arm A exhaustiveness | ✅ | The new `INCONCLUSIVE_H_C22_7_SubthresholdZeroRattler` fallback makes the ordered gates exhaustive; my v1 counterexample now resolves to it. Per-target and pooled verdicts are both reported. |
| **T2-B3** Stage-1 semantics | ✅ | The LP matches `run_stage1_v4` exactly. I re-read the sealed code: with u = (pᵢ − pⱼ)/d, struts give ⟨p − q, w⟩ ≥ δ and cables give ⟨q − p, w⟩ ≥ δ; the box is ‖w‖∞ ≤ 1 and the threshold δ\* > 1e-9; there is no `deg < 3` override. Baseline anatomy uses the persisted exact active lists. The regression assertions (208/684 core; 217: 6 + 0 + 3; 697 ∋ 680) match the Cycle 20/21 audits and my exact hull. PASS and SUPPORT require 0 rattlers at all of 1e-8, 1e-7 and 1e-6, with optimal LP status. |
| **T2-B4** D₆ pool | ✅ | The reachability rule (rem ≡ 0 mod 6; an axis orbit is needed iff rem ≡ 6 mod 12) is exactly right. Each shell has at most one 6-orbit (q = k² or 3k², never both) and otherwise only 12-orbits. Every D₆-invariant cut is centrally symmetric, so c^{D₆} = T(n) − 2√q_max is well defined. Tie-breaks are exact integers, with no `atan2` and no parity rule. |
| **T2-B5** budgets | ✅ | Iteration caps are pinned (60 @ 217, 40 @ 697, 35 for Arm B) and match the run counts (36 + 48 + 36 = 120). Runtime is non-binding. Gate-feeding LPs use no wall-clock truncation. |
| **T2-B6** B2 asymmetry | ✅ (see R1) | ≥ 0.25 / 0.22 is correctly tagged `[V/E]`: any certified c_exact is a lower bound on c_n. The < 0.220 outcome is relabelled `BEST_FOUND_BELOW_0220_E [E]`. The calibration control is pre-registered. |
| **T2-B7** controls | ✅ | `ctrl_0` and `ctrl_1` are excluded from the H_C22-7 gates. The seed-to-family mapping 0..15 is 1-to-1 with explicit parameters. |
| **T2-N1–N14** | ✅ | Every pin is addressed: pre-seal ban including enumeration; basename and key allowlist; thread pinning; [E] tags for symmetry and Stage-2; `solver_unknown` ⇒ SUPPORT fails; 1:1 seed parity (6 vs 6); grid228 disclosure; and the rest. |

## Required pin before sealing (R1)

**R1 — the calibration references conflict with the allowlist.**
- §4.3 compares the calibration runs against "archived references c₅₀₆ = 0.2485 and c₆₉₇ = 0.2897".
- The only allowlisted reference file, `cycle16_h5_scaling.json`, stores **c₅₀₆ = 0.24072475** (the archived Cycle 16 winner) and c₆₉₇ = 0.28967494600.
- The value 0.2485 is the Cycle 18 `kick_2` polish (0.24847077629849 [V]), which lives in a file that is not allowlisted.
- Read literally, the script would compute the 506 shortfall against 0.2407, while the spec states 0.2485.
- Fix:
  - hard-code both references in the spec and script: c_ref(506) = 0.24847077629849 (Cycle 18 `kick_2`, exact brute force) and c_ref(697) = 0.28967495341391931 (Cycle 20 c2);
  - drop `cycle16_h5_scaling.json` from the sealed allowlist, which then becomes the single 217/697 coordinates archive;
  - alternatively, state explicitly that the Cycle 16 file values are the references.

## Non-blocking implementation notes

- **R-N1:** The parenthetical in §4.1 ("b = 0, a = b, or a = −2b, i.e. q = k² or 3k²") is not a complete pointwise test for axis points (it misses a = 0, a = −b and b = −2a), and q = k² shells can also hold 12-orbits (e.g. q = 49). Classify orbits by applying the 12 exact integer group maps and measuring orbit size.
- **R-N2:** State the greedy order for B1. Are the 2 peaks chosen first, then the 2 cliffs, with spacing ≥ 50 enforced across all 4? Peaks and cliffs sit naturally next to each other (cliff = peak + 6 or + 12).
- **R-N3:** The grid228 key 900·x² + 675·(b − v)² is an integer at all 228 centres (toy check: 0 non-integer totals). Each term on its own is not an integer at the Wyckoff centres (0, 1/2) and (1/2, 1/2) (338 site–centre cases). Compute the sum exactly with `Fraction`, or scale by 3600.
- **R-N4:** The grid228 baseline involves 501 × 228 cuts, plus up to 10 peel steps each. Use exact integer hulls with q(Δa, Δb) diameters, not O(n²) brute force. Add a toy-range timing probe (n ≤ 151) to `--smoke-test`, so a slow baseline is not discovered after the seal.
- **R-N5:** Pin the Arm B active-set polish evaluation count (Arm A's is pinned at 100/80) and the HiGHS deterministic iteration-limit value. Log both.
- **R-N6:** Name the headline Arm A verdict: is it the pooled one, with per-target verdicts as secondary? Note that gate 2 treats a non-robust 0-rattler run as rattler-bearing. This is conservative and consistent with the robustness rule for PASS.
