# Project 103 — Research Operating Protocol & Active Orca Sessions

This document is the operational runbook for [AGENTS.md](../AGENTS.md).

## 1. Per-Step Workflow Loop (Strict Order)

1. **Observe / Gather Raw Evidence:** Collect primary-source literature, optimization outputs, or candidate diameter-minimizing point configurations without prematurely locking in a conclusion.
2. **Independent Numerical & Data Audit (Opus 5.5 — English):** Send raw numbers, coordinates, pairwise distances ($\ge 1$), exact diameters, congruence-class invariants, or literature constants to the persistent Opus 5.5 Orca worker for independent double-checking.
3. **Two-Stage Zero-Anchoring Abduction Debate (Carbon High — English):**
   - **Stage 1 (Raw-Facts-Only):** Send ONLY raw verified observations, theorem statements, audited numbers, and killed dead-ends to Carbon High — **NEVER** list candidate directions ("Options A–D") or inject Lead Researcher proof mechanisms/ideas in Turn 1. Let Carbon High independently generate the candidate space (including null/artifact/skeptical hypotheses).
   - **Stage 2 (Cross-Challenge):** Only AFTER receiving Carbon High's unanchored Stage 1 response may the Lead Researcher add independent hypotheses or critiques and debate all options on equal footing BEFORE deciding.
   - If an anchored prompt is ever sent accidentally, stop/discard that session immediately and start a fresh uncontaminated Carbon High session.
4. **Decide & Execute:** Only after the abduction debate converges, record the decision in `docs/debates/` and execute the next concrete research/code/Lean step.
5. **Report to User (Korean):** Present verified facts, debate summary, Opus verification verdict, and decided next action in Korean.

## 2. Active Persistent Orca Sessions

- **Orca Project / Worktree:** `4c043167-c6b5-44a9-89d7-863eb9d6a6b0::/Users/mingyu/erdos-103` (`github:rathmango/erdos-103`)
- **Orchestration Run ID:** `run_a10bc22bedba`

| Role | Agent | Model | Effort | Language | Dispatch ID | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Abduction Debate Partner | `antigravity` (`agy`) | `gemini-4-carbon` | `high` | English | `ctx_fa1018f239d6` *(fresh Cycle 26 Stage 1 + Stage 2 converged; follow-up of `ctx_7c48e2f0c04d`)* | idle (`keep-open`) |
| Independent Data/Number Verifier (Primary) | `antigravity` (`agy`) | `claude-opus-5-5` | `high` *(max available in `agy`; `xhigh` is unsupported in `agy` CLI)* | English | `ctx_d708be1f8343` | quota cooldown (`keep-open`) |
| Independent Data/Number Verifier (Tier-1 Fallback) | `claude` (Claude Code) | `opus` | `xhigh` | English | `ctx_aecf8072cc16` *(weekly usage limit reached on `ctx_7befe6c2c675`, resets Dec 4 01:00 KST)* | quota exhausted (stopped) |
| Independent Data/Number Verifier (Tier-2 Fallback) | `codex` (Codex CLI) | `gpt-6.2-sol` | `xhigh` | English | `ctx_90cf6f9e299f` *(Cycle 26 Phase 2A Lean PASS + Part B READY TO EXECUTE + Phase 2B Track 2 zero-import audit complete; active Tier-2 research verifier)* | active (`keep-open`, reuse across Cycle 27) |
| Paper 2 Isolated Author/Packager | `antigravity` (`agy`) | `gemini-4-carbon` | `high` | English | `ctx_0ad5ace3b264` *(isolated worktree `release-paper2-c20` @ `e293d70`, GitHub `paper2-v2.0.0` + Zenodo `10.5281/zenodo.24742542` live; Palomar explicitly paused per user)* | idle (`keep-open`) |

## 3. Debate, Verification Logs & Formal Cross-References

- Debate transcripts & decisions: `docs/debates/`
- Verification audits: `docs/verifications/`
- **Frozen-file superseding cross-reference (`SharpOler` → `SecondOrderBounds`, Cycle 18 Phase 2 Part A note `n5.1`):** The frozen Cycle 17 module `Erdos103/SecondOrderBounds.lean` (lines 60 and 2040) remarks that formalizing the sharp classical constant `√3 / 2` is deferred. That remark is **superseded** by `Erdos103/SharpOler.lean`, which proves `card_le_sharp_oler` (Oler 1961 / Folkman–Graham 1969; cf. Groemer 1960), `secondOrderDefect_le_sqrt3_div_two_add_inv` (`≤ √3/2 + 3/(16 * minDiam n)`), and `eventually_secondOrderDefect_lt_sqrt3_div_two_add` (`limsup secondOrderDefect n ≤ √3/2`), `sorry`-free with standard axioms only.

## 4. External Release & Submission Tracker (`v1.2.0`, SHA `86b1e4d3d7377eb5f2dea60b41db69d76f5481ac`; `v1.0.0` baseline `151464d8`)

> **Lead Researcher Standing Commitment:** Track all pending items below across cycles, execute automatable steps when ready, and proactively remind the user whenever human action (sign-in, approval, email send, or Palomar final click) is needed.

| Channel | Identifier / URL | Current Status | Next Action |
| :--- | :--- | :--- | :--- |
| GitHub Release `v1.2.0` | `https://github.com/rathmango/erdos-103/releases/tag/v1.2.0` | **DONE** (`main` frozen at `86b1e4d3...`, `v1.0.0` preserved at `151464d8`) | Keep `main` frozen until Palomar v2 verification completes |
| Zenodo Archive | `v1.2.0` DOI **`10.5281/zenodo.24679838`** (`https://zenodo.org/records/24679838`); concept DOI `10.5281/zenodo.24666419` | **DONE** (auto-published from GitHub `v1.2.0`) | Cite `10.5281/zenodo.24679838` in arXiv & outreach drafts |
| Palomar Registry | **`PALOMAR-2026-11-30-000030` (v2)** — submission `p30u1mbtbkgd`, verification run `https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46397246603` (v1 live at `version=1`) | **BLOCKED ON PALOMAR API CREDITS** *(mechanical verification passed `2026-11-30T10:20:56Z`, Challenge renderability passed `2026-11-30T13:32:24Z`; automated review failed 3x due to Palomar out-of-API-credits; reported together with `erdos-1066` `ozmbbhug2i7d` on Lean Zulip `#Palomar > API credits` msg `644913452`)* | Wait for Palomar API credits restoration & automated review resumption to publish `version=2`, then create fresh Gmail drafts |
| arXiv (`math.MG`) | Submission `8446263`, Endorsement Code **`L746GG`** (`https://arxiv.org/auth/endorse?x=L746GG`) | **HOLD UNTIL Palomar v2 LIVE** | Old `kbezdek@ucalgary.ca` draft deleted; once Palomar v2 is live, create fresh draft to `fodorf@math.u-szeged.hu` (Prof. Ferenc Fodor) |
| `erdosproblems.com/103` | `https://www.erdosproblems.com/forum/thread/103` | **SITE-WIDE SUSPENDED** (`"The ability to post new comments has been suspended."` since Oct 2026) | Forum posting unavailable site-wide; verified Lean results are tracked via `PALOMAR-2026-11-30-000030` + Zenodo DOI |
| Erich Friedman & Matt Van Horn | `erichfriedman68@gmail.com` | **HOLD UNTIL Palomar v2 LIVE** | Old draft deleted; once Palomar v2 is live, create fresh `v1.2.0` draft from `docs/OUTREACH_DRAFTS.md` §2 |
