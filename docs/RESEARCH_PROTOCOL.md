# Project 103 — Research Operating Protocol & Active Orca Sessions

This document is the operational runbook for [AGENTS.md](../AGENTS.md).

## 1. Per-Step Workflow Loop (Strict Order)

1. **Observe / Gather Raw Evidence:** Collect primary-source literature, optimization outputs, or candidate diameter-minimizing point configurations without prematurely locking in a conclusion.
2. **Independent Numerical & Data Audit (Opus 5.5 — English):** Send raw numbers, coordinates, pairwise distances ($\ge 1$), exact diameters, congruence-class invariants, or literature constants to the persistent Opus 5.5 Orca worker for independent double-checking.
3. **Abduction Debate (Carbon High — English):** Present the audited facts neutrally to the persistent Carbon High Orca worker. Co-generate competing abductive hypotheses, stress-test assumptions, and debate trade-offs BEFORE deciding what hypothesis or action to pursue next.
4. **Decide & Execute:** Only after the abduction debate converges, record the decision in `docs/debates/` and execute the next concrete research/code/Lean step.
5. **Report to User (Korean):** Present verified facts, debate summary, Opus verification verdict, and decided next action in Korean.

## 2. Active Persistent Orca Sessions

- **Orca Project / Worktree:** `4c043167-c6b5-44a9-89d7-863eb9d6a6b0::/Users/mingyu/erdos-103` (`github:rathmango/erdos-103`)
- **Orchestration Run ID:** `run_a10bc22bedba`

| Role | Agent | Model | Effort | Language | Dispatch ID | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Abduction Debate Partner | `antigravity` (`agy`) | `gemini-4-carbon` | `high` | English | `ctx_c358262ffdca` *(follow-up of `ctx_b5552469e8d9`)* | active (`keep-open`, idle after Cycle 8 debate) |
| Independent Data/Number Verifier (Primary) | `antigravity` (`agy`) | `claude-opus-5-5` | `high` *(max available in `agy`; `xhigh` is unsupported in `agy` CLI)* | English | `ctx_d708be1f8343` *(follow-up of `ctx_ac2a3738ec94`)* | quota cooldown (`~3h`, `keep-open`) |
| Independent Data/Number Verifier (Fallback) | `claude` (Claude Code) | `opus` | `xhigh` | English | `ctx_63474c58166d` *(follow-up of `ctx_0496c75bfee7`, terminal `structworker_bf1e6bf7-95f2-42b5-b4bd-50fb754b89cc`)* | active (`keep-open`, idle after Cycle 8 audit PASS + E1/E2/F1/F2/N1-N4 fixed) |

## 3. Debate & Verification Logs

- Debate transcripts & decisions: `docs/debates/`
- Verification audits: `docs/verifications/`

## 4. External Release & Submission Tracker (`v1.0.0`, SHA `151464d8b74e12284ff6d11a2a4de154be4bcd6c`)

> **Lead Researcher Standing Commitment:** Track all pending items below across cycles, execute automatable steps when ready, and proactively remind the user whenever human action (sign-in, approval, email send, or Palomar final click) is needed.

| Channel | Identifier / URL | Current Status | Next Action |
| :--- | :--- | :--- | :--- |
| GitHub Release `v1.0.0` | `https://github.com/rathmango/erdos-103/releases/tag/v1.0.0` | **DONE** (`main` frozen at `151464d8...`) | Keep `main` frozen until Palomar finishes |
| Zenodo Archive | DOI `10.5281/zenodo.24666420` (`https://zenodo.org/records/24666420`) | **DONE** | Cite in arXiv, `erdosproblems.com/103`, & outreach |
| Palomar Registry | Submission `3m8vdbbu38rf` (`https://submit.palomar-registry.org/`) | **IN PROGRESS** (`Mechanically verifying`) | Check status & remind user on completion / final review step |
| arXiv (`math.MG`) | Submission `8446263`, Endorsement Code **`L746GG`** (`https://arxiv.org/auth/endorse?x=L746GG`) | **BLOCKED (Endorsement)** | Once endorsed, upload `paper/erdos103_arxiv.tar.gz` + metadata via Aside & stop for user's final submit click |
| `erdosproblems.com/103` | `https://www.erdosproblems.com/forum/thread/103` | **READY** (draft in `docs/OUTREACH_DRAFTS.md` §2) | Remind user to post (or update with Palomar ID once `3m8vdbbu38rf` completes) |
| Erich Friedman & Matt Van Horn | `erichfriedman68@gmail.com` | **READY** (draft in `docs/OUTREACH_DRAFTS.md` §1) | Remind user to send (optionally attach Cycle 8 `n=51..62` & `n=61` polytypes once Opus-audited) |
