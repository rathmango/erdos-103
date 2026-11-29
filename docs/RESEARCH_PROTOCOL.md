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
| Abduction Debate Partner | `antigravity` (`agy`) | `gemini-4-carbon` | `high` | English | `ctx_b5552469e8d9` *(follow-up of `ctx_3d354da39188`)* | active (`keep-open`, idle after Cycle 7 debate) |
| Independent Data/Number Verifier (Primary) | `antigravity` (`agy`) | `claude-opus-5-5` | `high` *(max available in `agy`; `xhigh` is unsupported in `agy` CLI)* | English | `ctx_d708be1f8343` *(follow-up of `ctx_ac2a3738ec94`)* | quota cooldown (`~3h`, `keep-open`) |
| Independent Data/Number Verifier (Fallback) | `claude` (Claude Code) | `opus` | `xhigh` | English | `ctx_0496c75bfee7` *(follow-up of `ctx_bf5b9145e6cf`, terminal `structworker_bf1e6bf7-95f2-42b5-b4bd-50fb754b89cc`)* | active (`keep-open`, idle after Cycle 7 delta PASS) |

## 3. Debate & Verification Logs

- Debate transcripts & decisions: `docs/debates/`
- Verification audits: `docs/verifications/`
