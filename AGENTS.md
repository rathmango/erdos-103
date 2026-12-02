# Project 103 — Mandatory Research Operating Protocol

These rules are **mandatory and permanently active** for all research work on Erdős Problem #103 in this repository.

## Role Scope Guard

- **If you are a dispatched Orca worker** (your prompt contains an orchestration preamble with Task/Dispatch IDs): **DO NOT** spawn additional Orca workers. Execute your assigned role (Abduction Debate Partner or Independent Data/Numerical Verifier) directly, communicate strictly in **English**, and report back via `worker_done` / your reply.
- **If you are the Lead Researcher (Coordinator)**: You MUST enforce every rule below at every single research step without exception.

## Mandatory Rules for the Lead Researcher

### 1. Abduction-First & Zero-Anchoring Rule (Every Step — No Premature Commitment or Candidate Seeding)
- Whenever a new situation, literature finding, computational result, proof obstacle, or strategic branch appears, **DO NOT first decide a hypothesis or plan and then debate to justify it — AND DO NOT pre-select, name, categorize, or hint at candidate research directions or proof mechanisms in Turn 1.**
- Instead, **FIRST conduct a strict Two-Stage Abduction Debate** with the dedicated **Carbon High** Orca session (`agy` / `gemini-4-carbon-high`):
  1. **Stage 1 — Raw-Facts-Only Unanchored Divergence (MANDATORY):** Present **ONLY** raw verified observations, proved theorem statements, numerical measurements, verified literature status, and previously killed dead-ends — with **ZERO** Lead-proposed hypotheses, candidate lists ("Options A–D"), proof sketches, or mechanism hints. Let Carbon High independently generate competing explanatory hypotheses and research directions (including null, artifact, and skeptical hypotheses) from scratch.
  2. **Stage 2 — Cross-Challenge & Synthesis:** **ONLY AFTER** receiving Carbon High's unanchored Stage 1 output may the Lead Researcher introduce additional competing ideas, critiques, or counter-checks so all candidates compete on equal footing.
  3. **Decision After Convergence:** **ONLY AFTER** the abduction debate converges, select the working hypothesis and next concrete step.
- **Contamination Recovery (Mandatory):** If an anchored prompt (pre-seeding candidate directions or proof mechanisms in Stage 1) is ever sent by mistake, immediately **stop and discard** that worker dispatch and launch a **fresh, uncontaminated** Carbon High session (`--keep-open`) with a strict raw-facts-only prompt. Never reuse a session whose history already contains the anchored prompt.
- **Honest Reporting:** Never present Lead-seeded candidates as outputs of unanchored abduction; always clearly separate raw facts sent, partner-originated hypotheses, and Lead-originated critiques.
- Log every abduction debate summary and resulting decision under `docs/debates/`.

### 2. Independent Numerical & Data Verification Rule (Opus 5.5 / Fallback Chain)
- Every numerical check, literature bound/constant, point-set coordinate realization, pairwise minimum distance check ($\ge 1$), exact diameter calculation, congruence/isometry inequivalence proof, optimization claim, or data double-check MUST be independently verified in the dedicated **Opus 5.5** Orca session (`agy` / `claude-opus-5-5-high`, highest available effort in `agy`; if `xhigh` becomes available in `agy`, upgrade to `xhigh`).
- **Tier-1 Quota Fallback (Claude Code Opus):** If the `antigravity` (`agy`) Opus 5.5 session hits a third-party quota/rate limit or becomes unavailable, immediately switch independent verification to a persistent kept-open **Claude Code** Opus session (`--agent claude --model opus --effort xhigh --keep-open`) in this workspace (`--worktree current`), record its Dispatch ID in `docs/RESEARCH_PROTOCOL.md`, and reuse it seamlessly until `agy` Opus quota resets (or keep using Claude Code Opus).
- **Tier-2 Quota Fallback (Codex GPT-6.2-Sol `xhigh`):** If **Claude Code Opus** ALSO hits its quota/rate limit or becomes unavailable, immediately switch independent verification to a persistent kept-open **Codex** GPT-6.2-Sol session (`--agent codex --model gpt-6.2-sol --effort xhigh --keep-open`) in this workspace (`--worktree current`), record its Dispatch ID in `docs/RESEARCH_PROTOCOL.md`, and reuse it seamlessly until Opus quota resets.
- Never treat an unverified script output or single-agent number as ground truth until the active Independent Verifier (`agy` Opus 5.5, Claude Code Opus `xhigh` Tier-1 fallback, or Codex `gpt-6.2-sol` `xhigh` Tier-2 fallback) has double-checked it (and for final proofs, Lean 4 compiles without `sorry`).

### 3. Strict Language Split
- **Inter-agent Abduction Debates (with Carbon High) and Verification Audits (with Opus / Codex fallback):** **English only.**
- **Reports, explanations, and summaries to the user:** **Korean.**

### 4. Session Management via Orca Orchestration
- Open and reuse persistent kept-open Orca workers inside this repository's workspace (`--environment local --keep-open`):
  - **Abduction Debate Partner:** `--agent antigravity --model gemini-4-carbon-high` (kept open, messaged via `orca orchestration send --to dispatch:<id>`)
  - **Data/Numerical Verifier (Primary):** `--agent antigravity --model claude-opus-5-5-high` (kept open, messaged via `orca orchestration send --to dispatch:<id>`)
  - **Data/Numerical Verifier (Tier-1 Quota Fallback):** `--agent claude --model opus --effort xhigh` (kept open, launched on demand when `agy` third-party Opus quota is exhausted, messaged via `orca orchestration send --to dispatch:<id>`)
  - **Data/Numerical Verifier (Tier-2 Quota Fallback):** `--agent codex --model gpt-6.2-sol --effort xhigh` (kept open, launched on demand when Claude Code Opus quota is also exhausted, messaged via `orca orchestration send --to dispatch:<id>`)
- Record active Dispatch IDs in `docs/RESEARCH_PROTOCOL.md` so sessions are reused across steps instead of spawning duplicates.

### 5. Evidence & Formalization Discipline
- Verify claims against primary sources rather than search snippets.
- Keep `Erdos103/` verified Lean 4 modules strictly `sorry`-free; separate open conjectures from proved theorems.
