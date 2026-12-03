# Palomar Registry Submission Guide — Flagship (`flagship-v1.0.0`)

- **Repository:** `https://github.com/rathmango/erdos-103`
- **Release Tag / Branch:** `flagship-v1.0.0` / `release/flagship-c27`
- **Audited Source Commit (Bit-Identical Frozen Core):** `0c83394f62fe375602387b323aa31dec5ed7fd05`
- **Author / Maintainer:** Mingyu Jeong (`Independent Researcher, South Korea`, ORCID `0009-0004-7781-2004`, `rathmango9@gmail.com`)

## Submission Options JSON (NEW Entry — Do NOT pass `existing_id`)

First withdraw the superseded draft `d5eaqltsd9d8` if still pending, then submit the exact 40-character public commit SHA of `flagship-v1.0.0` with:

```json
{
  "comparator_config_path": "comparator_flagship.json",
  "formalization_metadata_path": "flagship/formalization.yaml",
  "authorization_relationship": "I am a responsible author or maintainer"
}
```

## Local Verification Record

- **Stage A Mechanical Gate (`palomar_local_check.py`):** `status: "pass"`, `dirty: false`, `errors: []`, 6-kernel `lake comparator --paranoid` PASS, `16/16` standard axioms `[propext, Quot.sound, Classical.choice]`, `ChallengeFlagship.lean` = `299` lines (`20,342` bytes).
- **Stage B Independent 7-Pass Review (Round 9, Codex `gpt-6.2-sol xhigh`):** 5/6 passes `neutral` (`Classification 5`, `Metadata 4/4`, `Definition fidelity 4 / auditability 5 / high trust`, `Literature & notability 4/4`, `Proof account 4`), 0 Class-S objective errors (0 Lean/proof/numerical/DOI errors; 1 non-blocking prose shorthand note in comparative background text regarding `"for all sufficiently large n"`, already stated explicitly in Theorems I.5 & II.1 and Lean `Filter.atTop`).
- Note: Local pre-flight results are distinct from an official Palomar Registry ID, which is issued only by the public Palomar Registry after hosted review.
