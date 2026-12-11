# Auditor scratch Lean files

The independent L3 audits 024–031 left their scratch Lean scripts (statement checks, axiom
sweeps, adversarial and tamper cases) in `research/audits/0xx-l3-scratch/`. These scripts are
not part of any Lake library or build target; most of them use plain `import` headers.

Palomar requires every `.lean` file in a submitted repository to begin with the `module`
header. For the integrated `n = 10, 12, 13` Lean release (M6), all 81 tracked scratch files were
therefore renamed from `*.lean` to `*.lean.txt` with `git mv`. Their contents are
byte-identical, and git records each change as a pure rename (100% similarity). Audit reports
that cite `0xx-l3-scratch/<Name>.lean` refer to `0xx-l3-scratch/<Name>.lean.txt`.

To rerun a script, copy it back to a `.lean` file at the repository root and run it with
`lake env lean <file>`.
