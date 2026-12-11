"""Minimal independent parser for the generated N13Cert Lean data files (auditor's own code).

Extracts every `def NAME ... :=` body and evaluates it as a Python expression after a
syntactic translation: `mkRat a b` -> Fraction(a, b), `bigL [..]` -> bigL([..]),
`⟨a, b, c⟩` -> tuple, `false/true` -> False/True. References to other defs are resolved
by name. Anything not understood raises.
"""
import re
from fractions import Fraction

B77 = 10 ** 77


def bigL(limbs):
    acc = 0
    for x in limbs:
        acc = acc * B77 + x
    return acc


def defs_of(path):
    txt = open(path, encoding="utf-8").read()
    # strip doc comments and module docs
    txt = re.sub(r"/--.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"/-!.*?-/", "", txt, flags=re.S)
    out = {}
    pat = re.compile(r"^def\s+(\S+)\s*(?:\([^)]*\)\s*)*:\s*([^\n]*?)\s*:=\s*(.*?)(?=^\S)", re.S | re.M)
    for m in pat.finditer(txt + "\nEND"):
        out[m.group(1)] = (m.group(2), m.group(3).strip())
    return out


def translate(body):
    s = body
    s = s.replace("⟨", "(").replace("⟩", ")")
    s = re.sub(r"\bfalse\b", "False", s)
    s = re.sub(r"\btrue\b", "True", s)
    s = re.sub(r"\(mkRat\s+(-?\d+)\s+(\d+)\)", r"Fraction(\1, \2)", s)
    s = re.sub(r"\bbigL\s*\[", "bigL([", s)
    # close bigL( [ ... ] ) : find 'bigL([' and its matching ']'
    out = []
    i = 0
    while i < len(s):
        if s.startswith("bigL([", i):
            j = i + len("bigL([")
            depth = 1
            while depth:
                if s[j] == "[":
                    depth += 1
                elif s[j] == "]":
                    depth -= 1
                j += 1
            out.append(s[i:j] + ")")
            i = j
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def load(paths):
    raw = {}
    for p in paths:
        raw.update(defs_of(p))
    env = {"Fraction": Fraction, "bigL": bigL, "B77": B77}
    vals = {}
    pending = dict(raw)
    for _ in range(10):
        for k in list(pending):
            ty, body = pending[k]
            if "fun " in body or "foldl" in body or "toNat" in body or "with" in body or "tamper" in body:
                continue
            try:
                vals[k] = eval(translate(body), {"__builtins__": {}}, {**env, **vals})
                del pending[k]
            except NameError:
                pass
    return vals, pending
