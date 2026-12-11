"""Independent parser for the generated Lean data (auditor's own code)."""
import re
from fractions import Fraction

TOK = re.compile(r"\s*(mkRat|false|true|-?\d+|[()\[\],⟨⟩/])")

def tokenize(s):
    pos, out = 0, []
    s = s.strip()
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m:
            raise ValueError("bad token at %r" % s[pos:pos+40])
        out.append(m.group(1)); pos = m.end()
        while pos < len(s) and s[pos].isspace():
            pos += 1
    return out

class P:
    def __init__(self, toks): self.t, self.i = toks, 0
    def peek(self): return self.t[self.i] if self.i < len(self.t) else None
    def eat(self, x=None):
        v = self.t[self.i]
        if x is not None and v != x: raise ValueError("expected %s got %s at %d" % (x, v, self.i))
        self.i += 1; return v
    def atom(self):
        v = self.peek()
        if v == 'mkRat':
            self.eat(); a = int(self.eat()); b = int(self.eat()); return Fraction(a, b)
        if v in ('false', 'true'):
            self.eat(); return v == 'true'
        if v in ('(', '[', '⟨'):
            close = {'(': ')', '[': ']', '⟨': '⟩'}[v]
            self.eat(); items = []
            if self.peek() == close:
                self.eat(); return [] if v == '[' else ()
            while True:
                items.append(self.expr())
                if self.peek() == ',':
                    self.eat(); continue
                self.eat(close); break
            if v == '[': return items
            if v == '(' and len(items) == 1: return items[0]
            return tuple(items)
        n = int(self.eat())
        return n
    def expr(self):
        a = self.atom()
        if self.peek() == '/':
            self.eat(); b = self.atom()
            return Fraction(a, b)
        return a

def parse_value(s):
    p = P(tokenize(s)); v = p.expr()
    assert p.i == len(p.t), (p.i, len(p.t))
    return v

def defs(path):
    """Return {name: body_text} for top-level `def name : T :=` blocks."""
    src = open(path, encoding='utf-8').read()
    out = {}
    pat = re.compile(r"^def (\w+) : ([^\n]*?) :=\s*\n?(.*?)(?=\n\n|\n/--|\n/-!|\nend )", re.S | re.M)
    for m in pat.finditer(src):
        out[m.group(1)] = (m.group(2), m.group(3))
    return out
