import sys, re, os
# Strip Lean comments (nested /- -/ and line --) and string literals, then grep forbidden tokens.
TOK = ["sorry","native_decide","ofReduceBool","reduceBool","axiom","opaque","unsafe","partial",
       "implemented_by","set_option","admit","extern","csimp","unsafeCast","trustCompiler","addDecl",
       "elab","initialize","builtin_initialize","run_cmd","run_elab","run_meta","#eval","macro_rules","macro",
       "syntax","elab_rules","export","noncomputable!","Decidable.decide!","implemented"]
pat = re.compile(r'(?<![A-Za-z0-9_.\'])(' + '|'.join(re.escape(t) for t in TOK) + r')(?![A-Za-z0-9_\'])')
def strip(src):
    out=[]; i=0; n=len(src); depth=0; instr=False
    while i<n:
        c=src[i]
        if depth>0:
            if src.startswith('/-',i): depth+=1; i+=2; continue
            if src.startswith('-/',i): depth-=1; i+=2; continue
            out.append('\n' if c=='\n' else ' '); i+=1; continue
        if instr:
            if c=='\\': out.append('  '); i+=2; continue
            if c=='"': instr=False
            out.append('\n' if c=='\n' else ' '); i+=1; continue
        if src.startswith('/-',i): depth=1; i+=2; out.append('  '); continue
        if src.startswith('--',i):
            j=src.find('\n',i); j=n if j<0 else j
            out.append(' '*(j-i)); i=j; continue
        if c=='"': instr=True; out.append(' '); i+=1; continue
        out.append(c); i+=1
    return ''.join(out)
hits=0
for root in sys.argv[1:]:
    for dp,dn,fn in os.walk(root):
        if '/.lake' in dp or '/l3_scratch' in dp: continue
        for f in fn:
            if not f.endswith('.lean'): continue
            p=os.path.join(dp,f)
            s=strip(open(p,encoding='utf-8').read())
            for ln,line in enumerate(s.split('\n'),1):
                for m in pat.finditer(line):
                    print(f"{p}:{ln}: {m.group(1)} :: {line.strip()[:110]}"); hits+=1
print("HITS",hits)
