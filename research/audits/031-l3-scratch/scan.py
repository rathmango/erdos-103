import sys, re, os
TOKENS = ["sorry","native_decide","ofReduceBool","axiom","opaque","unsafe","partial",
          "implemented_by","set_option","extern","implementedBy","decide_native","Lean.ofReduceBool",
          "reduceBool","admit","debug.skipKernelTC","macro_rules","elab","run_cmd","run_elab","#eval",
          "initialize","builtin_initialize","attribute [implemented_by","@[extern","Classical.ofNonempty"]
def strip(src):
    out=[]; i=0; n=len(src); depth=0
    while i<n:
        if depth==0:
            if src.startswith("/-",i):
                depth=1; i+=2; out.append(' '); continue
            if src.startswith("--",i):
                j=src.find('\n',i); 
                if j<0: break
                i=j; continue
            c=src[i]
            if c=='"':
                # string literal
                j=i+1
                while j<n and src[j]!='"':
                    if src[j]=='\\': j+=2
                    else: j+=1
                out.append('""'); i=j+1; continue
            if c=="'" and i+2<n and (src[i+2]=="'" or (src[i+1]=='\\' and "'" in src[i+2:i+8])):
                # char literal (crude)
                j=src.find("'",i+2) if src[i+1]=='\\' else i+2
                out.append("' '"); i=j+1; continue
            out.append(c); i+=1
        else:
            if src.startswith("/-",i): depth+=1; i+=2; continue
            if src.startswith("-/",i): depth-=1; i+=2; continue
            if src[i]=='\n': out.append('\n')
            i+=1
    return ''.join(out)
hits=[]; maxline=(0,None); maxlines=(0,None)
files=[l.strip() for l in open(sys.argv[1]) if l.strip()]
for f in files:
    src=open(f,encoding='utf-8').read()
    s=strip(src)
    for ln,line in enumerate(s.split('\n'),1):
        for t in TOKENS:
            if re.search(r'(?<![A-Za-z0-9_.])'+re.escape(t)+r'(?![A-Za-z0-9_])', line) if t[0].isalnum() else (t in line):
                hits.append((f,ln,t,line.strip()[:100]))
    for ln,line in enumerate(src.split('\n'),1):
        L=len(line)
        if L>maxline[0]: maxline=(L,f"{f}:{ln}")
        if L>120: hits.append((f,ln,"LINE>120",str(L)))
    nl=src.count('\n')+ (0 if src.endswith('\n') else 1)
    if nl>maxlines[0]: maxlines=(nl,f)
    if nl>10000: hits.append((f,0,"FILE>10k",str(nl)))
for h in hits: print(*h)
print("files",len(files),"max line chars",maxline,"max file lines",maxlines)
