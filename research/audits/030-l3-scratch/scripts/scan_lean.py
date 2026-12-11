# Forbidden-token scan with Lean comments/strings/chars stripped; line/char/file-length checks.
import os, re, sys, unicodedata
root = sys.argv[1]
FORBID = ['sorry', 'native_decide', 'ofReduceBool', 'reduceBool', 'axiom', 'opaque', 'unsafe', 'partial',
          'implemented_by', 'set_option', 'admit', 'extern', 'debug.skipKernelTC', 'decide!']
INFO = ['macro', 'macro_rules', 'syntax', 'elab', 'run_cmd', 'run_tac', '#eval', 'initialize', 'builtin_initialize',
        'attribute', 'instance', 'local notation', 'notation', 'Lean.Elab', 'Meta', 'ofNat_pos']
def strip(src):
    out = []; i = 0; n = len(src); depth = 0
    while i < n:
        if depth > 0:
            if src.startswith('/-', i): depth += 1; i += 2; continue
            if src.startswith('-/', i): depth -= 1; i += 2; out.append(' '); continue
            out.append('\n' if src[i] == '\n' else ''); i += 1; continue
        if src.startswith('/-', i): depth = 1; i += 2; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        c = src[i]
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); out.append('\n' * src[i:j + 1].count('\n')); i = j + 1; continue
        if c == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == '\\' and "'" in src[i + 2:i + 8])):
            # char literal
            j = src.find("'", i + 2 if src[i+1] != '\\' else i + 3)
            out.append("' '"); i = j + 1; continue
        out.append(c); i += 1
    return ''.join(out)
hits = []; info = {}; maxline = (0, ''); maxfile = (0, ''); files = 0; nonascii_ident = []
for dp, dn, fn in os.walk(root):
    if '/.lake' in dp or '/l3_scratch' in dp: continue
    for f in fn:
        if not f.endswith('.lean'): continue
        p = os.path.join(dp, f); rel = os.path.relpath(p, root); files += 1
        src = open(p, encoding='utf-8').read()
        lines = src.split('\n')
        if src.endswith('\n'): lines = lines[:-1]
        if len(lines) > maxfile[0]: maxfile = (len(lines), rel)
        for ln, l in enumerate(lines, 1):
            if len(l) > maxline[0]: maxline = (len(l), f'{rel}:{ln}')
            if len(l) > 120: hits.append((rel, ln, 'LINE>120', len(l)))
        if len(lines) > 10000: hits.append((rel, 0, 'FILE>10000', len(lines)))
        s = strip(src)
        for ln, l in enumerate(s.split('\n'), 1):
            for t in FORBID:
                if re.search(r'(?<![A-Za-z0-9_.])' + re.escape(t) + r'(?![A-Za-z0-9_])', l):
                    hits.append((rel, ln, t, l.strip()[:100]))
            for t in INFO:
                if re.search(r'(?<![A-Za-z0-9_])' + re.escape(t) + r'(?![A-Za-z0-9_])', l):
                    info.setdefault(t, []).append(f'{rel}:{ln}')
print('files scanned', files, 'max line chars', maxline, 'max file lines', maxfile)
for h in hits: print('HIT', h)
for t, v in sorted(info.items()):
    print('INFO', t, len(v), v[:6])
