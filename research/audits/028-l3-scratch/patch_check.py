import re, sys, pathlib
txt = pathlib.Path("m3b_delta.patch").read_text()
files = re.split(r'(?m)^diff --git ', txt)[1:]
for f in files:
    hdr = f.split('\n', 1)[0]
    a, b = hdr.split(' ')
    path = b[2:]
    lines = f.split('\n')
    new = any(l.startswith('new file mode') for l in lines[:4])
    hunks_start = [i for i, l in enumerate(lines) if l.startswith('@@')]
    body = lines[hunks_start[0]:] if hunks_start else []
    minus = [l for l in body if l.startswith('-') and not l.startswith('---')]
    plus = [l for l in body if l.startswith('+') and not l.startswith('+++')]
    status = "NEW" if new else "MOD"
    extra = ""
    if new:
        content = '\n'.join(l[1:] for l in body if l.startswith('+')) + '\n'
        disk = pathlib.Path(path).read_text()
        no_nl = '\\ No newline at end of file' in f
        extra = "matches_disk=%s" % (content == disk or content[:-1] == disk)
    else:
        extra = "removed_lines=%d added=%s" % (len(minus), [l[1:] for l in plus])
        # check the appended lines are at end of the disk file
        disk = pathlib.Path(path).read_text().rstrip('\n').split('\n')
        extra += " tail_matches=%s" % (disk[-len(plus):] == [l[1:] for l in plus])
    print(status, path, extra)
print("Erdos103 touched:", any('Erdos103/' in f.split('\n',1)[0] for f in files))
