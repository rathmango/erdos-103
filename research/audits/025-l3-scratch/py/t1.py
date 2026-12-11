import sys; sys.path.insert(0, sys.argv[1])
from leanparse import defs, parse_value
for f in ['N12Cert/Data.lean', 'N12Cert/FrameData.lean', 'N12Cert/TamperData.lean']:
    d = defs(f)
    print(f, sorted(d.keys()))
