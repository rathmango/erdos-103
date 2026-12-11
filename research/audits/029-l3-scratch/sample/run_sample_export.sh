#!/bin/zsh
cd <l3-packet>
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin
ROOTS="N101213Sound.cover12_of_accepted N12Cert.n12_conditional $(tr '\n' ' ' < l3_scratch/sample/sample_names.txt)"
echo "EXPORT START $(date +%s) $(uptime)"
/usr/bin/time -l lake env $TC/leanexport N12Final -- ${=ROOTS} > l3_scratch/sample/sample.ndjson 2> l3_scratch/sample/export.err
echo "EXPORT RC=$? END $(date +%s) $(uptime)"
ls -la l3_scratch/sample/sample.ndjson
