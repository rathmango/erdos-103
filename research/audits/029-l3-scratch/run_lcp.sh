#!/bin/zsh
cd <l3-packet>
echo "START $(date +%s) $(uptime)"
/usr/bin/time -l <local-path> --from-export l3_scratch/n12final.ndjson
echo "RC=$? END $(date +%s) $(uptime)"
