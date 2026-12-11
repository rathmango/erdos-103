#!/bin/zsh
cd <l3-packet>
out=l3_scratch/logs/tamper_mine2.log
: > $out
for f in l3_scratch/tamper/T03_seg_text_control.lean l3_scratch/tamper/T*n_*.lean; do
  s=$(date +%s)
  LEAN_NUM_THREADS=4 lake env lean $f > l3_scratch/logs/tamper_$(basename $f .lean).out 2>&1
  rc=$?
  e=$(date +%s)
  first=$(grep -m1 -E "error" l3_scratch/logs/tamper_$(basename $f .lean).out | cut -c1-160)
  echo "$(basename $f .lean) rc=$rc secs=$((e-s)) load=$(uptime | sed 's/.*averages: //') | $first" >> $out
done
echo DONE >> $out
