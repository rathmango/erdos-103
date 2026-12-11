#!/bin/zsh
cd <l3-packet>
H=l3_scratch/hook; R() { python3 -B -I l3_scratch/scripts/hookrun.py "$@"; }
rm -f $H/*.log(N)
uptime > $H/times.txt
R $H/compile.log gen_n10_12_13/compile.py --n 10 --jobs 6 --tag _l3hook > $H/compile.out 2>&1; echo "compile rc=$?" >> $H/times.txt
R $H/emulate_src.log gen_n10_12_13/emulate.py --n 10 --tag _l3src --jobs 6 > $H/emulate_src.out 2>&1; echo "emulate_src rc=$?" >> $H/times.txt
R $H/rechunk.log gen_n10_12_13/rechunk.py --n 10 --src-tag _l3src --tag _l3hook_b1000 --budget 1000 --jobs 6 > $H/rechunk.out 2>&1; echo "rechunk rc=$?" >> $H/times.txt
R $H/emulate_b.log gen_n10_12_13/emulate.py --n 10 --tag _l3hook_b1000 --jobs 6 > $H/emulate_b.out 2>&1; echo "emulate_b rc=$?" >> $H/times.txt
R $H/rechunk_diff.log gen_n10_12_13/rechunk_diff.py --n 10 --a _l3src --b _l3hook_b1000 --jobs 6 > $H/rechunk_diff.out 2>&1; echo "rechunk_diff rc=$?" >> $H/times.txt
R $H/regen_check.log gen_n10_12_13/regen_check.py --n 10 --tag _l3hook_b1000 --jobs 6 > $H/regen_check.out 2>&1; echo "regen_check rc=$?" >> $H/times.txt
R $H/emit_env.log gen_n10_12_13/emit_lean.py env --n 10 --tag _regen --out $H/Env10.lean > $H/emit_env.out 2>&1; echo "emit_env rc=$?" >> $H/times.txt
R $H/emit_shards.log gen_n10_12_13/emit_lean.py shards --n 10 --tag _regen_b1000 --max-leaves 250 --out $H/N10Replay > $H/emit_shards.out 2>&1; echo "emit_shards rc=$?" >> $H/times.txt
uptime >> $H/times.txt
echo DONE >> $H/times.txt
