#!/bin/sh
cd <l3-packet>
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin
EXTRA="String.mk String.ofList Char.ofNat List.nil List.cons Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.pow Nat.log2 Bool.true Bool.false Eq.refl"
echo "EXPORT START $(date +%s) $(uptime)"
/usr/bin/time -l lake env $TC/leanexport N12Final -- N12Final.n12_main $EXTRA > l3_scratch/chal/solution2.ndjson 2> l3_scratch/chal/solexport.err
echo "EXPORT RC=$? END $(date +%s) $(uptime)"
tail -20 l3_scratch/chal/solexport.err
ls -la l3_scratch/chal/solution2.ndjson
echo "COMPARATOR START $(date +%s) $(uptime)"
/usr/bin/time -l lake comparator --config l3_scratch/chal/comparator_l3.json --challenge-from-export l3_scratch/chal/challenge2.ndjson --solution-from-export l3_scratch/chal/solution2.ndjson --inadvisably-no-sandbox
echo "COMPARATOR RC=$? END $(date +%s) $(uptime)"
