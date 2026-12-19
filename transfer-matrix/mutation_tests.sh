#!/bin/bash
# Every mutation below must make verify.py FAIL (exit status != 0).  Prints one line per mutation.
cd "$(dirname "$0")"; T=$(mktemp -d -p out mut.XXXX); pass=0; fail=0
expect_reject(){ if python3 verify.py "${@:2}" >/dev/null 2>&1; then echo "NOT REJECTED (bad): $1"; fail=$((fail+1)); else echo "rejected (good): $1"; pass=$((pass+1)); fi; }
# A. rule mutations in both programs (widths 3-6, all rook-column sets).  A mutation that removes an attack can
#    leave every maximum unchanged at some width (an "equivalent mutant" there); each mutation must be rejected at
#    one width at least.
for mut in 1 2 4 5 6; do hit=0; msg=""
  for w in 3 4 5 6; do d=$T/rule$mut; mkdir -p $d; : > $d/cpp_w$w.txt
    for D in $(seq 0 $(( (1<<w) - 1 ))); do OMP_NUM_THREADS=6 nice ./rowdp $w 16 $D $mut >> $d/cpp_w$w.txt; done
    if python3 verify.py --cpp $d --only cpp --widths $w >/dev/null 2>&1; then msg="$msg w$w:same"; else msg="$msg w$w:REJECTED"; hit=1; fi
  done
  if [ $hit = 1 ]; then echo "rejected (good): C++ rule mutation $mut [$msg ]"; pass=$((pass+1)); else echo "NOT REJECTED (bad): C++ rule mutation $mut"; fail=$((fail+1)); fi
done
for mut in 1 2 4 6; do hit=0; msg=""
  for w in 3 4 5 6; do d=$T/jrule$mut; mkdir -p $d
    (cd java && nice java -Dmut=$mut -Djava.util.concurrent.ForkJoinPool.common.parallelism=6 -Xmx8g Check $w 16) > $d/java_w$w.txt
    if python3 verify.py --java $d --only java --widths $w >/dev/null 2>&1; then msg="$msg w$w:same"; else msg="$msg w$w:REJECTED"; hit=1; fi
  done
  if [ $hit = 1 ]; then echo "rejected (good): Java rule mutation $mut [$msg ]"; pass=$((pass+1)); else echo "NOT REJECTED (bad): Java rule mutation $mut"; fail=$((fail+1)); fi
done
# B. corrupted output tables
for w in 3 5 7; do
  d=$T/c1_$w; mkdir -p $d; awk -v w=$w '$2=="D=0" && $3=="m=9"{sub(/max=[0-9]+/,"max=" (substr($4,5)+1))}1' out/cpp_w$w.txt > $d/cpp_w$w.txt
  expect_reject "cpp table w=$w: one maximum raised by 1" --cpp $d --only cpp --widths $w
  d=$T/c2_$w; mkdir -p $d; sed 's/ DOM3=YES/ DOM3=no(1)/' out/cpp_w$w.txt | awk '1' > $d/cpp_w$w.txt
  expect_reject "cpp table w=$w: domination flags removed" --cpp $d --only cpp --widths $w
  d=$T/c3_$w; mkdir -p $d; grep -v '^w=[0-9]* D=1 ' out/cpp_w$w.txt > $d/cpp_w$w.txt
  expect_reject "cpp table w=$w: one rook-column set deleted" --cpp $d --only cpp --widths $w
  d=$T/c4_$w; mkdir -p $d; awk '$2==2 && $3==5{$4=$4-1}1' out/java_w$w.txt > $d/java_w$w.txt
  expect_reject "java table w=$w: one maximum lowered by 1 (cross-check must catch)" --java $d --widths $w
  d=$T/c5_$w; mkdir -p $d; awk '$2==3{$5=0}1' out/java_w$w.txt > $d/java_w$w.txt
  expect_reject "java table w=$w: domination flags of one set cleared" --java $d --only java --widths $w
done
rm -rf $T; echo "mutations rejected: $pass, not rejected: $fail"; [ $fail -eq 0 ]
