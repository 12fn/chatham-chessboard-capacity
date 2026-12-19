#!/bin/bash
# Mutation tests for check_cert.c.  Every "must FAIL" case must make the checker print FAIL (exit 1);
# every "must PASS" control (a corruption fed to a checker with exactly the check that sees it switched off) must
# PASS, which shows that each check C1..C4 is load-bearing.  Widths 3..5 unless stated (w=6,7 take ~45 s).
cd "$(dirname "$0")"; T=$(mktemp -d -p . mut.XXXX); good=0; bad=0
res(){ if [ "$1" = "$2" ]; then echo "ok   ($2 as expected): $3"; good=$((good+1)); else echo "BAD  (got $1, expected $2): $3"; bad=$((bad+1)); fi; }
run(){ local exe=$1 dir=$2 lo=$3 hi=$4; if nice $exe $dir $lo $hi > $T/last.txt 2>&1; then echo PASS; else echo FAIL; fi; }
mkcert(){ local d=$T/$1; mkdir -p $d; for w in 3 4 5 6 7; do ln -sf $PWD/cert/w$w.txt $d/w$w.txt; done; echo $d; }
gcc -O2 -o $T/chk check_cert.c
res $(run $T/chk cert 3 5) PASS "unmodified certificate, widths 3-5"
# --- A. corrupted certificates against the real checker --------------------------------------------------------
for kind in C1 C2 C2inf C3 C4 K5 delD swapD short maxup; do
  for w in 3 5; do d=$(mkcert $kind$w); rm $d/w$w.txt; python3 corrupt.py cert/w$w.txt $d/w$w.txt $kind $w
    res $(run $T/chk $d $w $w) FAIL "certificate corruption $kind at w=$w   [$(head -c 70 $T/last.txt)]"; done
done
d=$(mkcert maxup7); rm $d/w7.txt; python3 corrupt.py cert/w7.txt $d/w7.txt maxup 7
res $(run $T/chk $d 7 7) FAIL "certificate corruption maxup at w=7   [$(head -c 70 $T/last.txt)]"
# --- B. each check is load-bearing: switch it off, its corruption is then accepted ------------------------------
sed 's|if (nxt\[0\] != 0 \|\| val(u\[0\]\[0\]) < 0)|if (0)|' check_cert.c > $T/noC1.c
sed 's|if (val(u\[k + 1\]\[q\]) < v + cnt\[c\])|if (0)|' check_cert.c > $T/noC2.c
sed 's|if (val(u\[m\]\[i\]) > f(m, W))|if (0)|' check_cert.c > $T/noC3.c
sed 's|if (x != NEGINF && (y == NEGINF \|\| x > y + 2 \* W))|if (0)|' check_cert.c > $T/noC4.c
for c in C1 C2 C3 C4; do
  if cmp -s check_cert.c $T/no$c.c; then echo "BAD: sed for no$c did not apply"; bad=$((bad+1)); continue; fi
  gcc -O2 -o $T/no$c $T/no$c.c
  res $(run $T/no$c $T/${c}3 3 3) PASS "checker without $c accepts corruption $c (so $c is load-bearing)"
done
# --- C. rule mutations inside the checker: the true certificate must then be rejected ---------------------------
sed 's|return (a == 1 \&\& b == 2) \|\| (a == 2 \&\& b == 1);|return (a == 2 \&\& b == 1);|' check_cert.c > $T/k12.c
sed 's|return (a == 1 \&\& b == 2) \|\| (a == 2 \&\& b == 1);|return (a == 1 \&\& b == 2);|' check_cert.c > $T/k21.c
sed 's|case 1: return di == -1 \&\& b == 1;|case 1: return 0;|' check_cert.c > $T/nW.c
sed 's|case 2: return di == 1 \&\& b == 1;|case 2: return 0;|' check_cert.c > $T/nP.c
sed 's|if (((code >> (2 \* j)) \& 3) \&\& ((D >> j) \& 1)) ok = 0;|;|' check_cert.c > $T/dfree.c
for m in k12 k21 nW nP dfree; do
  if cmp -s check_cert.c $T/$m.c; then echo "BAD: sed for $m did not apply"; bad=$((bad+1)); continue; fi
  gcc -O2 -o $T/$m $T/$m.c
  res $(run $T/$m cert 3 5) FAIL "checker rule mutation $m on the true certificate   [$(head -c 70 $T/last.txt)]"
done
# --- D. certificates from a wrong generator (wrong model) must be rejected by the real checker ------------------
sed 's|if (t == 3) return (a == 1 \&\& b == 2) \|\| (a == 2 \&\& b == 1);|if (t == 3) return (a == 1 \&\& b == 2) \|\| (a == 2 \&\& b == 1) \|\| (a == 2 \&\& b == 2);|' gen_cert.cpp > $T/g_extra.cpp
sed 's|if (t == 3) return (a == 1 \&\& b == 2) \|\| (a == 2 \&\& b == 1);|if (t == 3) return (a == 1 \&\& b == 2);|' gen_cert.cpp > $T/g_drop21.cpp
sed 's|for (int c : rows\[i\]) cnt\[i\] += c != 0;|for (int c : rows[i]) cnt[i] += c != 0 \&\& c != 3;|' gen_cert.cpp > $T/g_cnt.cpp
sed 's|if (t == 1) return di == -1 \&\& b == 1;|if (t == 1) return (di == -1 \|\| di == -2) \&\& b == 1;|' gen_cert.cpp > $T/g_wext.cpp
for g in g_extra g_drop21 g_cnt g_wext; do
  if cmp -s gen_cert.cpp $T/$g.cpp; then echo "BAD: sed for $g did not apply"; bad=$((bad+1)); continue; fi
  g++ -O2 -fopenmp -o $T/$g $T/$g.cpp; d=$T/cert_$g; mkdir -p $d; hit=""
  for w in 3 4 5; do OMP_NUM_THREADS=6 nice $T/$g $w > $d/w$w.txt 2>/dev/null || true
    r=$(run $T/chk $d $w $w); hit="$hit w$w:$r"; done
  if echo "$hit" | grep -q FAIL; then res FAIL FAIL "certificate from wrong generator $g [$hit ]"; else res PASS FAIL "certificate from wrong generator $g [$hit ]"; fi
done
rm -rf $T; echo "mutation tests: $good as expected, $bad not as expected"; [ $bad -eq 0 ]
