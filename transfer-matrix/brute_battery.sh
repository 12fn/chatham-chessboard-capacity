#!/bin/bash
# True-rules exhaustive search on small boards: f(m,n) attainable, f(m,n)+1 not.  usage: brute_battery.sh [maxcells] [timeout_s]
cd "$(dirname "$0")"; MAXC=${1:-30}; TL=${2:-300}
f(){ python3 -c "
import sys;m,n=$1,$2
T=-(-2*m//3)*n
kf=T if n%2==0 else (T+1 if m==3 else T+2-(m%3))
print(kf+(1 if m%3==0 and n%4==2 and n>=6 else 0)+(1 if m==3 and n%4==3 else 0))"; }
for m in 3 4 5 6 7 8 9 10; do for n in 3 4 5 6 7 8 9 10; do
  if [ $((m*n)) -le $MAXC ]; then v=$(f $m $n)
    a=$(timeout $TL ./brute $m $n $v | head -1); b=$(timeout $TL ./brute $m $n $((v+1)) | head -1)
    echo "f($m,$n)=$v | ${a:-TIMEOUT} | ${b:-TIMEOUT}"; fi
done; done
