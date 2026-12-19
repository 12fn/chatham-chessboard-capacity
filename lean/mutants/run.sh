#!/bin/bash
# Lean mutation sanity checks: each diff weakens one finite check in ChathamCert/Comp.lean; the kernel must then
# reject a `decide +kernel` theorem (the run must report an error). Each run needs up to about 18 GB of RAM and
# 1-4 min; they run one after another. Needs FC as in ../build.sh.
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d)
for m in CompM3 CompM5 CompM6 CompM4; do
  cp "$H/../ChathamCert/Comp.lean" "$T/$m.lean"; patch -s "$T/$m.lean" "$H/$m.diff"
  echo "== $m"
  if (cd "$FC" && PATH=$HOME/.elan/bin:$PATH nice lake env lean "$T/$m.lean" 2>&1 | grep -m1 "error"); then
    echo "$m: rejected by the kernel (expected)"
  else
    echo "$m: NOT rejected (unexpected)"
  fi
done
rm -rf "$T"
