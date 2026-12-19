#!/bin/bash
# Kernel-check the Lean development (widths 3 and 4, and the reduction to widths 5-7) and print the axiom report.
# Needs FC = a Lean 4.33.1 + Mathlib project directory in which `lake env` works; nothing is built there.
# ChathamCert/Comp.lean (core Lean, `decide +kernel`) takes about 3 min and about 18 GB of RAM; the rest is fast.
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
set -e
L=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$L/build/ChathamCert"
if grep -nE '\bsorry\b|\badmit\b|native_decide|implemented_by|@\[extern|^\s*axiom ' "$L"/ChathamCert/*.lean; then
  echo "FORBIDDEN CONSTRUCT FOUND"; exit 1
fi
cd "$FC"
for f in Comp Main Reduction; do
  echo "== ChathamCert/$f"
  PATH=$HOME/.elan/bin:$PATH lake env bash -c \
    "LEAN_PATH=$L/build:\$LEAN_PATH nice lean -R $L -o $L/build/ChathamCert/$f.olean $L/ChathamCert/$f.lean"
done
echo "== axioms"
PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/build:\$LEAN_PATH lean $L/Axioms.lean"
