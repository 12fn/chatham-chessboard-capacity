# Certificate, standalone checker and Lean formalisation

Result being certified (Chatham, RMM 13(22) (2026) 21-30, Open problem 1): for all m, n >= 3,
`full(m,n) = f(m,n) = kf(m,n) + [3|m, n=2 (mod 4), n>=6] + [m=3, n=3 (mod 4)]`.

Paths below are relative to this folder (`certificate/`) unless they start with `../`.

## Status in one table

| Part | Status |
|---|---|
| Lower bound (patterns) | human proof (paper §2); machine-checked for 3 ≤ m,n ≤ 40 by `../transfer-matrix/patterns.py`. Not in Lean. |
| Lemmas 1–3 (sub-boards, K/B/Q→W, rook relaxation) | human proofs (paper §3). **Lean: Lemma 1 for column blocks, and Lemmas 2–3 in the form "every legal board gives an admissible row sequence", for arbitrary width — kernel-checked.** |
| Lemma 4 (certificate ⇒ bound for all m) | human proof (paper Lemma 9). Not in Lean for widths 5–7. |
| Widths 3–7 finite computation (G3) | **CLOSED: certificate dumped to files and re-verified by a new 183-line C checker (`PASS`); 35/35 mutation tests behave as expected.** Computer-checked outside Lean. |
| Width 3 upper bound, all m | **Lean kernel-checked** (`ChathamCert.upper_bound_width3`). |
| Width 4 upper bound, all m | **Lean kernel-checked** (`ChathamCert.upper_bound_width4`). |
| Reduction: widths 5,6,7 ⇒ all n ≥ 3 | **Lean kernel-checked** (`ChathamCert.upper_bound_of_widths567`, hypotheses H5, H6, H7). |
| Widths 5, 6, 7 | computer-checked only (certificate + `check_cert.c`; three earlier programs agree). Not in Lean. |

## 1. Certificate and standalone checker (audit gap G3)

Files:

| file | role |
|---|---|
| `gen_cert.cpp` | generator (untrusted). New code, shares nothing with `rowdp.cpp` / `Check.java`. Full-pair states, exact DP v_k. |
| `cert/w3.txt … w7.txt` | the certificate, 34 MB total; `cert/SHA256SUMS`; `cert/gen_w*.log` (rows, states, K per D) |
| `check_cert.c` | the checker, 183 lines of C, no dependencies |
| `check_cert.out` | its output |
| `mutation_tests.sh`, `corrupt.py`, `mutation_tests.txt` | mutation tests and their output |

**Certificate format.** For each width w and each rook-column set D (bitmask, 0..2^w−1, in order) a header
`D <mask> K <K> rows <R> states <S>` and K+1 lines `k <S chars>`, char = `'0'+v_k(state)` or `.` for −∞.
Rows in canonical order (ordinary rows over {., W, P, N} with D-cells empty, by base-4 code; then rook rows by column);
states = pairs (A above B) compatible at row distance 1, A-major order. K = first k ≥ 6 with v_k ≤ v_{k−3} + 2w.
D = ∅ state counts 590 / 3235 / 21238 / 130689 / 785843 (w = 3..7); max K over D: 12, 6, 11, 8, 11 (same k0 as the
claim and the audit). The certificate's per-level maxima agree with `../transfer-matrix/out/cpp_w*.txt` on all 1,516
(w, D, k) entries.

**What the checker does.** It reads only the numbers. It rebuilds rows, distance-1 and distance-2 compatibility and the
state list from a 10-line `att(type, di, dj)` (W: (−1,±1); P: (1,±1); N: 8 knight moves; rook-row piece: nothing), then
checks for every (w, D):
- C0: every D present in order, K ≥ 6, row and state counts match its own rebuild, line lengths exact;
- C1: u_0(empty, empty) ≥ 0;
- C2: for k < K and every compatible triple (A,B,C) with u_k(A,B) finite: u_{k+1}(B,C) ≥ u_k(A,B) + |C|;
- C3: every finite u_m ≤ f(m,w) for 1 ≤ m ≤ K (f written out in the checker);
- C4: u_K finite ⇒ u_{K−3} finite and u_K ≤ u_{K−3} + 2w;
- plus the identity f(m,w) = f(m−3,w) + 2w for 7 ≤ m ≤ 3000 (sanity; it is a human lemma).

C0–C4 imply M_D(m) ≤ f(m,w) for all m ≥ 1 (paper Lemma 9: extend u_m := u_{m−3} + 2w; C4 + monotonicity give C2 at
all levels; induction on rows; f's period-3 identity for m ≥ 7).

**Result** (`check_cert.out`, 46 s, 1 core, 47 MB RSS):

    PASS: widths 3..7, 248 rook-column sets, 4243344 states, 1323474799 triple checks: M_D(m) <= f(m,w) for all m >= 1

**Mutation tests** (`mutation_tests.txt`): **35 as expected, 0 not as expected.**
- A. corrupted certificates vs the real checker, all rejected (at w=3 and w=5; `maxup` also at w=7): C1 (u_0(∅,∅) := −∞),
  C2 (one value lowered), C2inf (one value := −∞), C3 (+1 on every finite value at levels ≥ 1 — consistent for C1, C2,
  C4, only C3 sees it), C4 (last level dropped, so domination is claimed one level too early), K5 (K = 5), delD, swapD,
  short line, maxup (one maximum +1).
- B. each check load-bearing: checker with C1 / C2 / C3 / C4 disabled (sed) *accepts* the corresponding corruption.
- C. rule mutations inside the checker on the true certificate, all rejected: knight without (1,2) moves, knight
  without (2,1) moves, no W attack, no P attack, D ignored.
- D. certificates from a wrong generator, all rejected: extra knight move (2,2) [rejected w=3,4,5], extra W move (−2,±1)
  [w=3,4,5], knights not counted [w=3,4,5], knight without (2,1) moves [w=3,5; accepted at w=4 — a known equivalent
  mutant: those moves change no value at width 4, also seen in the claim's own mutation tests].

Re-run (from this directory): `g++ -O2 -fopenmp -o gen_cert gen_cert.cpp && for w in 3 4 5 6 7; do OMP_NUM_THREADS=6
nice ./gen_cert $w > cert/w$w.txt 2> cert/gen_w$w.log; done` (~10 s), `gcc -O2 -o check_cert check_cert.c && ./check_cert
cert` (~46 s), `./mutation_tests.sh` (~3 min).

What the checker does NOT check: Lemmas 1–3 and Lemma 9 (human; Lemmas 1–3 are in Lean, see below), the lower bound,
and the column-block arithmetic (human; in Lean).

## 2. Lean (`../lean/`)

Files: `../lean/ChathamCert/Comp.lean` (core Lean only; finite checks by `decide +kernel`, 126 KB incl. a 122 KB hex
literal), `../lean/ChathamCert/Main.lean` (391 lines, Mathlib), `../lean/ChathamCert/Reduction.lean` (103 lines),
`../lean/Axioms.lean`, `../lean/gen_potential.py` (untrusted generator of the width-3 potential; `python3 gen_potential.py 3 2`), `../lean/build.sh`.

**Formal model** (`Main.lean` §1, the trusted statement): `Piece` = K Q R B N W P; `attacks : Piece → ℤ → ℤ → ℤ → ℤ →
Prop` written from the paper's coordinate rules (knight typo corrected to (i+2, j+1)); `Board m n := Fin m → Fin n →
Option Piece`; `Legal a` := for all distinct squares s ≠ t holding pieces p, q, ¬ attacks p s t; `count a` := number of
occupied squares; `f m n` := the explicit formula (mn for m ≤ 2).

**Theorems (all kernel-checked):**
- `ChathamCert.upper_bound_width3 {m} (a : Board m 3) (h : Legal a) : count a ≤ f m 3`
- `ChathamCert.upper_bound_width4 {m} (a : Board m 4) (h : Legal a) : count a ≤ f m 4`
- `ChathamCert.upper_bound_of_widths567 (H5 H6 H7) : ∀ m n (a : Board m n), 3 ≤ n → Legal a → count a ≤ f m n`,
  where `Hw : ∀ m (a : Board m w), Legal a → count a ≤ f m w`
- supporting: `legal_sub`, `count_split` (Lemma 1, column blocks), `attacks_shift`, `f_split`
  (f m n = f m 4 + f m (n−4), n ≥ 8), `matt_sound` (Lemma 2 form), `valid_absRow` (Lemma 3), `compat_absRow`,
  `tripleOK_spec`, `check3`, `check3_empty`, `check4`.

**How the finite part is done (differs from the C certificate):**
- Width 4: `check4 : tripleOK 4 P4 = true` — for every D and every triple of consecutive admissible rows, at most 8
  pieces. Then blocks of 3 rows give count ≤ 8⌊m/3⌋ + 4(m mod 3) = f m 4 (no domination step needed).
- Width 3: a single potential φ_D on states, values in {−3..2}, φ_D(∅,∅) = 0, with φ_D(B,C) ≥ φ_D(A,B) + |C| − 2 on
  every step (`check3`, `check3_empty`); telescoping gives count ≤ 2m + 2, and count ≤ 3m handles m ≤ 2.
- The board → row-sequence soundness (rows of a legal board are D-admissible with D = rook columns; consecutive rows
  compatible at distances 1, 2; count = sum of row counts) is proved for arbitrary width.

**Axioms** (`../lean/build.sh`, pasted verbatim):

    'ChathamCert.upper_bound_width3' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ChathamCert.upper_bound_width4' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ChathamCert.check3' depends on axioms: [propext]
    'ChathamCert.check4' depends on axioms: [propext]
    'ChathamCert.upper_bound_of_widths567' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ChathamCert.legal_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ChathamCert.count_split' depends on axioms: [propext, Classical.choice, Quot.sound]

No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern` anywhere (grep-checked).

**Lean mutation sanity checks** (mutated copies of `Comp.lean`; diffs in `../lean/mutants/`, script `../lean/mutants/run.sh`).
Each must make the kernel reject a `decide +kernel` theorem, and each did:

| mutant | change | result |
|---|---|---|
| CompM3 | width-3 step `… ≤ t3 D B C + 2` → `+ 1` (rate 2 → 1) | `check3` rejected (177 s, 17.7 GB) |
| CompM5 | width-3 cap `t3 D A B ≤ 5` → `≤ 4` (bound 2m+2 → 2m+1) | `check3` rejected (204 s, 17.7 GB) |
| CompM6 | potential entry t3(∅;∅,∅) 3 → 2 (last hex digit of `pot3`) | `check3_empty` rejected (211 s) |
| CompM4 | width-4 `cnt A + cnt B + cnt C ≤ 8` → `≤ 7` | `check4` rejected (74 s, 4.0 GB, see note) |

Note on CompM4: the sed also renamed `check3` to `check3x`, so that run still contains the width-3 check; it was
rejected at `check4` (line 69) after 74 s, and elaboration stopped there, which also suggests the width-4 check alone costs about a
minute and ~4 GB; the 17.7 GB peak of the full file comes from the width-3 potential check (shifting the packed 61 KB
table).

**Build** (Lean v4.33.1 + Mathlib; `FC` must point to a project where `lake env` works):

    FC=/path/to/lean-4.33.1-mathlib-project ../lean/build.sh     # Comp.lean ~3 min, ~17.7 GB peak RSS; then Main, Reduction, axioms

**Not done in Lean:** widths 5–7 (so the full theorem in Lean is conditional on H5, H6, H7); the lower-bound patterns;
Lemma 1 for row blocks (not needed). Estimate for width 5: rows 1024 (vs 256), so the per-row filter work in the
current `tripleOK` grows ~25× over width 4 (width 4 alone: ~1 min, ~4 GB); a period-3 potential would be needed (rate
10/3) plus a separate 3-row check for m = 3 (f(3,5) = 11 is below the periodic value), and the current single
packed-Nat table indexed by (5^w)² would be 156 MB, so it needs per-row tables. Kernel memory grows with the work
(17.7 GB for the width-3 potential check), so a width-5 run in one declaration could exceed the 40 GB cap; it should be
split into one declaration per rook-column set. I did not start it.

