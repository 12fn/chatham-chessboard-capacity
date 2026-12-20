# The full capacity of the m x n chessboard (Chatham's open problem)

## BLUF

D. Chatham, "How many mutually non-attacking, non-knight pieces can we place on an m x n chessboard?",
*Recreational Mathematics Magazine* 13(22) (2026) 21-30 (DOI 10.2478/rmm-2026-0002), determined the knight-free
capacity kf(m,n) and asked (Open problem 1) how much knights can add; the question goes back to Open question 1 of
D. Chatham, *Recreational Mathematics Magazine* 11(18) (2024) 1-16 (DOI 10.2478/rmm-2024-0001). We prove an exact
formula for the full capacity of every m x n board with m, n >= 3: knights add exactly one piece on 3a x (4b+2) and
3 x (4b+3) boards and nothing otherwise. The lower bound is a human proof; the upper bound is computer-assisted:
the reduction and widths 3 and 4 are kernel-checked in Lean 4, and widths 5-7 rest on a stored 34 MB certificate
verified by a standalone 183-line C checker (and by three independent transfer-matrix programs). Status: preprint
draft, not peer reviewed.

## Main result

Pieces: king, queen, rook, bishop, knight, white pawn, black pawn. Square (i, j) is row i from the top, column j.
Attacks are colour-blind and ignore blocking; a white pawn on (i, j) attacks (i-1, j±1), a black pawn (i+1, j±1).
full(m,n) is the largest number of pieces on the m x n board with no piece attacking another.

**Theorem.** For all m >= 3 and n >= 3, with T = ceil(2m/3) n,

| case | full(m,n) |
|---|---|
| n = 2 (mod 4), n >= 6 and 3 divides m | T + 1 |
| n even otherwise | T |
| m = 3 and n = 1 (mod 4) | 2n + 1 |
| m = 3 and n = 3 (mod 4) | 2n + 2 |
| n odd and m >= 4 | T + 2 - (m mod 3) |

**Corollary.** For m, n >= 3, full(m,n) - kf(m,n) is 0 or 1. It is 1 exactly on the boards 3a x (4b+2) (a, b >= 1)
and 3 x (4b+3) (b >= 0). This answers Chatham's question; his MiniZinc observation (difference at most 1) is true.

Together with full(m,n) = mn for m <= 2, the one-column case, and Chatham's two-column value 2 ceil(3m/4), this gives
the full capacity of every rectangular board.

**Agreement with Chatham's table.** The formula agrees with all 36 entries with 3 <= m, n <= 8 of Chatham's 2024
Table 2 (maxima found with MiniZinc models, queens, rooks, bishops, knights and pawns of both colours). The theorem
confirms that table with a proof.

**Credit for the lower bound.** The three-row knighted strip used in the lower bound is not new: reversing the rows and
exchanging pawn colours maps it to the bottom block of Chatham's construction in his 2024 Proposition 5, and the
arrangement of Lemma 4 of the paper is that construction. The other lower-bound patterns are Chatham's 2026 patterns.
What is new here is the matching upper bound.

## Verification status

| Part | How it is verified |
|---|---|
| Lower bound full >= f (all m, n >= 3) | Human proof (paper Section 2; Chatham's patterns and his 2024 Prop. 5 block). Machine-checked with the original seven-piece rules for 3 <= m, n <= 40 (`transfer-matrix/patterns.py`). Not in Lean. |
| Reductions (sub-boards, K/B/Q -> white pawn, rook relaxation) and the column-block cutting argument | Human proofs (paper Sections 3-4). Lean kernel-checked for arbitrary width (`legal_sub`, `count_split`, `upper_bound_of_widths567`). |
| Upper bound, width 3, all m | Lean kernel-checked (`ChathamCert.upper_bound_width3`). Also in the certificate. |
| Upper bound, width 4, all m | Lean kernel-checked (`ChathamCert.upper_bound_width4`). Also in the certificate. |
| Upper bound, widths 5, 6, 7, all m | Computer-assisted, not in Lean: stored certificate (`certificate/cert/`, 4,243,344 states, 248 rook-column sets) checked by `certificate/check_cert.c` (183 lines, no dependencies; 1.3 x 10^9 step inequalities), plus the human Lemma 9 (certificate implies the bound for all m). Three independently written transfer-matrix programs agree on every value. |
| Full theorem | Lean proves: (bound for widths 5, 6, 7) implies (bound for all n >= 3). Together with the certificate this gives the upper bound for all boards. |
| End-to-end sanity checks | Exhaustive search with the original rules on all 25 boards with m, n >= 3 and mn <= 30 (`transfer-matrix/brute.cpp`); CP-SAT optimality on boards up to 10 x 10 and several larger ones (paper Section 5.3, `audit/mysat.py`). |
| Mutation tests | Certificate checker: 35/35 as expected (`certificate/mutation_tests.sh`). Transfer-matrix programs: 24/24 rejected (`transfer-matrix/mutation_tests.sh`). Lean: four weakened finite checks, each rejected by the kernel (`lean/mutants/`). |
| Independent audit | One AI referee (`audit/AUDIT.md`): sound, with gaps G1-G4, all addressed in the paper (G3 by the certificate and the Lean part). Not a human referee. |

The Lean statement uses Chatham's coordinate rules for all seven piece types (`lean/ChathamCert/Main.lean`, section 1,
with the knight's last square corrected from Chatham's misprint (i+2, j+2) to (i+2, j+1)). All theorems depend only on
`propext`, `Classical.choice` and `Quot.sound` (the finite checks `check3`, `check4` only on `propext`); no `sorry`,
`admit`, `native_decide`, added axioms, `implemented_by` or `extern`.

## Guide to this repository

| Path | Contents |
|---|---|
| `paper/` | `paper.tex`, `paper.pdf`: the preprint (8 pages). Start here. |
| `certificate/` | `gen_cert.cpp` (untrusted generator), `cert/w3.txt`-`w7.txt` (the certificate, 34 MB, with `SHA256SUMS` and generator logs), `check_cert.c` (the standalone checker) and its output `check_cert.out`, `mutation_tests.sh` + `corrupt.py` + `mutation_tests.txt`, `REPORT.md` (certificate format, what the checker checks, the Lean part in detail). |
| `lean/` | `ChathamCert/Comp.lean` (finite checks by `decide +kernel`, core Lean only), `ChathamCert/Main.lean` (board model; widths 3 and 4), `ChathamCert/Reduction.lean` (all widths from widths 5-7), `Axioms.lean`, `build.sh`, `gen_potential.py` (untrusted generator of the width-3 potential embedded in Comp.lean), `mutants/`. |
| `transfer-matrix/` | The two original transfer-matrix programs (`rowdp.cpp`, `java/Check.java`), `verify.py` (compares them and checks the domination step), `patterns.py` (lower bound, m, n <= 40), `brute.cpp` + `brute_battery.sh` (original-rules exhaustive search), `mutation_tests.sh`, `out/` (all tables and outputs), `REPORT.md` (the working report; see its note at the top). |
| `audit/` | The independent audit: `AUDIT.md`, a third transfer-matrix program `mydp.cpp` with `myverify.py`, `mypatterns.py`, the CP-SAT model `mysat.py`, and `myout/` (outputs). |

## How to verify

Requirements: gcc/g++ with OpenMP, Python 3 (standard library), a JDK for `Check.java`, optionally OR-Tools for
`audit/mysat.py`, and Lean 4.33.1 with Mathlib for `lean/`.

### Certificate (widths 3-7)

```sh
cd certificate
sha256sum -c cert/SHA256SUMS                  # five OK lines
gcc -O2 -o check_cert check_cert.c && ./check_cert cert
#   PASS: widths 3..7, 248 rook-column sets, 4243344 states, 1323474799 triple checks: M_D(m) <= f(m,w) for all m >= 1
#   about 1 min, one core, 47 MB RAM
./mutation_tests.sh                           # ends with "mutation tests: 35 as expected, 0 not as expected" (about 1-3 min)
```

To regenerate the certificate (about 10 s on 6 cores; it should reproduce `cert/SHA256SUMS`):
`g++ -O2 -fopenmp -o gen_cert gen_cert.cpp && for w in 3 4 5 6 7; do ./gen_cert $w > w$w.txt; done`.

### Lean (widths 3, 4 and the reduction)

The build script compiles each file with `lean` inside an existing Mathlib project, without building anything there.
Set `FC` to a Lean 4.33.1 + Mathlib project directory in which `lake env` works (for example a fresh
`lake new <name> math` project pinned to `leanprover/lean4:v4.33.1`, after `lake exe cache get`).

```sh
FC=/path/to/lean-4.33.1-mathlib-project lean/build.sh
```

Expected: no errors, then seven `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]` or, for `check3`
and `check4`, `[propext]`. Time and memory: about 3-6 min in total (5 min 47 s on a loaded 32-core machine), peak RSS
17.7 GB, reached in `Comp.lean` (the width-3 potential check). Oleans go to `lean/build/` (ignored by
git). `lean/mutants/run.sh` (same `FC`) runs the four kernel mutation checks one after another, each up to about 18 GB
and 1-4 min.

### Transfer-matrix programs and sanity checks

From `transfer-matrix/` (about 5 min on 6 cores in total; the Java run is given an 8-16 GB heap):

```sh
python3 verify.py             # on the stored tables in out/: ends with "RESULT: ALL CHECKS PASS"
python3 patterns.py 40        # "patterns checked for 3<=m,n<=40: failures=0"
g++ -O2 -fopenmp -o rowdp rowdp.cpp && g++ -O2 -o brute brute.cpp && (cd java && javac Check.java)
for w in 3 4 5 6 7; do : > out/cpp_w$w.txt; for D in $(seq 0 $(( (1<<w) - 1 ))); do
    OMP_NUM_THREADS=6 ./rowdp $w 24 $D >> out/cpp_w$w.txt; done; done          # regenerates the C++ tables (~3 min)
(cd java && for w in 3 4 5 6 7; do java -Xmx16g Check $w 16 > ../out/java_w$w.txt; done)   # Java tables (~1 min)
python3 verify.py
./mutation_tests.sh           # ends with "not rejected: 0"
./brute_battery.sh 30 200     # original rules, all boards with m, n >= 3 and at most 30 cells
```

Regenerated tables are identical to the stored ones (checked for widths 3-5 for both programs while preparing this
repository; `git diff` shows any change).

## How to build the paper

```sh
tectonic paper/paper.tex
```

## Prior work and credit

**Prior-work audit (audited 19 December 2026).**

[Chatham’s 2024 Table 2](https://reference-global.com/download/article/10.2478/rmm-2024-0001.pdf#page=14) reports maxima including all 36 boards with 3 ≤ m,n ≤ 8. Omitting kings preserves the maximum because a pawn can replace a king. [Proposition 5 and Figure 13](https://reference-global.com/download/article/10.2478/rmm-2024-0001.pdf#page=10) already supply both lower constructions. Counting the period-four strip gives 2a(4b+2)+1 pieces on 3a×(4b+2) boards and 8b+8 on 3×(4b+3) boards, each one above the [knight-free optimum](https://reference-global.com/download/article/10.2478/rmm-2026-0002.pdf#page=6) in the stated ranges. [Chatham (2026)](https://reference-global.com/download/article/10.2478/rmm-2026-0002.pdf#page=9) proved 8 on 3×3 and 6a+2i for two columns with m = 4a+i, 0 ≤ i ≤ 3, and suggested a gap of at most one for wider boards from experiments.

Our contribution is the general upper proof and the exact classification of when the extra piece is possible.

The problem, the knight-free capacity kf(m,n), the two-column value and the knight-free lower-bound patterns are
D. Chatham's (RMM 2026, above). The question of the maximum number of mutually non-attacking pieces of mixed type is
Open question 1 of Chatham's 2024 paper, which also contains the knighted three-row block used here (Prop. 5), the
MiniZinc table of maxima for boards up to 8 x 8 (Table 2), and asymptotic upper bounds conditional on that table
(Props. 8 and 9). The paper also points out a misprint in the 2026 paper's definition of the knight and a small gap in
the printed proof of its Proposition 4 (cases m = 4, 5), which the same argument covers.

## What remains open

- A Lean formalisation of widths 5-7 (estimated feasible but large; it would need per-rook-set declarations to stay
  within memory) and of the lower-bound patterns.
- Chatham's 2024 Open questions 2 (boards on a cylinder or torus) and 3 (a graph-theoretic interpretation).
- A conceptual upper-bound proof without the transfer-matrix computation.

## AI-use disclosure

The constructions, proofs, programs, certificate and Lean formalisation were produced by AI agents (Anthropic's Claude
models) under the direction of the author, Finnegan Norris. The paper was drafted with AI assistance. An independent AI
agent audited the argument. Verification rests on the Lean kernel (widths 3 and 4, the reductions and the cutting
argument), on the standalone certificate checker and three independent programs (widths 5-7), and on the
original-rules brute force and CP-SAT checks. No human mathematician has checked the arguments line by line. The author
takes responsibility for the content.

## How to cite

```bibtex
@misc{Norris2026Chatham,
  author       = {Finnegan Norris},
  title        = {The full capacity of the $m\times n$ chessboard},
  year         = {2026},
  note         = {Preprint draft, not peer reviewed},
  howpublished = {\url{https://github.com/12fn/chatham-chessboard-capacity}}
}
```

See also `CITATION.cff`. Please also cite Chatham's 2024 and 2026 papers.

## License

Code, certificate data and Lean sources: Apache License 2.0 (`LICENSE`). Paper text (`paper/`): CC BY 4.0
(`LICENSE-paper`).
