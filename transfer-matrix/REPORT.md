# Full capacity of the m×n board (Chatham, RMM 13(22) (2026) 21–30, Open problem 1)

Date: 2026-12-18. Everything referred to here is in this folder.

> **Note added for publication.** This is the working report written before the stored certificate
> (`../certificate/`) and the Lean formalisation (`../lean/`) existed, and before Chatham's 2024 paper had been read.
> Where it says that nothing is Lean-checked or that no certificate is stored, it is superseded: widths 3 and 4 and the
> reduction are now kernel-checked, and widths 5-7 are re-verified from a stored certificate by a standalone checker.
> The knighted strip S(n) below is **not new**: up to reversing the rows and exchanging pawn colours it is the bottom
> block of Chatham's construction in [Cha24, Prop. 5], and S(n) on top of layers is that construction. Our formula agrees
> with all 36 entries of [Cha24, Table 2] (m, n = 3..8). The paper (`../paper/`) is the definitive version.

## 0. Headline

**Main Theorem (computer-assisted; two independent programs; no Lean).** For all m ≥ 3 and n ≥ 3,

    full(m,n) = kf(m,n) + [3 | m and n ≡ 2 (mod 4) and n ≥ 6] + [m = 3 and n ≡ 3 (mod 4)],

where kf is Chatham's knight-free capacity (his Proposition 4): with T = ⌈2m/3⌉·n,
kf = T for n even; T+1 for n odd and m = 3; T + 2 − (m mod 3) for n odd and m > 3.
(For m ≤ 2 trivially full(m,n) = mn.)

This is exactly the formula conjectured from an earlier CP-SAT sweep of 144 boards. Consequences:

- **Goal (a):** full − kf ≤ 1 on every board with n ≥ 3 columns. Chatham's MiniZinc observation is true.
- **Goal (b):** the exact formula holds for *all* m and n ≥ 3, not just for fixed m. The difference is 1 exactly on
  3a × (4b+2) boards (a, b ≥ 1) and on 3 × (4b+3) boards (b ≥ 0), and 0 otherwise.
- Together with Chatham's own n = 2 statement (⌈3m/4⌉·2, in his Open problem 1 text) and the trivial n = 1 case, this
  gives the full capacity of every rectangular board, which is the question left open in [Cha24].

Status in one line: the lower bound is a human proof (explicit patterns, also machine-checked for 3 ≤ m,n ≤ 40);
the upper bound is a human reduction (Lemmas 1–4) to a finite transfer-matrix computation for widths 3–7, which
was run by two independently written programs (C++ and Java) that agree on all 3,968 compared table entries.
**Nothing is Lean-kernel-checked.**

## 1. Problem statement: checked against the paper

I did not need to fetch the paper: a full-text copy was read locally (the paper is open access, DOI 10.2478/rmm-2026-0002;
not redistributed here), and I read all of it. Confirmed from that text:

- Pieces K, Q, R, B, N, white pawn, black pawn. Attacks are colour-blind and defined purely by coordinates, so there
  is no blocking. Square (i,j) = row i from the top, column j. White pawn at (i,j) attacks (i−1,j±1); black pawn
  attacks (i+1,j±1). An m×n board has m rows and n columns; pawns move along columns, so the board is not
  transposable.
- Proposition 4 (knight-free capacity) is as quoted above, for m ≥ 3, n ≥ 2.
- Open problem 1, verbatim: "Experimentation with MiniZinc suggests that for boards with more than two columns, the
  difference is at most 1. How much difference is there between the knight-free capacity and the full capacity?"
- One typo in the paper: the knight's last attacked square is printed "(i+2, j+2)"; it must be (i+2, j+1) (the
  sentence before it describes the usual 2×3 / 3×2 corner move). I use the usual knight.

I did not re-read [Cha24]; the claim that the full-capacity problem is the open problem of [Cha24] is taken from the
2026 paper's introduction ("a problem that is still open").

One web search (the two capacity terms plus Chatham) found only Chatham's own papers. That is a light novelty check,
not a literature search; an earlier wider search (arXiv, zbMATH, Zenodo, OEIS, GitHub trackers) also found nothing.

## 2. Proof

Notation: f(m,n) is the right-hand side of the Main Theorem for m ≥ 3 and f(m,n) = mn for m ≤ 2; t = ⌈2m/3⌉.

### 2.1 Lower bound full(m,n) ≥ f(m,n)  — human proof, plus machine check for 3 ≤ m,n ≤ 40

All patterns use only pawns and knights, so only local attacks need checking. Rows and columns are numbered from 0
here; W = white pawn, P = black pawn.

- **Layer** (Chatham): rows ≡ 0 (mod 3) all W, rows ≡ 1 all P, rows ≡ 2 empty. Each W attacks the empty row above
  it (or off the board), each P the empty row below. Size tn.
- **Loopy with roofs** (Chatham, n odd): as in his Section 2; sizes tn+1 for m ≡ 1 (mod 3) and tn+2 for 3 | m, m ≥ 6.
- **The knighted strip S(n)** (Chatham 2024, Prop. 5, rows reversed, colours swapped) on 3 rows, period 4 in the columns:

      row 0:  W . W .  W . W . …
      row 1:  W N W .  W N W . …
      row 2:  P P P .  P P P . …

  Legal: a W in row 1 (column ≡ 0 or 2) attacks row 0 in columns ≡ 1 or 3, which are empty. The W in row 0 and the P
  in row 2 attack off the board. A knight at (1, c), c ≡ 1, attacks (0, c±2) and (2, c±2), columns ≡ 3, empty; its
  other moves leave the 3 rows. Size: 8 per full period, and 3, 5, 8 on the first 1, 2, 3 columns of a period, so
  |S(n)| = 2n + [n ≡ 1 or 2 (mod 4)] + 2·[n ≡ 3 (mod 4)]. Hence full(3,n) ≥ f(3,n) for all n ≥ 3.
- **S(n) on top of layers** (Chatham 2024, Prop. 5, same symmetry), for m = 3a, n ≡ 2 (mod 4): rows 0–2 = S(n), then (empty, all W, all P) repeated
  a−1 times. Row 3 is empty, so the P of row 2 and the W of row 4 attack nothing; the knights sit in row 1 and reach
  only rows 0, 2, 3. Size 2n+1 + 2n(a−1) = tn + 1.

Which pattern is used for which (m,n) is the function `pattern(m,n)` in `patterns.py`.
`patterns.py 40` builds it for every 3 ≤ m,n ≤ 40, checks legality with the paper's original attack rules for all
seven piece types, and checks the count equals f(m,n): 0 failures.

### 2.2 Upper bound full(m,n) ≤ f(m,n)

**Lemma 1 (sub-boards; human).** The restriction of a legal arrangement to any sub-rectangle is a legal arrangement
of that sub-board, because attacks depend only on coordinate differences. So if the columns are cut into consecutive
blocks of widths n₁,…,n_k, then full(m,n) ≤ Σ full(m,n_i).

**Lemma 2 (piece reduction; human).** Replacing a king, bishop or queen by a white pawn on the same square keeps
an arrangement legal: the white pawn attacks only (i−1, j±1), which each of K, B, Q attacks too, and what attacks
the square does not depend on what stands on it. So some maximum arrangement uses only W, P, N, R.
(Rooks cannot be removed this way. The computation below shows why care is needed: a rook model that is too loose
gives wrong, larger values at widths 3, 4, 5.)

**Lemma 3 (rook relaxation; human).** Let an arrangement use only W, P, N, R, and let D be the set of columns
containing a rook. Then: (i) a row containing a rook contains nothing else; (ii) every other row is empty in the
columns of D. Call a row sequence **D-admissible** if each row is either *ordinary* (symbols W, P, N, empty in D) or
a *rook row* (exactly one piece, in a column of D), and no piece is attacked by a piece of another row, where W, P, N
attack as usual and a rook-row piece attacks nothing outside its row but can be attacked. Every legal arrangement is
D-admissible for its D. So full(m,w) ≤ max over D ⊆ {columns} of M_D(m), the maximum size of a D-admissible
arrangement with m rows and w columns. (This only relaxes: it forgets the rook's column attack beyond (ii) and allows
several rooks in one column.)

**Transfer matrix.** In a D-admissible arrangement pieces of different rows interact only at row distance 1 (pawns,
knight moves (1,2)) or 2 (knight moves (2,1)). Let v_k(A,B) be the maximum size of a D-admissible arrangement on k
rows whose last two rows are A, B (v_0 is 0 at (empty, empty), −∞ elsewhere; virtual empty rows above the board
change nothing). Then v_{k+1} = 𝓜 v_k for a max-plus linear operator 𝓜, and M_D(k) = max v_k.

**Lemma 4 (domination; human).** 𝓜 is monotone and commutes with adding a constant. So if for one k₀
v_{k₀} ≤ v_{k₀−3} + 2w holds coordinatewise (with −∞ ≤ anything, finite ≰ −∞), it holds for every k ≥ k₀, and then
M_D(m) ≤ M_D(m−3) + 2w for all m ≥ k₀.

**Finite computation (computer; see §3).** For each w ∈ {3,4,5,6,7} and each of the 2^w sets D:
(C1) there is a k₀(D) ≤ 12 with v_{k₀} ≤ v_{k₀−3} + 2w coordinatewise;
(C2) M_D(m) ≤ f(m,w) for every 1 ≤ m ≤ 16.

**Proposition 5 (fixed width; computer-assisted).** full(m,w) ≤ f(m,w) for all m ≥ 1 and w ∈ {3,…,7}.
Proof. Fix D. For m ≤ 16 this is (C2). For m > 16 ≥ max(k₀,7), induction: M_D(m) ≤ M_D(m−3) + 2w ≤ f(m−3,w) + 2w
= f(m,w); the last equality holds for m−3 ≥ 4 (the only irregular values of f in m are at m ≤ 3). Then Lemmas 2, 3. ∎

**Proof of the upper bound for all n ≥ 3 (human, given Proposition 5).** n = 3 is Proposition 5. For n ≥ 4 write
n = 4b + r, b ≥ 1, 0 ≤ r ≤ 3, and cut the columns into b−1 blocks of width 4 and one block of width 4+r ∈ {4,…,7}.
By Lemma 1 and Proposition 5 (f(m,4) = 4t):

    full(m,n) ≤ 4t(b−1) + f(m,4+r) = tn + (f(m,4+r) − t(4+r)).

The excess f(m,w) − tw depends on w only through w mod 4 once w ≥ 4 (n odd/even, n ≡ 2 with n ≥ 6, n ≡ 3), so the
right-hand side is f(m,n). `verify.py` also checks this identity numerically for m < 400, 4 ≤ n < 200. ∎

Why width-4 blocks and not Chatham's width-2 blocks: with knights the m×2 board holds 2⌈3m/4⌉ > 2⌈2m/3⌉, so
2-column strips lose. Width 4 is the smallest width at which full = kf = tn for every m.

## 3. The computation and how it was checked

| file | role |
|---|---|
| `rowdp.cpp` | generator. Bitmask rows over {., W, P, N}; state = (3-valued summary of row k−1, row k); one run per (w, D). |
| `java/Check.java` | independent second implementation: different language, rows as symbol arrays over {., W, P, N, R}, attacks from a coordinate-level `attacks(type, di, dj)`, state = the full pair of rows (no summarising), different loop structure. |
| `verify.py` | reads both programs' tables, checks (C1), (C2), equality M_∅(m) = f(m,w), every rook-column set present, both tables equal entry by entry, and the two arithmetic identities used in §2.2. |
| `patterns.py` | lower-bound patterns, original 7-piece rules, 3 ≤ m,n ≤ 40. |
| `brute.cpp`, `brute_battery.sh` | exhaustive search with the **original rules and all seven piece types** (real rooks, bishops, queens, no lemma used) on small boards: f attainable, f+1 not. Tests Lemmas 2–3 and the model end to end. |
| `mutation_tests.sh` | attempts to break the check (below). |
| `out/` | all outputs. |

Results (`out/`):

- `verify.py`: ALL CHECKS PASS. Largest first domination step k₀: 12 (w=3), 5 (w=4), 11 (w=5), 8 (w=6), 11 (w=7);
  C++ and Java agree on k₀ for every D. 248 rook-column sets, 3,968 table entries compared (m ≤ 16), all equal.
  C++ tables go to m = 24.
- Rook-free maxima M_∅(m) equal f(m,w) for every m ≤ 24, w = 3..7. Sets D ≠ ∅ never beat f (they tie it only at m = 3).
- Extra consistency run not used in the proof: width 8, D = ∅, m ≤ 13 gives 8, 16, 16, 24, 32, 32, …, 72 = f(m,8).
- The 144 CP-SAT optima of an earlier independent CP-SAT sweep (original rules) all equal f.
- Brute force with original rules: 25 boards, all agree with f (§6).

**Mutation tests** (`out/mutation_tests.txt`): 24 mutations, all rejected.
- Rule mutations in the C++ program (5 kinds) and in the Java program (4 kinds): drop knight (1,2) moves, drop knight
  (2,1) moves, drop black-pawn attack, drop white-pawn attack, let rook rows use any column. Each is rejected by
  `verify.py` at widths 3–6, with two exceptions that are real mathematics rather than checker blindness:
  dropping the knight's (2,1) moves changes nothing at width 4, and the loose rook model changes nothing at width 6.
  Both are rejected at the other three widths.
- Table corruptions at widths 3, 5, 7: one maximum +1, one maximum −1 (caught by the cross-check), domination flags
  removed, one rook-column set deleted. All rejected.

A point that cost me a wrong first model: treating a rook as "a lone inert piece in its row" with no column
condition gives 9 on 3×4 and 21 on 9×3, above the true 8 and 20. The D-model of Lemma 3 fixes this, and the brute
force with real rooks confirms the true values.

## 4. What was NOT achieved

- **No Lean.** The finite computation has up to about 415,000 states per rook-column set at width 7 (128 sets) and
  the kernel would also need a formalised board model and a soundness proof of the transfer matrix. I judged that
  infeasible in this run and did not start it. Nothing here is kernel-checked.
- **No stored certificate file.** The "certificate" is the computation itself, reproduced by a second program. A
  dumped potential vector with a small checker would be a cleaner artefact; I did not build it.
- The two programs were written by the same agent in the same session. They differ in language, state space and how
  attacks are encoded, and they are tied to ground truth by the original-rules brute force and by the earlier CP-SAT
  data, but this is not review by a second party.
- The human parts (Lemmas 1–4, the strip identity, the pattern legality arguments) have not been read by anyone else.
- Chatham's lower-bound patterns and his n = 2 claim are cited, not re-proved (the patterns are re-checked by
  machine for m,n ≤ 40; the n = 2 claim is not checked at all here).
- Novelty was checked only lightly (see §1).

## 5. How to re-run everything

From this folder (about 5 minutes on 6 cores, the Java run is given a 16 GB heap and the optional width-8 run needs about 5 GB):

    g++ -O2 -fopenmp -o rowdp rowdp.cpp && g++ -O2 -o brute brute.cpp && (cd java && javac Check.java)
    mkdir -p out
    for w in 3 4 5 6 7; do : > out/cpp_w$w.txt; for D in $(seq 0 $(( (1<<w) - 1 ))); do
        OMP_NUM_THREADS=6 nice ./rowdp $w 24 $D >> out/cpp_w$w.txt; done; done              # ~3 min
    (cd java && for w in 3 4 5 6 7; do nice java -Djava.util.concurrent.ForkJoinPool.common.parallelism=5 \
        -Xmx16g Check $w 16 > ../out/java_w$w.txt; done)                                      # ~1 min
    python3 verify.py            # must end with "RESULT: ALL CHECKS PASS", exit 0
    python3 patterns.py 40       # must print failures=0
    ./mutation_tests.sh          # must end with "not rejected: 0"
    ./brute_battery.sh 30 200    # original-rules exhaustive search, boards up to 30 cells, 200 s per search
    OMP_NUM_THREADS=5 nice ./rowdp 8 13 0   # optional width-8 consistency run

## 6. Original-rules brute force (result)

`out/brute_battery.txt`: all 25 boards with m,n ≥ 3 and at most 30 cells (3×3 … 3×10, 4×3 … 4×7, 5×3 … 5×6,
6×3 … 6×5, 7×3, 7×4, 8×3, 9×3, 10×3). On each, exhaustive search with all seven piece types and real rooks finds
f(m,n) pieces and proves f(m,n)+1 impossible. No timeouts. This includes 3×4 and 9×3, the boards where the
too-loose rook model was wrong, and the difference-1 boards 3×3, 3×6, 3×7, 3×10.

