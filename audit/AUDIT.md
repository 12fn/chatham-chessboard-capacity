# Referee audit: full capacity of the m×n board (Chatham, RMM 13(22) (2026) 21–30, Open problem 1)

Date: 2026-12-18. Auditor files: this folder. The audited programs: `../transfer-matrix/`
was only read. Nothing was posted or filed.

**Claim:** for all m, n ≥ 3, full(m,n) = kf(m,n) + [3|m, n≡2 (mod 4), n≥6] + [m=3, n≡3 (mod 4)].

## Verdict: SOUND WITH GAPS (all minor, none affects correctness)

I found no flaw. Each step of the reduction holds up when checked by hand, and the finite computation is reproduced by
my own third program, written from the paper's rules. My program agrees with both of the claim's programs on every
table entry and every domination flag. Status: **computer-assisted, no Lean**. Lemmas 1–4 and the arithmetic are
human arguments, which I checked by hand. The finite part was computed by three independent programs: the claim's
C++ and Java programs, plus mine.

## What I re-ran (in `audit/`)

| item | result |
|---|---|
| Rebuilt and re-ran the claim's `rowdp` (w=3..7, every D, m≤24), `Check.java` (m≤16) and `verify.py` (`rerun/`) | `ALL CHECKS PASS`, exit 0. All 10 output tables are **byte-identical** to the ones in `../transfer-matrix/out/`. k0 = 12, 5, 11, 8, 11 for w = 3..7. Peak RSS 1.0 GB. |
| Claim's `patterns.py 40` | failures = 0 |
| Claim's `brute` (original rules, all 7 piece types) on 3×3 (9), 3×6 (14), 3×7 (17), 4×5 (17), 6×4 (17): f+1 is impossible; 3×7 reaches 16 | all as claimed |
| **My own transfer-matrix program** `mydp.cpp`. Written from scratch from the paper's coordinate rules. State = the full pair of rows. Attack masks come from a coordinate-level `att()`. Run for w=3..7, every D, m≤16. Checker: `myverify.py`, with its own f written from Prop. 4. | For every (w,D): M_D(m) ≤ f(m,w) for m≤16; M_∅(m) = f(m,w); a domination step exists, with max k0 = 12, 5, 11, 8, 11. **0 mismatches** with Check.java's maxima, and 0 mismatches in the domination flags, over all 3,968 (w,D,m) entries. No domination flag ever goes from 1 back to 0, as Lemma 4 requires. |
| My program in a **looser** model (`mydp w 16 1`: rook-row pieces also cannot be attacked, i.e. strictly fewer constraints) | Still M_D(m) ≤ f for all D and m≤16, and domination holds for every D (max k0 = 12, 5, 11, 11, 11). So the bound does not depend on the "rook can be attacked" constraint either. |
| **My own CP-SAT model** `mysat.py` (ortools 9.15). **Original rules**: all 7 piece types, real rooks, bishops and queens, no lemma used. | **w=5, m=3..15: all 13 OPTIMAL and equal to f.** Also OPTIMAL and equal to f on 11×3, 13×3, 15×3, 13×6, 15×6, 18×6, 11×7, 15×7, 3×19, 3×22, 3×23, 6×22, 15×10. Of these, 3×19, 3×22, 3×23, 6×22, 15×6, 18×6 and 15×10 are difference-1 or n≡3 boards, and most of these boards were not in the earlier exploratory sweep. |
| **My own lower-bound constructions + legality checker** `mypatterns.py`. Built from the paper's 1-indexed descriptions (layer, loopy, loopy with roofs) and from the REPORT's description of S(n), not from `patterns.py`. Has negative controls. | 3 ≤ m,n ≤ 40: every pattern is legal and has exactly f(m,n) pieces. |
| Decomposition arithmetic with my own f: (b−1)f(m,4)+f(m,4+r) = f(m,n) for 3≤m<400, 4≤n<300; f(m,w)=f(m−3,w)+2w for m≥7, w=3..7; f(m,4)=4⌈2m/3⌉ | 0 failures. The period identity first fails at m ≤ 6, e.g. (4,3), (5,5), (6,5). This does not matter, because the induction only starts at m ≥ 17. |

## Step-by-step findings (checked by reasoning)

1. **Sub-boards (Lemma 1).** Sound. An attack depends only on the two squares, because there is no blocking. So a
   legal arrangement restricted to a set of columns is legal on that sub-board. For a rook this means its restricted
   row and column. Hence full(m,n) ≤ Σ full(m,n_i).
   The block sums are right for every residue. For n = 4b+r (b≥1), the cut is b−1 blocks of width 4 and one of
   width 4+r. The excess f(m,w) − w⌈2m/3⌉ depends only on whether w is even, on w mod 4, and on m. It is:
   - r=0: 0;
   - r=2 (w=6): [3|m];
   - r odd, m>3: 2−(m mod 3);
   - r=1, m=3: 1;
   - r=3, m=3: 2.

   n itself has the same parity and residue as 4+r, and n≡2 forces n≥6. Edge cases: n=3 is Prop. 5 directly.
   n=5, 6, 7 are a single block of width 5, 6, 7. n=4 is a single width-4 block.
2. **Piece reduction (Lemma 2).** Sound at every square, edges included. W at (i,j) attacks only (i−1,j±1). K
   attacks these (Chebyshev distance 1), B attacks them (the same sum or difference diagonal), and so does Q. Off the
   board the attack is empty, and ∅ ⊆ anything. Whether a square is attacked depends only on the other pieces, so the
   new W is not attacked, and its own attacks are a subset of what the old piece attacked.
3. **Rook relaxation (Lemma 3).** Sound as an upper bound. A rook's row holds nothing else, so a rook row has exactly
   one piece. A rook's column holds nothing else, so with D = the set of rook columns, every non-rook row is empty on
   D. This condition is global and the same for all m rows, so the DP encodes it by restricting the alphabet of
   ordinary rows; no window is needed. Dropped constraints: two rooks in one column, and rook-to-rook column attacks.
   Dropping them only loosens the model. No constraint was added: rook rows can be attacked by W, P and N, as in
   reality, and my looser run shows that even this constraint is not needed.
   Minor omission in the text: the lemma only constrains pieces in *different* rows. It should also say that W, P
   and N never attack inside their own row, since every attack vector of theirs has di ≠ 0. True and trivial.
4. **Transfer matrix.** The window is adequate.
   - Row distance 1 covers both pawns and the knight's (±1,±2) moves.
   - Row distance 2 covers the knight's (±2,±1) moves.
   - Rook-row pieces attack nothing across rows, and bishops and queens were removed by Lemma 2.

   So in the model nothing interacts beyond row distance 2.
   In rowdp, row k−1 is compressed to {empty, non-knight, knight} per cell. That is exactly what row k+1 can see:
   knight sources and occupied targets. So the compression is an exact quotient. My program and Check.java use
   uncompressed pairs and agree everywhere.
   Rook rows are coded as a lone W, and the upward W attack is explicitly waived for them. A W attacks nothing
   downward, so this coding adds no false constraint. Virtual empty rows above the board and a free bottom boundary
   are both correct.
5. **Domination (Lemma 4).** Sound. The step is v_{k+1}(B,C) = max_A [v_k(A,B) + |C|] over compatible triples, a
   max-plus linear map 𝓜. It is (a) monotone: u ≤ v coordinatewise gives 𝓜u ≤ 𝓜v, because each output is a max of
   inputs plus fixed constants, and −∞ entries only drop terms. It also (b) commutes with adding a constant:
   𝓜(v+c) = 𝓜v + c.
   So v_{k0} ≤ v_{k0−3} + 2w gives v_{k0+j} = 𝓜^j v_{k0} ≤ 𝓜^j v_{k0−3} + 2w = v_{k0−3+j} + 2w for every j ≥ 0.
   The check treats "finite vs −∞" correctly in all three programs. Taking the max over states gives
   M_D(m) ≤ M_D(m−3) + 2w for every m ≥ k0.
   With base cases m ≤ 16 ≥ k0 (max 12) and f(m,w) = f(m−3,w)+2w for m ≥ 7, induction gives M_D(m) ≤ f(m,w) for
   all m. There are finitely many D per width, so the max over D is fine.
6. **Lower bounds.** Re-checked by my own constructions (above). I also checked by hand that S(n) is legal and
   that S(n) stacked on layers is legal: row 3 is empty and absorbs the row-2 black pawns, the row-4 white pawns and
   the knights' distance-2 moves.
7. **Independent upper bound for a fixed width.** Done twice for w=5. My DP gives all m (the domination at k0=11 makes
   it hold for all m), and my CP-SAT model with the original rules agrees for m = 3..15.

## Gaps (none is a flaw)

- **G1 (fixable, presentation):** Lemma 3 should say explicitly that W, P and N have no attacks within their own row.
  One line.
- **G2 (fixable, presentation):** The main theorem is stated through Chatham's kf, but the proof uses only the
  explicit f. So "difference ≤ 1" rests on Chatham's Prop. 4 being right, and that is cited, not re-proved. Its
  printed proof has a small slip: the odd-n case says "a > 1", which leaves m = 4, 5 formally uncovered, though the
  same argument works for a ≥ 1 using Prop. 3.
  For widths 3..7, M_∅ = f confirms nothing about kf, since knights are allowed there. The CP-SAT kf data of an earlier exploratory sweep
  agree with Prop. 4. Best to state the theorem with f written out, and to cite Prop. 4 only for the "difference"
  reading.
- **G3 (not fixable without more work, accepted risk):** The proof is computer-assisted, with no stored certificate
  and no Lean. Three independently written programs (two by the claiming agent, one by me) agree on every entry,
  and original-rules CP-SAT and brute force agree with f on every board tried. A dumped potential or certificate
  with a tiny checker would make this refereeable by others.
- **G4 (presentation):** The n = 2 statement is Chatham's and is not re-checked. It lies outside the claimed range
  m, n ≥ 3.

## Files

- `rerun/` (not included in this repository): the auditor's rebuilt copies of the programs in `../transfer-matrix/`.
- `mydp.cpp`, `myverify.py`, `myout/strict_w{3..7}.txt`, `myout/loose_w{3..7}.txt`: the independent DP.
- `mysat.py`, `myout/cpsat.txt`: the original-rules CP-SAT runs (300 s limit each, 5 workers, all OPTIMAL).
- `mypatterns.py`: the independent lower-bound constructions and checker.
