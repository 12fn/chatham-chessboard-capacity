/* check_cert.c -- standalone checker for the fixed-width certificate of the Chatham full-capacity bound.
 *
 * It trusts NOTHING in the certificate except the numbers.  It rebuilds the row alphabet, the state list and every
 * transition from the attack rules below, then checks inequalities.  Independent of rowdp.cpp, Check.java and
 * gen_cert.cpp (shares no code with them).
 *
 * Model (Lemma 3 of the paper).  Width w, rook-column set D (bitmask).  A row is an array of w cells:
 *   0 empty, 1 W (white pawn), 2 P (black pawn), 3 N (knight), 4 R (rook-row piece).
 *   Ordinary rows: cells in {0,1,2,3}, cells of D empty.  Rook rows: exactly one cell 4, in a column of D.
 *   Canonical order: ordinary rows by ascending code = sum cell_j * 4^j, then rook rows by ascending column.
 *   Pieces in different rows conflict iff one attacks the other by the rules in att().  Rows interact only at
 *   row distance 1 and 2 (no rule below has |di| > 2).
 * State = (a,b), a directly above b, compatible at distance 1.  Canonical order: a-major, then b ascending.
 *
 * The certificate gives, for each (w,D), a number K and functions u_0..u_K on states (value or -inf).
 * Checked here (C0..C4):
 *   C0  K >= 6, every D in 0..2^w-1 present in order, sizes match the rebuilt state list.
 *   C1  u_0(empty,empty) >= 0.
 *   C2  for k < K and every compatible triple (a,b,c):  u_k(a,b) finite  =>  u_{k+1}(b,c) >= u_k(a,b) + |c|.
 *   C3  for 1 <= m <= K: every finite u_m(s) <= f(m,w).
 *   C4  for every state s: u_K(s) finite => u_{K-3}(s) finite and u_K(s) <= u_{K-3}(s) + 2w.
 * Consequence (REPORT.md section 2): with u_m := u_{m-3} + 2w for m > K, C2 holds for every k (by C4 and the
 * monotonicity of the max-plus step), so by induction v_m <= u_m, and max u_m <= f(m,w) for all m >= 1 by C3 and
 * f(m,w) = f(m-3,w) + 2w for m >= 7 (checked numerically below as a sanity check; it is a human lemma).
 * Hence M_D(m) <= f(m,w) for all m >= 1, all D, w = 3..7.
 *
 * usage: check_cert CERTDIR [wmin wmax]      prints one line starting PASS or FAIL; exit status 0 iff PASS.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NEGINF (-1000)

static int W;                       /* width */
static int R;                       /* number of rows of the current D */
static unsigned char *cell;         /* cell[r*W + j] */
static int *cnt;                    /* number of pieces in row r */

static void fail(const char *msg, int w, int D, long x) {
  printf("FAIL: %s (w=%d D=%d at %ld)\n", msg, w, D, x);
  exit(1);
}

/* Does a piece of type t at (0,0) attack the square (di,dj)?  di > 0 means further down the board.
 * Chatham's rules: white pawn (i,j) attacks (i-1,j+-1); black pawn attacks (i+1,j+-1);
 * knight attacks the opposite corner of a 2x3 or 3x2 rectangle.  Rook-row pieces attack nothing outside their own
 * row (relaxation, Lemma 3).  Within a row there is never an attack (all vectors here have di != 0). */
static int att(int t, int di, int dj) {
  int a = abs(di), b = abs(dj);
  switch (t) {
    case 1: return di == -1 && b == 1;
    case 2: return di == 1 && b == 1;
    case 3: return (a == 1 && b == 2) || (a == 2 && b == 1);
    default: return 0;
  }
}

/* rows x (upper) and y (lower, d rows below x) contain no attacking pair */
static int compat(int x, int y, int d) {
  const unsigned char *X = cell + (long)x * W, *Y = cell + (long)y * W;
  for (int i = 0; i < W; i++) {
    if (!X[i]) continue;
    for (int j = 0; j < W; j++)
      if (Y[j] && (att(X[i], d, j - i) || att(Y[j], -d, i - j))) return 0;
  }
  return 1;
}

/* the claimed value f(m,n), written out (m >= 1, n >= 3) */
static int f(int m, int n) {
  if (m <= 2) return m * n;
  int t = (2 * m + 2) / 3, T = t * n, e;
  if (n % 2 == 0) e = 0;
  else if (m == 3) e = 1;
  else e = 2 - m % 3;
  if (m % 3 == 0 && n % 4 == 2 && n >= 6) e += 1;
  if (m == 3 && n % 4 == 3) e += 1;
  return T + e;
}

static int val(char ch) { return ch == '.' ? NEGINF : ch - '0'; }

static void build_rows(int D) {
  int nord = 0;
  for (long code = 0; code < (1L << (2 * W)); code++) {
    int ok = 1;
    for (int j = 0; j < W; j++) if (((code >> (2 * j)) & 3) && ((D >> j) & 1)) ok = 0;
    nord += ok;
  }
  R = nord + __builtin_popcount(D);
  cell = realloc(cell, (size_t)R * W);
  cnt = realloc(cnt, sizeof(int) * R);
  int r = 0;
  for (long code = 0; code < (1L << (2 * W)); code++) {
    int ok = 1;
    for (int j = 0; j < W; j++) if (((code >> (2 * j)) & 3) && ((D >> j) & 1)) ok = 0;
    if (!ok) continue;
    for (int j = 0; j < W; j++) cell[(long)r * W + j] = (code >> (2 * j)) & 3;
    r++;
  }
  for (int j = 0; j < W; j++)
    if ((D >> j) & 1) { memset(cell + (long)r * W, 0, W); cell[(long)r * W + j] = 4; r++; }
  for (r = 0; r < R; r++) { cnt[r] = 0; for (int j = 0; j < W; j++) cnt[r] += cell[(long)r * W + j] != 0; }
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: check_cert CERTDIR [wmin wmax]\n"); return 2; }
  int wmin = argc > 3 ? atoi(argv[2]) : 3, wmax = argc > 3 ? atoi(argv[3]) : 7;
  long nsets = 0, nstates = 0, ntriples = 0;
  for (int m = 7; m <= 3000; m++)
    for (int n = 3; n <= 7; n++)
      if (f(m, n) != f(m - 3, n) + 2 * n) fail("identity f(m,w)=f(m-3,w)+2w", n, -1, m);
  for (W = wmin; W <= wmax; W++) {
    char path[4096];
    snprintf(path, sizeof path, "%s/w%d.txt", argv[1], W);
    FILE *fp = fopen(path, "r");
    if (!fp) fail("cannot open certificate file", W, -1, 0);
    for (int D = 0; D < (1 << W); D++) {
      int hD, K, hR; long hS;
      if (fscanf(fp, " D %d K %d rows %d states %ld", &hD, &K, &hR, &hS) != 4) fail("bad header", W, D, 0);
      if (hD != D) fail("rook-column sets missing or out of order", W, D, hD);
      if (K < 6 || K > 60) fail("K out of range", W, D, K);                                    /* C0 */
      build_rows(D);
      if (hR != R) fail("row count mismatch", W, D, hR);
      /* states: start[a] .. start[a+1]-1 are the b's below a, listed in nxt[] */
      long *start = malloc(sizeof(long) * (R + 1));
      long S = 0;
      for (int a = 0; a < R; a++) { start[a] = S; for (int b = 0; b < R; b++) S += compat(a, b, 1); }
      start[R] = S;
      if (S != hS) fail("state count mismatch", W, D, hS);                                      /* C0 */
      int *nxt = malloc(sizeof(int) * S);
      for (int a = 0, i = 0; a < R; a++) for (int b = 0; b < R; b++) if (compat(a, b, 1)) nxt[i++] = b;
      int words = (R + 63) / 64;
      unsigned long long *d2 = calloc((size_t)R * words, 8);
      for (int a = 0; a < R; a++) for (int c = 0; c < R; c++)
        if (compat(a, c, 2)) d2[(long)a * words + c / 64] |= 1ULL << (c % 64);
      char **u = malloc(sizeof(char *) * (K + 1));
      for (int k = 0; k <= K; k++) {
        int kk;
        u[k] = malloc(S + 2);
        if (fscanf(fp, " %d ", &kk) != 1 || kk != k) fail("bad level line", W, D, k);
        for (long i = 0; i < S; i++) {
          int ch = fgetc(fp);
          if (ch != '.' && (ch < '0' || ch > 'z')) fail("bad character / wrong length", W, D, i);
          u[k][i] = (char)ch;
        }
        int ch = fgetc(fp);
        if (ch != '\n') fail("level line too long", W, D, k);
      }
      if (nxt[0] != 0 || val(u[0][0]) < 0) fail("C1: u_0(empty,empty) < 0", W, D, 0);          /* C1 */
      for (int k = 0; k < K; k++)                                                              /* C2 */
        for (int a = 0; a < R; a++)
          for (long i = start[a]; i < start[a + 1]; i++) {
            int v = val(u[k][i]);
            if (v == NEGINF) continue;
            int b = nxt[i];
            for (long q = start[b]; q < start[b + 1]; q++) {
              int c = nxt[q];
              if (!((d2[(long)a * words + c / 64] >> (c % 64)) & 1)) continue;
              ntriples++;
              if (val(u[k + 1][q]) < v + cnt[c]) fail("C2: Bellman inequality violated", W, D, q);
            }
          }
      for (int m = 1; m <= K; m++)                                                             /* C3 */
        for (long i = 0; i < S; i++)
          if (val(u[m][i]) > f(m, W)) fail("C3: value exceeds f(m,w)", W, D, i);
      for (long i = 0; i < S; i++) {                                                           /* C4 */
        int x = val(u[K][i]), y = val(u[K - 3][i]);
        if (x != NEGINF && (y == NEGINF || x > y + 2 * W)) fail("C4: domination fails", W, D, i);
      }
      nsets++; nstates += S;
      for (int k = 0; k <= K; k++) free(u[k]);
      free(u); free(d2); free(nxt); free(start);
    }
    int ch;
    while ((ch = fgetc(fp)) != EOF) if (ch != ' ' && ch != '\n') fail("trailing data in file", W, -1, 0);
    fclose(fp);
  }
  printf("PASS: widths %d..%d, %ld rook-column sets, %ld states, %ld triple checks: M_D(m) <= f(m,w) for all m >= 1\n",
         wmin, wmax, nsets, nstates, ntriples);
  return 0;
}
