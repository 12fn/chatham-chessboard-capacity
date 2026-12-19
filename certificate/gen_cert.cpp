// gen_cert.cpp -- writes the fixed-width certificate files cert/w<w>.txt (w = 3..7).
// This is the GENERATOR. It is not trusted: check_cert.c re-verifies everything it writes.
//
// Model (REPORT.md, Lemma 3): D = set of rook columns (bitmask).  Rows of D, in canonical order:
//   ordinary rows: cells over {0 '.', 1 W, 2 P, 3 N}, cell j = (code >> 2j) & 3, all D-cells empty, ascending code;
//   then rook rows: one rook (cell value 4) in column j, for j in D ascending.
// States: pairs (a,b) of rows, a directly above b, compatible at row distance 1; order: a-major, then b ascending.
// v_k(state) = max number of pieces in a D-admissible arrangement of k rows whose last two rows are (a,b)
// (two virtual empty rows above the board, so v_0 = 0 at (empty,empty), -inf elsewhere).
// For each D: run k = 0,1,2,... and stop at K = max(6, first k>=3 with v_k <= v_{k-3}+2w coordinatewise).
// Output per D:   "D <mask> K <K> rows <R> states <S>"   then K+1 lines "<k> <S chars>",
//   char = '0'+v for finite v, '.' for -inf.
// usage: gen_cert w > cert/w<w>.txt
#include <bits/stdc++.h>
using namespace std;
static int W;
static bool att(int t, int di, int dj) {           // piece type t at (0,0) attacks offset (di,dj)?
  int a = abs(di), b = abs(dj);
  if (t == 1) return di == -1 && b == 1;            // white pawn
  if (t == 2) return di == 1 && b == 1;             // black pawn
  if (t == 3) return (a == 1 && b == 2) || (a == 2 && b == 1);  // knight
  return false;                                     // rook-row piece: nothing outside its own row
}
static bool compat(const vector<int>& x, const vector<int>& y, int d) {  // y is d rows below x
  for (int i = 0; i < W; i++) if (x[i]) for (int j = 0; j < W; j++) if (y[j])
    if (att(x[i], d, j - i) || att(y[j], -d, i - j)) return false;
  return true;
}
int main(int argc, char** argv) {
  W = atoi(argv[1]);
  for (int D = 0; D < (1 << W); D++) {
    vector<vector<int>> rows;
    for (int code = 0; code < (1 << (2 * W)); code++) {
      vector<int> r(W); bool ok = true;
      for (int j = 0; j < W; j++) { r[j] = (code >> (2 * j)) & 3; if (r[j] && (D >> j & 1)) ok = false; }
      if (ok) rows.push_back(r);
    }
    for (int j = 0; j < W; j++) if (D >> j & 1) { vector<int> r(W, 0); r[j] = 4; rows.push_back(r); }
    int R = rows.size();
    vector<int> cnt(R);
    for (int i = 0; i < R; i++) for (int c : rows[i]) cnt[i] += c != 0;
    vector<vector<int>> below(R);
    #pragma omp parallel for schedule(dynamic, 64)
    for (int a = 0; a < R; a++) for (int b = 0; b < R; b++) if (compat(rows[a], rows[b], 1)) below[a].push_back(b);
    vector<long> off(R + 1, 0);
    for (int a = 0; a < R; a++) off[a + 1] = off[a] + below[a].size();
    long S = off[R];
    // distance-2 compatibility as bitsets
    vector<vector<uint64_t>> d2(R, vector<uint64_t>((R + 63) / 64, 0));
    #pragma omp parallel for schedule(dynamic, 64)
    for (int a = 0; a < R; a++) for (int c = 0; c < R; c++) if (compat(rows[a], rows[c], 2)) d2[a][c >> 6] |= 1ULL << (c & 63);
    const int NEG = -1;  // all real values are >= 0
    vector<vector<int>> hist;
    vector<int> cur(S, NEG); cur[0] = 0;  // state (empty,empty) is index 0: row 0 is empty, below[0][0] == 0
    if (below[0].empty() || below[0][0] != 0) { fprintf(stderr, "bad order\n"); return 1; }
    hist.push_back(cur);
    int K = -1;
    for (int k = 1; k <= 30; k++) {
      vector<int> nx(S, NEG);
      for (int a = 0; a < R; a++) for (size_t p = 0; p < below[a].size(); p++) {
        int v = cur[off[a] + p]; if (v == NEG) continue;
        int b = below[a][p];
        for (size_t q = 0; q < below[b].size(); q++) {
          int c = below[b][q];
          if (!(d2[a][c >> 6] >> (c & 63) & 1)) continue;
          int nv = v + cnt[c]; long idx = off[b] + q;
          if (nv > nx[idx]) nx[idx] = nv;
        }
      }
      cur = nx; hist.push_back(cur);
      if (k >= 3) {
        bool dom = true; const vector<int>& o = hist[k - 3];
        for (long i = 0; i < S && dom; i++) if (cur[i] != NEG && (o[i] == NEG || cur[i] > o[i] + 2 * W)) dom = false;
        if (dom && k >= 6) { K = k; break; }
      }
    }
    if (K < 0) { fprintf(stderr, "no domination for D=%d\n", D); return 1; }
    printf("D %d K %d rows %d states %ld\n", D, K, R, S);
    string line(S, '.');
    for (int k = 0; k <= K; k++) {
      for (long i = 0; i < S; i++) {
        int v = hist[k][i];
        if (v != NEG && v > 74) { fprintf(stderr, "value too large\n"); return 1; }
        line[i] = v == NEG ? '.' : char('0' + v);
      }
      printf("%d %s\n", k, line.c_str());
    }
    fprintf(stderr, "w=%d D=%d rows=%d states=%ld K=%d\n", W, D, R, S, K);
  }
}
