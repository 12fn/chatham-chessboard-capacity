// Row transfer DP for fixed width w (columns), unbounded number of rows m.
// Reduced alphabet per cell: 0 empty, 1 W (white pawn; also stands for a placed rook), 2 P (black pawn), 3 N.
// Rook model (a relaxation of the real rule, see REPORT.md): fix a set D of "rook columns". Ordinary rows have
// all D-cells empty. A "rook row" has exactly one piece, in a column of D; it attacks nothing in other rows but is
// attacked normally. (Real rooks also forbid two rooks in one column; we do not enforce that: upper bound only.)
// State after k rows: (sigma(row k-1), row k); sigma per cell: 0 empty, 1 non-knight, 2 knight.
// v_k[state] = max pieces in rows 1..k ending in that state. Checks v_k <= v_{k-3} + 2w coordinatewise.
// usage: rowdp w K D [mut]
//   mut: 0 none; 1 drop knight attacks between adjacent rows; 2 drop black pawn attack; 4 drop knight attacks at row distance 2
//        5 rook rows may use any column (the too-loose relaxation), 6 drop white pawn attack
#include <bits/stdc++.h>
using namespace std;
int w, FULL; int mut=0;
int main(int argc,char**argv){
  w=atoi(argv[1]); int K=atoi(argv[2]); int D=atoi(argv[3]); if(argc>4) mut=atoi(argv[4]);
  int R=1<<(2*w); FULL=(1<<w)-1; int S=1; for(int j=0;j<w;j++) S*=3;
  vector<int> occ(R),Wm(R),Pm(R),Nm(R),sig(R),cnt(R);
  for(int r=0;r<R;r++){ int s=0,p=1; occ[r]=Wm[r]=Pm[r]=Nm[r]=0;
    for(int j=0;j<w;j++){int c=(r>>(2*j))&3; if(c)occ[r]|=1<<j; if(c==1)Wm[r]|=1<<j; if(c==2)Pm[r]|=1<<j; if(c==3)Nm[r]|=1<<j; s+=p*(c==0?0:(c==3?2:1)); p*=3;}
    sig[r]=s; cnt[r]=__builtin_popcount(occ[r]); }
  vector<int> socc(S),sN(S);
  for(int s=0;s<S;s++){int t=s,o=0,nn=0;for(int j=0;j<w;j++){int c=t%3;t/=3;if(c)o|=1<<j;if(c==2)nn|=1<<j;}socc[s]=o;sN[s]=nn;}
  auto sh=[&](int m,int d){return ((m<<d)|(m>>d))&FULL;};
  // legal rows for this D: ordinary rows avoid D; rook rows = single W-coded piece inside D
  vector<char> ordinary(R),rookrow(R);
  for(int r=0;r<R;r++){ ordinary[r]= (occ[r]&D)==0; rookrow[r]= cnt[r]==1 && Wm[r] && ((occ[r]&D)|| mut==5); }
  vector<vector<int>> cl(R);
  #pragma omp parallel for schedule(dynamic,64)
  for(int B=0;B<R;B++){ if(!ordinary[B]&&!rookrow[B]) continue;
    for(int C=0;C<R;C++){ if(!ordinary[C]&&!rookrow[C]) continue;
      bool kn = (mut==1) ? true : !((sh(Nm[B],2)&occ[C])||(sh(Nm[C],2)&occ[B]));
      bool bp = (mut==2) ? true : !(sh(Pm[B],1)&occ[C]);
      bool wp = (mut==6) ? true : !(sh(Wm[C],1)&occ[B]);
      // B as a rook row is coded W: it attacks nothing downward anyway. C as rook row: W-attack waived.
      bool okC = (ordinary[C] && wp) || rookrow[C];
      if(kn&&bp&&okC) cl[B].push_back(C);
    }
  }
  vector<vector<int>> bySig(S); for(int B=0;B<R;B++) if(ordinary[B]||rookrow[B]) bySig[sig[B]].push_back(B);
  const int16_t NEG=-30000;
  size_t NS=(size_t)S*R;
  vector<int16_t> cur(NS,NEG),nxt(NS);
  cur[0]=0;
  vector<vector<int16_t>> keep; keep.push_back(cur);
  int streak=0;
  for(int k=1;k<=K;k++){
    fill(nxt.begin(),nxt.end(),NEG);
    #pragma omp parallel for schedule(dynamic,1)
    for(int sb=0;sb<S;sb++){
      int16_t* out=&nxt[(size_t)sb*R];
      for(int B:bySig[sb]){
        const vector<int>&L=cl[B];
        for(int sa=0;sa<S;sa++){
          int16_t v=cur[(size_t)sa*R+B]; if(v==NEG) continue;
          int ao=socc[sa], an=sN[sa]; int aN1=sh(an,1);
          for(int C:L){
            if(mut!=4){ if(aN1&occ[C]) continue; if(sh(Nm[C],1)&ao) continue; }
            int16_t nv=v+cnt[C]; if(nv>out[C]) out[C]=nv;
          }
        }
      }
    }
    int best=0; size_t nfin=0; for(size_t i=0;i<NS;i++){ if(nxt[i]>best)best=nxt[i]; if(nxt[i]!=NEG)nfin++; }
    cur.swap(nxt); keep.push_back(cur);
    string chk=""; bool ok=false;
    if(k>=3){ const vector<int16_t>&o=keep[k-3]; ok=true; long long viol=0;
      for(size_t i=0;i<NS;i++){ if(cur[i]==NEG) continue; if(o[i]==NEG || cur[i]>o[i]+2*w){ok=false;viol++;} }
      chk = ok? " DOM3=YES" : " DOM3=no("+to_string(viol)+")"; keep[k-3].clear(); keep[k-3].shrink_to_fit(); }
    streak = ok? streak+1 : 0;
    printf("w=%d D=%d m=%d max=%d states=%zu%s\n",w,D,k,best,nfin,chk.c_str()); fflush(stdout);
    if(streak>=1 && K<0) break;
  }
}
