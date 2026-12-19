// Auditor's independent transfer-matrix computation (written from the paper's rules, not from rowdp.cpp/Check.java).
// Model (REPORT Lemma 3, re-derived): D = set of rook columns. A row is either ordinary (symbols . W P N on non-D
// columns, D columns empty) or a rook row (one R on a D column, nothing else). Pieces in different rows conflict
// if one attacks the other under the paper's rules for W, P, N; R attacks nothing outside its own row (relaxation)
// but can be attacked.  Variant LOOSE=1: R additionally cannot be attacked (strictly weaker constraints).
// State = (row k-1, row k), full rows.  Output per (D,m): max, and whether v_m <= v_{m-3}+2w coordinatewise.
// usage: mydp w K loose
#include <bits/stdc++.h>
using namespace std;
int w;
// does piece t at (0,0) attack square (di,dj)?  di>0 = lower row.  Paper: white pawn (i,j) attacks (i-1,j+-1).
bool att(char t,int di,int dj){
  if(t=='W') return di==-1 && abs(dj)==1;
  if(t=='P') return di==1 && abs(dj)==1;
  if(t=='N') return (abs(di)==1&&abs(dj)==2)||(abs(di)==2&&abs(dj)==1);
  return false; // R: only its own row; '.' nothing
}
int main(int argc,char**argv){
  w=atoi(argv[1]); int K=atoi(argv[2]); int loose=argc>3?atoi(argv[3]):0;
  for(int D=0;D<(1<<w);D++){
    vector<string> rows;
    // enumerate ordinary rows by recursion
    string cur(w,'.');
    function<void(int)> rec=[&](int j){ if(j==w){rows.push_back(cur);return;}
      if(D>>j&1){cur[j]='.';rec(j+1);return;}
      for(char c: string(".WPN")){cur[j]=c;rec(j+1);} cur[j]='.'; };
    rec(0);
    for(int j=0;j<w;j++) if(D>>j&1){ string r(w,'.'); r[j]='R'; rows.push_back(r);}
    int L=rows.size();
    vector<int> cnt(L),occ(L),vul(L),dn1(L),dn2(L),up1(L),up2(L);
    for(int i=0;i<L;i++){ for(int a=0;a<w;a++){ char c=rows[i][a]; if(c=='.')continue; cnt[i]++; occ[i]|=1<<a;
        if(!(loose && c=='R')) vul[i]|=1<<a;
        for(int b=0;b<w;b++){ if(att(c,1,b-a)) dn1[i]|=1<<b; if(att(c,2,b-a)) dn2[i]|=1<<b;
                              if(att(c,-1,b-a)) up1[i]|=1<<b; if(att(c,-2,b-a)) up2[i]|=1<<b; } } }
    auto ok=[&](int x,int y,int d){ // x upper, y d rows below
      int xd= d==1?dn1[x]:dn2[x]; int yu= d==1?up1[y]:up2[y];
      return !(xd&vul[y]) && !(yu&vul[x]); };
    // index empty row
    int E=-1; for(int i=0;i<L;i++) if(cnt[i]==0) E=i;
    vector<vector<int>> nb1(L); for(int x=0;x<L;x++) for(int y=0;y<L;y++) if(ok(x,y,1)) nb1[x].push_back(y);
    vector<vector<uint64_t>> c2(L,vector<uint64_t>((L+63)/64));
    #pragma omp parallel for schedule(dynamic,32)
    for(int x=0;x<L;x++) for(int y=0;y<L;y++) if(ok(x,y,2)) c2[x][y>>6]|=1ULL<<(y&63);
    // pair index: map (x, position in nb1[x]) -> id
    vector<long> base(L+1,0); for(int x=0;x<L;x++) base[x+1]=base[x]+nb1[x].size();
    long NP=base[L];
    // position of y in nb1[x] via binary search (nb1 sorted)
    auto pid=[&](int x,int y)->long{ auto&v=nb1[x]; auto it=lower_bound(v.begin(),v.end(),y); return base[x]+(it-v.begin()); };
    const int NEG=INT_MIN/2;
    vector<vector<int>> hist; vector<int> v(NP,NEG); v[pid(E,E)]=0; hist.push_back(v);
    // predecessors of B: all A with B in nb1[A]
    vector<vector<int>> pred(L); for(int a=0;a<L;a++) for(int b:nb1[a]) pred[b].push_back(a);
    for(int k=1;k<=K;k++){
      vector<int> nv(NP,NEG); const vector<int>&ov=hist.back();
      #pragma omp parallel for schedule(dynamic,16)
      for(int B=0;B<L;B++){
        for(int A:pred[B]){ int val=ov[pid(A,B)]; if(val==NEG) continue;
          const auto&bits=c2[A]; const auto&S=nb1[B];
          for(size_t p=0;p<S.size();p++){ int C=S[p]; if(!(bits[C>>6]>>(C&63)&1)) continue;
            int t=val+cnt[C]; long id=base[B]+p; if(t>nv[id]) nv[id]=t; } } }
      int best=NEG; for(long i=0;i<NP;i++) best=max(best,nv[i]);
      int dom=-1;
      if(k>=3){ const vector<int>&o=hist[k-3]; dom=1; for(long i=0;i<NP;i++){ if(nv[i]==NEG) continue; if(o[i]==NEG||nv[i]>o[i]+2*w){dom=0;break;} } }
      hist.push_back(nv);
      if(k>=3){ vector<int>().swap(hist[k-3]); }
      printf("%d %d %d %d %d\n",w,D,k,best,dom); fflush(stdout);
    }
  }
}
