// Exhaustive search with the ORIGINAL rules (7 piece types, real rooks/bishops/queens, no reductions).
// Decides whether an m x n board admits >= target mutually non-attacking pieces.
// usage: brute m n target   -> prints YES + a witness, or NO.
#include <bits/stdc++.h>
using namespace std;
int m,n,target; const char* T="KQRBNWP";
int g[16][16]; long long nodes=0;
static bool att(char t,int i,int j,int u,int v){ // piece t at (i,j) attacks square (u,v)?
  int di=u-i,dj=v-j; if(di==0&&dj==0) return false;
  switch(t){
    case 'K': return abs(di)<=1&&abs(dj)<=1;
    case 'R': return di==0||dj==0;
    case 'B': return di==dj||di==-dj;
    case 'Q': return di==0||dj==0||di==dj||di==-dj;
    case 'N': return (abs(di)==1&&abs(dj)==2)||(abs(di)==2&&abs(dj)==1);
    case 'W': return di==-1&&abs(dj)==1;
    case 'P': return di==1&&abs(dj)==1;
  } return false; }
bool dfs(int pos,int placed){
  nodes++;
  int cells=m*n;
  if(placed+(cells-pos)<target) return false;
  if(pos==cells) return placed>=target;
  int i=pos/n,j=pos%n;
  for(int k=0;k<7;k++){ char t=T[k]; bool ok=true;
    for(int q=0;q<pos&&ok;q++){ int u=q/n,v=q%n; if(!g[u][v]) continue;
      if(att(t,i,j,u,v)||att((char)g[u][v],u,v,i,j)) ok=false; }
    if(!ok) continue;
    g[i][j]=t; if(dfs(pos+1,placed+1)) return true; g[i][j]=0; }
  return dfs(pos+1,placed);
}
int main(int c,char**v){ m=atoi(v[1]);n=atoi(v[2]);target=atoi(v[3]);
  bool r=dfs(0,0); printf("%dx%d target=%d %s nodes=%lld\n",m,n,target,r?"YES":"NO",nodes);
  if(r) for(int i=0;i<m;i++){ for(int j=0;j<n;j++) putchar(g[i][j]?g[i][j]:'.'); putchar('\n'); } }
