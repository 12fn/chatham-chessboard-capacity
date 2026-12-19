// Independent re-implementation (different language, different state space, coordinate-level attack rules)
// of the fixed-width row transfer computation.  See REPORT.md.
// Rows are arrays over the alphabet . W P N R.  A state is the full ordered pair (row k-1, row k); no summarising.
// Model: D = set of rook columns.  Ordinary row: symbols . W P N, D-cells empty.  Rook row: exactly one R, in a
// D column.  Two pieces in different rows conflict iff one attacks the other, where W, P, N attack as in the
// paper and R attacks nothing outside its own row (relaxation).  Rows interact only at row distance 1 or 2.
// usage: java Check w K   -> for every D prints lines "w D m max dom" (dom=1 iff v_m <= v_{m-3} + 2w coordinatewise)
import java.util.*; import java.util.stream.*;
public class Check {
  static int w;
  // does a piece of type t placed at (0,0) attack the square at offset (di,dj)?  rows grow downward.
  // MUT (system property mut, default 0) is only for mutation testing: 1 knight loses its (1,2) moves,
  // 2 black pawn attacks nothing, 4 knight loses its (2,1) moves, 6 white pawn attacks nothing.
  static final int MUT=Integer.getInteger("mut",0);
  static boolean attacks(char t,int di,int dj){
    switch(t){
      case 'W': return MUT!=6 && di==-1 && (dj==1||dj==-1);
      case 'P': return MUT!=2 && di==1 && (dj==1||dj==-1);
      case 'N': return (MUT!=4&&Math.abs(di)==2&&Math.abs(dj)==1)||(MUT!=1&&Math.abs(di)==1&&Math.abs(dj)==2);
      case 'R': return false;
      default: return false; }
  }
  // rows x (upper) and y (lower), y is d rows below x
  static boolean compatible(char[] x,char[] y,int d){
    for(int a=0;a<w;a++) if(x[a]!='.') for(int b=0;b<w;b++) if(y[b]!='.'){
      if(attacks(x[a],d,b-a)) return false;
      if(attacks(y[b],-d,a-b)) return false; }
    return true; }
  public static void main(String[] args){
    w=Integer.parseInt(args[0]); int K=Integer.parseInt(args[1]);
    int Dlo=0,Dhi=(1<<w)-1; if(args.length>2){Dlo=Integer.parseInt(args[2]);Dhi=Integer.parseInt(args[3]);}
    for(int D=Dlo;D<=Dhi;D++) run(D,K); }
  static void run(int D,int K){
    ArrayList<char[]> rows=new ArrayList<>();
    char[] sym={'.','W','P','N'};
    int free=0; for(int j=0;j<w;j++) if(((D>>j)&1)==0) free++;
    int tot=1; for(int j=0;j<free;j++) tot*=4;
    for(int code=0;code<tot;code++){ char[] r=new char[w]; int c=code;
      for(int j=0;j<w;j++){ if(((D>>j)&1)==1) r[j]='.'; else { r[j]=sym[c%4]; c/=4; } } rows.add(r); }
    for(int j=0;j<w;j++) if(((D>>j)&1)==1){ char[] r=new char[w]; Arrays.fill(r,'.'); r[j]='R'; rows.add(r); }
    final int L=rows.size(); final int[] cnt=new int[L];
    for(int i=0;i<L;i++){ int c=0; for(char ch:rows.get(i)) if(ch!='.') c++; cnt[i]=c; }
    // index 0 is the empty row (code 0)
    final int[][] succ=new int[L][];
    IntStream.range(0,L).parallel().forEach(b->{ int[] tmp=new int[L]; int q=0; char[] x=rows.get(b);
      for(int c=0;c<L;c++) if(compatible(x,rows.get(c),1)) tmp[q++]=c; succ[b]=Arrays.copyOf(tmp,q); });
    final long[][] d2=new long[L][(L+63)/64];
    IntStream.range(0,L).parallel().forEach(a->{ char[] x=rows.get(a);
      for(int c=0;c<L;c++) if(compatible(x,rows.get(c),2)) d2[a][c>>6]|=1L<<(c&63); });
    final int[] off=new int[L+1]; for(int b=0;b<L;b++) off[b+1]=off[b]+succ[b].length;
    final int NP=off[L];
    // predecessors
    int[] pc=new int[L]; for(int a=0;a<L;a++) for(int b:succ[a]) pc[b]++;
    final int[][] predRow=new int[L][], predIdx=new int[L][];
    for(int b=0;b<L;b++){ predRow[b]=new int[pc[b]]; predIdx[b]=new int[pc[b]]; }
    int[] fill=new int[L];
    for(int a=0;a<L;a++) for(int p=0;p<succ[a].length;p++){ int b=succ[a][p]; predRow[b][fill[b]]=a; predIdx[b][fill[b]]=off[a]+p; fill[b]++; }
    final short NEG=-30000;
    short[][] hist=new short[K+1][];
    short[] cur=new short[NP]; Arrays.fill(cur,NEG);
    // start: pair (empty,empty); succ[0] is sorted ascending and contains 0 first
    if(succ[0][0]!=0) throw new RuntimeException("empty row not first");
    cur[off[0]]=0; hist[0]=cur;
    StringBuilder sb=new StringBuilder();
    for(int k=1;k<=K;k++){
      final short[] old=hist[k-1]; final short[] nw=new short[NP]; Arrays.fill(nw,NEG);
      IntStream.range(0,L).parallel().forEach(b->{
        int[] pr=predRow[b], pi=predIdx[b], sc=succ[b]; int base=off[b];
        for(int q=0;q<pr.length;q++){ short v=old[pi[q]]; if(v==NEG) continue; long[] bits=d2[pr[q]];
          for(int p=0;p<sc.length;p++){ int c=sc[p]; if(((bits[c>>6]>>>(c&63))&1L)==0) continue;
            int nv=v+cnt[c]; if(nv>nw[base+p]) nw[base+p]=(short)nv; } } });
      hist[k]=nw; int best=0; for(short v:nw) if(v>best) best=v;
      int dom=0;
      if(k>=3){ short[] o=hist[k-3]; dom=1; for(int i=0;i<NP;i++){ if(nw[i]==NEG) continue; if(o[i]==NEG||nw[i]>o[i]+2*w){dom=0;break;} } hist[k-3]=null; }
      sb.append(w+" "+D+" "+k+" "+best+" "+dom+"\n");
    }
    System.out.print(sb); System.out.flush();
  }
}
