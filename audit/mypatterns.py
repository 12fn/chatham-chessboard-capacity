#!/usr/bin/env python3
# Auditor's own lower-bound constructions (1-indexed as in the paper) + own legality checker (all 7 types' rules,
# though only W,P,N occur).  Checks pattern size == f(m,n) and legality for 3<=m,n<=MAX.
import sys
def att(t,di,dj):
    if t=='W': return di==-1 and abs(dj)==1
    if t=='P': return di==1 and abs(dj)==1
    if t=='N': return {abs(di),abs(dj)}=={1,2}
    if t=='K': return max(abs(di),abs(dj))==1
    if t=='R': return (di==0)!=(dj==0)
    if t=='B': return abs(di)==abs(dj)!=0
    if t=='Q': return att('R',di,dj) or att('B',di,dj)
def legal(g):
    P=[(i,j,c) for i,r in enumerate(g) for j,c in enumerate(r) if c!='.']
    occ={(i,j) for i,j,_ in P}
    for i,j,c in P:
        if c in 'WPNK':   # local pieces: check their attacked squares only
            for di in range(-2,3):
                for dj in range(-2,3):
                    if (i+di,j+dj) in occ and att(c,di,dj): return False
        else:
            for u,v,_ in P:
                if (u,v)!=(i,j) and att(c,u-i,v-j): return False
    return True
def kf(m,n):
    a,i=divmod(m,3); T=-(-2*m//3)*n
    if n%2==0 or (i==2 and a>=1): return T
    if m==3 or (i==1 and a>=1): return T+1
    return T+2
def f(m,n): return kf(m,n)+(m%3==0 and n%4==2 and n>=6)+(m==3 and n%4==3)
def layer(m,n):  # paper: rows 3k+1 W, 3k+2 P, others empty (1-indexed)
    return [('W'*n if r%3==1 else 'P'*n if r%3==2 else '.'*n) for r in range(1,m+1)]
def loopy(m,n):  # paper pattern 2, 1-indexed columns; "odd-numbered columns" = 1,3,5,...
    g=[]
    for r in range(1,m+1):
        if r==1: g.append('W'*n)
        elif r==m: g.append('P'*n)
        elif r==m-1: g.append(''.join('W' if c%2==1 else '.' for c in range(1,n+1)))
        else: g.append(''.join('P' if c%2==1 else '.' for c in range(1,n+1)))
    return g
def strip(n):    # REPORT's S(n), written from its description, columns 1-indexed: period 4 starting col 1
    top=''.join('W' if c%4 in (1,3) else '.' for c in range(1,n+1))
    mid=''.join({1:'W',2:'N',3:'W',0:'.'}[c%4] for c in range(1,n+1))
    bot=''.join('.' if c%4==0 else 'P' for c in range(1,n+1))
    return [top,mid,bot]
def build(m,n):
    a,i=divmod(m,3)
    if m==3: return strip(n)
    if n%2==0:
        if i==0 and n%4==2: return strip(n)+['.'*n if r%3==1 else 'W'*n if r%3==2 else 'P'*n for r in range(1,m-3+1)]
        return layer(m,n)
    if i==2: return layer(m,n)
    if i==1: return layer(m-4,n)+loopy(4,n)   # loopy with roofs: layer on top rows 1..3k, loopy below
    return layer(m-6,n)+loopy(6,n)
MAX=int(sys.argv[1]); bad=0
for m in range(3,MAX+1):
    for n in range(3,MAX+1):
        g=build(m,n); c=sum(ch!='.' for r in g for ch in r)
        if len(g)!=m or c!=f(m,n) or not legal(g): bad+=1; print('FAIL',m,n,c,f(m,n),legal(g))
# negative controls: the checker must reject these
assert legal(['W.W','WNW','PPP'])
for bad_g in (['W.W.','WNWW','PPP.'],['WW','WW'],['N.','..','.W'],['P.','.P'],['R..','...','R..'],['B..','...','..W'],['.W','W.']):
    assert not legal(bad_g), bad_g
print('my pattern check 3..%d failures=%d'%(MAX,bad))
