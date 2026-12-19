#!/usr/bin/env python3
"""Lower-bound constructions for full(m,n), m,n>=3, checked with the ORIGINAL attack rules (paper's definitions).
usage: patterns.py [MAX]   checks every 3<=m,n<=MAX (default 40): the pattern is legal and has exactly f(m,n) pieces."""
import sys
def f(m,n):
    """claimed full capacity, m,n>=3"""
    T=-(-2*m//3)*n
    kf=T if n%2==0 else (T+1 if m==3 else T+2-(m%3))
    return kf+(1 if m%3==0 and n%4==2 and n>=6 else 0)+(1 if m==3 and n%4==3 else 0)
def attacks(t,i,j,u,v):
    di,dj=u-i,v-j
    if (di,dj)==(0,0): return False
    if t=='K': return abs(di)<=1 and abs(dj)<=1
    if t=='R': return di==0 or dj==0
    if t=='B': return abs(di)==abs(dj)
    if t=='Q': return di==0 or dj==0 or abs(di)==abs(dj)
    if t=='N': return sorted((abs(di),abs(dj)))==[1,2]
    if t=='W': return di==-1 and abs(dj)==1
    if t=='P': return di==1 and abs(dj)==1
    raise ValueError(t)
def legal(g):
    pcs=[(i,j,c) for i,r in enumerate(g) for j,c in enumerate(r) if c!='.']
    for (i,j,c) in pcs:
        for (u,v,d) in pcs:
            if attacks(c,i,j,u,v): return False
    return True
def layer(m,n):            # Chatham's m-layer: rows W,P,empty repeating
    return [('W' if i%3==0 else 'P' if i%3==1 else '.')*n for i in range(m)]
def strip3(n):             # 3-row knighted strip, period 4 in columns: W.W. / WNW. / PPP. (Chatham 2024, Prop. 5 block, rows reversed, colours swapped)
    return [''.join('W.W.'[c%4] for c in range(n)),''.join('WNW.'[c%4] for c in range(n)),''.join('PPP.'[c%4] for c in range(n))]
def loopy(m,n):            # Chatham's m-row loopy, m>=4, n odd
    g=[]
    for i in range(1,m+1):
        if i==1: g.append('W'*n)
        elif i==m: g.append('P'*n)
        elif i==m-1: g.append(''.join('W' if c%2==0 else '.' for c in range(n)))
        else: g.append(''.join('P' if c%2==0 else '.' for c in range(n)))
    return g
def pattern(m,n):
    if m==3: return strip3(n)                       # 2n + [n=1,2 mod 4] + 2[n=3 mod 4]
    if n%2==0:
        if m%3==0 and n%4==2: return strip3(n)+['.'*n if i%3==0 else ('W' if i%3==1 else 'P')*n for i in range(m-3)]
        return layer(m,n)
    i=m%3
    if i==2: return layer(m,n)
    if i==1: return layer(m-4,n)+loopy(4,n)       # 4-row loopy with roofs
    return layer(m-6,n)+loopy(6,n)                # 6-row loopy with roofs
if __name__=='__main__':
    MAX=int(sys.argv[1]) if len(sys.argv)>1 else 40
    bad=0
    for m in range(3,MAX+1):
        for n in range(3,MAX+1):
            g=pattern(m,n); assert len(g)==m and all(len(r)==n for r in g)
            cnt=sum(c!='.' for r in g for c in r)
            if cnt!=f(m,n) or not legal(g): bad+=1; print('FAIL',m,n,cnt,f(m,n))
    print('patterns checked for 3<=m,n<=%d: failures=%d'%(MAX,bad))
    # self-test of the legality checker: these must be rejected
    assert not legal(['WW','PP','WW']) and not legal(['N..','..W']) and not legal(['R..','..B','.R.'][0:1]+['R..'])
    assert not legal(strip3(7)[:2]+['PPPPPPP'])
    sys.exit(1 if bad else 0)
