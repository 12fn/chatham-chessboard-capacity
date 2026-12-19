#!/usr/bin/env python3
# Auditor's own table checker for mydp output ("w D m max dom").  f is written from the paper's Prop. 4 + the claim.
import sys
def kf(m,n):  # Chatham Prop 4, m>=3, n>=2
    a,i=divmod(m,3); T=-(-2*m//3)*n
    if n%2==0 or (i==2 and a>=1): return T
    if m==3 or (i==1 and a>=1): return T+1
    return T+2            # i==0, a>=2
def f(m,n):
    if m<=2: return m*n
    return kf(m,n)+(m%3==0 and n%4==2 and n>=6)+(m==3 and n%4==3)
path=sys.argv[1]; d={}
for l in open(path):
    w,D,m,mx,dom=map(int,l.split()); d.setdefault(D,{})[m]=(mx,dom)
bad=0; k0s={}
for D in sorted(d):
    k0=next((m for m in sorted(d[D]) if d[D][m][1]==1),None); k0s[D]=k0
    if k0 is None or k0>max(d[D]): bad+=1; print('no domination D',D)
    for m,(mx,dm) in d[D].items():
        if mx>f(m,w): bad+=1; print('exceeds f: D',D,'m',m,mx,f(m,w))
        if D==0 and mx!=f(m,w): print('note D=0 differs from f', m, mx, f(m,w))
print(path,'sets',len(d),'max k0',max(k0s.values()),'bad',bad)
