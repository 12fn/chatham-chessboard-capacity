#!/usr/bin/env python3
# Auditor's own CP-SAT model with the paper's ORIGINAL rules: 7 piece types, no reductions, attacks colour-blind,
# no blocking.  usage: mysat.py timelimit m1xn1 m2xn2 ...   prints m n best bound status claimed_f
import sys
from ortools.sat.python import cp_model
def att(t,i,j,u,v):
    di,dj=u-i,v-j
    if di==0 and dj==0: return False
    if t=='K': return max(abs(di),abs(dj))==1
    if t=='Q': return di==0 or dj==0 or abs(di)==abs(dj)
    if t=='R': return di==0 or dj==0
    if t=='B': return abs(di)==abs(dj)
    if t=='N': return {abs(di),abs(dj)}=={1,2}
    if t=='W': return di==-1 and abs(dj)==1     # (i-1, j+-1)
    if t=='P': return di==1 and abs(dj)==1      # (i+1, j+-1)
def kf(m,n):
    a,i=divmod(m,3); T=-(-2*m//3)*n
    if n%2==0 or (i==2 and a>=1): return T
    if m==3 or (i==1 and a>=1): return T+1
    return T+2
def f(m,n): return kf(m,n)+(m%3==0 and n%4==2 and n>=6)+(m==3 and n%4==3)
TY='KQRBNWP'
def solve(m,n,tl):
    md=cp_model.CpModel(); cells=[(i,j) for i in range(m) for j in range(n)]
    x={(c,t):md.NewBoolVar('') for c in cells for t in TY}
    occ={c:sum(x[c,t] for t in TY) for c in cells}
    for c in cells: md.Add(occ[c]<=1)
    for c in cells:
        for t in TY:
            for e in cells:
                if att(t,*c,*e): md.Add(x[c,t]+occ[e]<=1)
    md.Maximize(sum(x.values()))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=5
    r=s.Solve(md); return int(s.ObjectiveValue()),int(s.BestObjectiveBound()),s.StatusName(r)
tl=float(sys.argv[1])
for b in sys.argv[2:]:
    m,n=map(int,b.split('x')); v,bd,st=solve(m,n,tl)
    print(m,n,v,bd,st,f(m,n),'MATCH' if v==bd==f(m,n) else ('UB<=f' if bd<=f(m,n) else 'CHECK'),flush=True)
