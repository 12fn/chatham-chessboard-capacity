#!/usr/bin/env python3
"""Checks that the transfer-matrix outputs imply the upper bound  full(m,n) <= f(m,n)  for all m>=1, n>=3
(via REPORT.md, Lemmas 1-4).  usage: verify.py [--cpp DIR] [--java DIR] [--widths 3,4,5,6,7] [--only cpp|java]
Exit status 0 iff every check passes."""
import sys,re,argparse
def f(m,n):
    if m<=2: return m*n
    T=-(-2*m//3)*n
    kf=T if n%2==0 else (T+1 if m==3 else T+2-(m%3))
    return kf+(1 if m%3==0 and n%4==2 and n>=6 else 0)+(1 if m==3 and n%4==3 else 0)
def load_cpp(path):
    d={}
    for l in open(path):
        t=re.fullmatch(r'w=(\d+) D=(\d+) m=(\d+) max=(\d+) states=(\d+)( DOM3=(YES|no\(\d+\)))?\s*',l)
        if not t: raise SystemExit('unparsable line in %s: %r'%(path,l))
        d.setdefault(int(t[2]),{})[int(t[3])]=(int(t[4]),t[7]=='YES')
    return d
def load_java(path):
    d={}
    for l in open(path):
        p=l.split()
        if len(p)!=5: raise SystemExit('unparsable line in %s: %r'%(path,l))
        w,D,m,mx,dom=map(int,p); d.setdefault(D,{})[m]=(mx,dom==1)
    return d
def check(d,w,name):
    errs=[]
    if sorted(d)!=list(range(1<<w)): return ['%s w=%d: rook-column sets missing'%(name,w)],None
    k0max=0
    for D in range(1<<w):
        ms=sorted(d[D])
        if ms!=list(range(1,len(ms)+1)): errs.append('%s w=%d D=%d: row counts not contiguous'%(name,w,D)); continue
        doms=[m for m in ms if d[D][m][1]]
        if not doms: errs.append('%s w=%d D=%d: no domination step found'%(name,w,D)); continue
        k0=doms[0]; k0max=max(k0max,k0); need=max(k0,7)
        if ms[-1]<need: errs.append('%s w=%d D=%d: table too short'%(name,w,D)); continue
        for m in ms:
            if d[D][m][0]>f(m,w): errs.append('%s w=%d D=%d m=%d: max %d exceeds f=%d'%(name,w,D,m,d[D][m][0],f(m,w)))
        if D==0:
            for m in ms:
                if d[0][m][0]!=f(m,w): errs.append('%s w=%d D=0 m=%d: max %d != f=%d'%(name,w,m,d[0][m][0],f(m,w)))
    return errs,k0max
ap=argparse.ArgumentParser(); ap.add_argument('--cpp',default='out'); ap.add_argument('--java',default='out')
ap.add_argument('--widths',default='3,4,5,6,7'); ap.add_argument('--only',default='')
a=ap.parse_args(); errs=[]
# arithmetic facts used in the human part
for m in range(7,400):
    for n in range(3,60):
        if f(m,n)!=f(m-3,n)+2*n: errs.append('period identity fails %d %d'%(m,n))
for m in range(1,400):
    for n in range(4,200):
        b,r=divmod(n,4)
        if (b-1)*f(m,4)+f(m,4+r)!=f(m,n): errs.append('strip identity fails %d %d'%(m,n))
    if f(m,4)!=4*(-(-2*m//3)): errs.append('f(m,4)')
for w in map(int,a.widths.split(',')):
    tabs={}
    if a.only!='java': tabs['cpp']=load_cpp('%s/cpp_w%d.txt'%(a.cpp,w))
    if a.only!='cpp': tabs['java']=load_java('%s/java_w%d.txt'%(a.java,w))
    for name,d in tabs.items():
        e,k0=check(d,w,name); errs+=e
        print('w=%d %-4s: %d rook-column sets, largest first domination step k0=%s, %s'%(w,name,len(d),k0,'OK' if not e else 'FAIL'))
    if len(tabs)==2:
        c,j=tabs['cpp'],tabs['java']; n=0
        for D in c:
            for m in c[D]:
                if D in j and m in j[D]:
                    n+=1
                    if c[D][m][0]!=j[D][m][0]: errs.append('w=%d D=%d m=%d: cpp max %d != java max %d'%(w,D,m,c[D][m][0],j[D][m][0]))
        print('w=%d cross-check cpp vs java maxima: %d entries compared'%(w,n))
for e in errs[:20]: print('ERROR',e)
print('RESULT:', 'ALL CHECKS PASS' if not errs else '%d ERRORS'%len(errs)); sys.exit(1 if errs else 0)
