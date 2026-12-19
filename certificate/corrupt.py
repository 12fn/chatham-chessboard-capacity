#!/usr/bin/env python3
"""corrupt.py SRC DST KIND W -- writes a corrupted copy of certificate file SRC (width W) to DST (mutation tests)."""
import sys
src, dst, kind, w = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
L = open(src).read().split('\n')
if L[-1] == '': L.pop()
blocks = []          # [header, [level lines]]
for l in L:
    if l.startswith('D '): blocks.append([l, []])
    else: blocks[-1][1].append(l)
def lv(b, k): p = b[1][k].split(' '); return p[0], p[1]
def setlv(b, k, s): b[1][k] = '%d %s' % (k, s)
def first_finite(s, pred=lambda c: True):
    return next(i for i, c in enumerate(s) if c != '.' and pred(c))
if kind == 'C1':      # u_0(empty,empty) := -inf   (only C1 can see this)
    b = blocks[0]; _, s = lv(b, 0); setlv(b, 0, '.' + s[1:])
elif kind == 'C2':    # lower one reachable value at level 2 of D=0   (only C2 can see this)
    b = blocks[0]; _, s = lv(b, 2); i = first_finite(s, lambda c: c > '0'); setlv(b, 2, s[:i] + chr(ord(s[i]) - 1) + s[i+1:])
elif kind == 'C2inf': # one reachable value at level 4 of D=0 replaced by -inf
    b = blocks[0]; _, s = lv(b, 4); i = first_finite(s); setlv(b, 4, s[:i] + '.' + s[i+1:])
elif kind == 'C3':    # +1 on every finite value at every level >= 1 (consistent for C1, C2, C4; only C3 can see it)
    for b in blocks:
        for k in range(1, len(b[1])):
            _, s = lv(b, k); setlv(b, k, ''.join(c if c == '.' else chr(ord(c) + 1) for c in s))
elif kind == 'C4':    # drop the last level of D=0 (K -> K-1): domination is then claimed one level too early
    b = blocks[0]; b[1].pop(); h = b[0].split(); h[3] = str(int(h[3]) - 1); b[0] = ' '.join(h)
elif kind == 'K5':    # K below 6
    b = blocks[0]; h = b[0].split(); K = int(h[3]); b[1] = b[1][:6]; h[3] = '5'; b[0] = ' '.join(h)
elif kind == 'delD':  # delete the block of D=1
    del blocks[1]
elif kind == 'swapD': # swap blocks D=1 and D=2
    blocks[1], blocks[2] = blocks[2], blocks[1]
elif kind == 'short': # one level line one character short
    b = blocks[0]; _, s = lv(b, 3); setlv(b, 3, s[:-1])
elif kind == 'maxup': # raise one maximal value at level 3 of D=0 by 1
    b = blocks[0]; _, s = lv(b, 3); m = max(c for c in s if c != '.'); i = s.index(m); setlv(b, 3, s[:i] + chr(ord(m) + 1) + s[i+1:])
else: raise SystemExit('unknown kind')
with open(dst, 'w') as f:
    for h, ls in blocks: f.write(h + '\n' + ''.join(l + '\n' for l in ls))
