#!/usr/bin/env python3
"""gen_potential.py W RATE -- compute a potential phi_D on states (A,B) for every rook-column set D at width W with
phi_D(B,C) >= phi_D(A,B) + |C| - RATE for all valid triples, phi_D(empty,empty) = 0 (smallest such: Bellman-Ford
fixpoint from (empty,empty)).  Prints the range and writes Lean literal  Pot<W>.lean.txt  (entries t = phi + OFF,
4 bits each (one hex digit), at index (encD(D)*5^W + enc(A))*5^W + enc(B); enc = base-5 digits, cell 0 first).
Not trusted: the Lean kernel re-checks every inequality."""
import itertools, sys
W, RATE = int(sys.argv[1]), int(sys.argv[2])
def att(t, di, dj):
    a, b = abs(di), abs(dj)
    if t == 1: return di == -1 and b == 1
    if t == 2: return di == 1 and b == 1
    if t == 3: return (a, b) in ((1, 2), (2, 1))
    return False
def compat(x, y, d):
    return not any(x[i] and y[j] and (att(x[i], d, j - i) or att(y[j], -d, i - j)) for i in range(W) for j in range(W))
def enc(r): return sum(c * 5 ** j for j, c in enumerate(r))
N = 5 ** W
entries = {}
lo, hi = 10 ** 9, -10 ** 9
for Dt in itertools.product([False, True], repeat=W):
    rows = [r for r in itertools.product(range(4), repeat=W) if all(r[j] == 0 for j in range(W) if Dt[j])]
    rows += [tuple(4 if i == j else 0 for i in range(W)) for j in range(W) if Dt[j]]
    below = {a: [b for b in rows if compat(a, b, 1)] for a in rows}
    d2 = {(a, c) for a in rows for c in rows if compat(a, c, 2)}
    cnt = {r: sum(1 for c in r if c) for r in rows}
    NEG = None
    phi = {(a, b): NEG for a in rows for b in below[a]}
    e = tuple([0] * W); phi[(e, e)] = 0
    for it in range(1000):
        ch = False
        for (a, b), v in list(phi.items()):
            if v is None: continue
            for c in below[b]:
                if (a, c) in d2:
                    nv = v + cnt[c] - RATE
                    if phi[(b, c)] is None or nv > phi[(b, c)]: phi[(b, c)] = nv; ch = True
        if not ch: break
    else: raise SystemExit('no fixpoint: potential does not exist')
    assert all(v is not None for v in phi.values())
    eD = sum(1 << j for j in range(W) if Dt[j])   # encD: bit j = Dt[j]
    for (a, b), v in phi.items():
        entries[(eD * N + enc(a)) * N + enc(b)] = v
        lo, hi = min(lo, v), max(hi, v)
    print('D', ''.join('1' if x else '0' for x in Dt), 'states', len(phi), 'iterations', it, 'phi range', min(phi.values()), max(phi.values()))
OFF = -lo
print('overall range', lo, hi, 'offset', OFF)
assert hi + OFF < 16
big = 0
for idx, v in entries.items(): big |= (v + OFF) << (4 * idx)
open('Pot%d.lean.txt' % W, 'w').write('0x%x\n' % big)
print('OFF', OFF, 'MAX', hi + OFF)
