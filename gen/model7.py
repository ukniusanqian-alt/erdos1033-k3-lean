#!/usr/bin/env python3
"""Labelled, unsymmetrised integer model of a 7-vertex certificate of format erdos1033-k3-v1.

A labelled graph on {0,..,6} is given by its 21 bits in "vertex-major" order
   b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45 b06 b16 b26 b36 b46 b56
(the graph on the first k vertices is a prefix).  Families (PROOF.md of ukniusanqian-alt/erdos1033-bounds, k3/,
section 2) and the positions used here; "flag of w over a,b,.." lists the bits [a~w], [b~w], ..:

  sos (5,1)  : type on 0,1,2,3,4;  flags of the vertices 5 and 6 over 0,1,2,3,4
  sos (3,2)  : type on 0,1,2;      flags of the pairs (3,4) and (5,6): bits (0x,0y,1x,1y,2x,2y,xy)
  sos (1,3)  : one labelled vertex 0; flags of the triples (1,2,3) and (4,5,6): bits (0x,0y,0z,xy,xz,yz)
  k3lin      : triangle 0,1,2; flag of the triple (4,5,6): bits (0x,0y,0z,1x,1y,1z,2x,2y,2z,xy,xz,yz);
               test vertex 3
  k3sos (4,1): triangle 0,1,2 and vertex 4 (type bits 04,14,24); flags of the vertices 5 and 6 over 0,1,2,4;
               test vertex 3
  k2lin      : graph on 0,1,2,3,4 up to isomorphism; sign of the pair (5,6)
  k2sos (3,1): type on 0,1,2; flags of the vertices 3 and 4 over 0,1,2; sign of the pair (5,6)
  k2sos (1,2): labelled vertex 0; flags of the pairs (1,2) and (3,4): bits (0x,0y,xy); sign of the pair (5,6)

With D the least common multiple of the denominators, the weight of a labelled graph is the integer

   W21 =   M5[type] <L5[type][flag 5], L5[type][flag 6]>  +  M3[type] <L3[type][flag(3,4)], L3[type][flag(5,6)]>
         + M1 <L1[flag(1,2,3)], L1[flag(4,5,6)]>
         + [b01 b02 b12] ( (LAM[flag(4,5,6)] + MR[type] <LR[type][flag 5], LR[type][flag 6]>)
                           * (cnum - cden (b03 + b13 + b23)) + 1 )
         + (ALPHA[graph(0..4)] + MS3[type] <LS3[type][flag 3], LS3[type][flag 4]>
                               + MS1 <LS1[flag(1,2)], LS1[flag(3,4)]>) * (2 b56 - 1)

and  sum over the 5040 orderings of W21 = 5040 D val_c(H) + 144 T(H)  (T = number of triangles), so

   for every labelled graph on 7 vertices:  sum over the 5040 orderings of W21  <=  0

says val_c(H) <= -(1/D) t(H), t(H) = T(H)/35.  W21 does not change when the vertices 5 and 6 are exchanged, so the
sum is twice the sum over the 2520 orderings p with p(5) < p(6); this is what Lean evaluates, with the tables below.

Kernel-friendly form ("fast layer"): every Gram form is tabulated by raw flag bits and shifted to a natural number,
   Q5o = M5 <.,.> + OFF5,  Q3o = M3 <.,.> + OFF3,  Q1o = M1 <.,.> + OFF1,
   Xo  = LAM + MR <.,.> + OFFX   (12 bits),   Yo = ALPHA + MS3 <.,.> + MS1 <.,.> + OFFY   (10 bits),
   F21o = Q5o + Q3o + Q1o + (triangle ? Xo * (cnum - cden k) + 1 + OFFK : OFFK) + (b56 ? Yo : 2 OFFY - Yo)
        = W21 + OFF,   OFF = OFF5 + OFF3 + OFF1 + OFFK + OFFY.
"""
import itertools
import json
import os
import sys
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'cert_k3_N7_c4574_3125.json')
N = 7
PAIRS = [(i, j) for j in range(1, N) for i in range(j)]          # vertex-major
POS = {p: i for i, p in enumerate(PAIRS)}
NAMES = ['b%d%d' % p for p in PAIRS]


def lcm(a, b):
    return a * b // gcd(a, b)


def pair_index(m):
    """row-major pair index, as in verify_k3.py."""
    idx = {}
    n = 0
    for a in range(m):
        for b in range(a + 1, m):
            idx[(a, b)] = idx[(b, a)] = n
            n += 1
    return idx


def canon(code, m, s):
    """minimum row-major code over the orders of the last m - s vertices."""
    idx = pair_index(m)
    best = None
    for p in itertools.permutations(range(s, m)):
        o = tuple(range(s)) + p
        c = 0
        for a in range(m):
            for b in range(a + 1, m):
                if (code >> idx[(o[a], o[b])]) & 1:
                    c |= 1 << idx[(a, b)]
        if best is None or c < best:
            best = c
    return best


def flag_index_table(s, u, sigma):
    """dict: raw row-major code on s+u vertices (labelled part = sigma) -> index of its flag."""
    m = s + u
    idx = pair_index(m)
    idx_s = pair_index(s)
    base = 0
    for a in range(s):
        for b in range(a + 1, s):
            if (sigma >> idx_s[(a, b)]) & 1:
                base |= 1 << idx[(a, b)]
    free = [idx[(a, b)] for a in range(m) for b in range(a + 1, m) if b >= s]
    raw = {}
    for bits in range(1 << len(free)):
        c = base
        for t, p in enumerate(free):
            if (bits >> t) & 1:
                c |= 1 << p
        raw[c] = canon(c, m, s)
    order = {c: i for i, c in enumerate(sorted(set(raw.values())))}
    return {c: order[v] for c, v in raw.items()}


def raw_table(s, u, sigma, pairs):
    """list indexed by raw bits r (bit t of r = adjacency of the pair pairs[t] of the flag graph) -> flag index."""
    m = s + u
    idx = pair_index(m)
    idx_s = pair_index(s)
    base = 0
    for a in range(s):
        for b in range(a + 1, s):
            if (sigma >> idx_s[(a, b)]) & 1:
                base |= 1 << idx[(a, b)]
    tab = flag_index_table(s, u, sigma)
    out = []
    for r in range(1 << len(pairs)):
        c = base
        for t, p in enumerate(pairs):
            if (r >> t) & 1:
                c |= 1 << idx[p]
        out.append(tab[c])
    return out


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


# raw flag bit orders (pairs of the flag graph; labelled vertices first)
P32 = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
P13 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
P33 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
P12 = [(0, 1), (0, 2), (1, 2)]


def load(path=CERT):
    cert = json.load(open(path))
    assert cert['format'] == 'erdos1033-k3-v1' and cert['N'] == 7
    cnum, cden = cert['c']
    m = dict(cnum=cnum, cden=cden, L5={}, L3={}, L1=None, LR={}, LS3={}, LS1=None)
    den = dict(L5={}, L3={}, LR={}, LS3={})
    for blk in cert['sos']:
        s, u, sg = blk['s'], blk['u'], blk['sigma']
        if (s, u) == (5, 1):
            assert len(blk['L']) == 32 and sg not in m['L5']
            m['L5'][sg] = blk['L']; den['L5'][sg] = blk['den']
        elif (s, u) == (3, 2):
            assert len(blk['L']) == 72 and sg not in m['L3']
            f = raw_table(3, 2, sg, P32)
            m['L3'][sg] = [blk['L'][f[r]] for r in range(128)]; den['L3'][sg] = blk['den']
        else:
            assert (s, u) == (1, 3) and sg == 0 and len(blk['L']) == 20 and m['L1'] is None
            f = raw_table(1, 3, 0, P13)
            m['L1'] = [blk['L'][f[r]] for r in range(64)]; den['L1'] = blk['den']
    # K3-SOS: raw type t = b04 + 2 b14 + 4 b24; flag of w = [0w] + 2[1w] + 4[2w] + 8[4w]
    for blk in cert['k3sos']:
        assert (blk['s'], blk['u']) == (4, 1) and len(blk['L']) == 16
        sg, tri = blk['sigma'], tuple(blk['tri'])
        if tri == (1, 2, 3):        # theta = (4, 0, 1, 2)
            assert sg & 56 == 56
            t = sg & 7
            rows = [blk['L'][(f >> 3) | ((f & 7) << 1)] for f in range(16)]
        else:                        # theta = (0, 1, 2, 4)
            assert tri == (0, 1, 2) and sg & 11 == 11
            t = ((sg >> 2) & 1) | (((sg >> 4) & 1) << 1) | (((sg >> 5) & 1) << 2)
            rows = blk['L']
        assert t not in m['LR']
        m['LR'][t] = rows; den['LR'][t] = blk['den']
    for blk in cert['k2sos']:
        s, u, sg = blk['s'], blk['u'], blk['sigma']
        if (s, u) == (3, 1):
            assert len(blk['L']) == 8 and sg not in m['LS3']
            m['LS3'][sg] = blk['L']; den['LS3'][sg] = blk['den']
        else:
            assert (s, u) == (1, 2) and sg == 0 and len(blk['L']) == 6 and m['LS1'] is None
            f = raw_table(1, 2, 0, P12)
            m['LS1'] = [blk['L'][f[r]] for r in range(8)]; den['LS1'] = blk['den']
    lam, lamden = cert['k3lin']['lam'], cert['k3lin']['den']
    assert len(lam) == 816 and all(x >= 0 for x in lam)
    alpha = {}
    idx5 = pair_index(5)
    for adj, (num, d) in zip(cert['k2lin']['graphs'], cert['k2lin']['alpha']):
        assert len(adj) == 5 and num >= 0 and d > 0
        code = sum(1 << idx5[(a, b)] for a in range(5) for b in range(a + 1, 5) if (adj[a] >> b) & 1)
        c = canon(code, 5, 0)
        assert c not in alpha
        alpha[c] = Fraction(num, d)
    assert len(alpha) == 34
    D = lamden * cden
    dens = list(den['L5'].values()) + list(den['L3'].values()) + list(den['LS3'].values())
    dens += [d * cden for d in den['LR'].values()] + [a.denominator for a in alpha.values()]
    dens += [den[k] for k in ('L1', 'LS1') if k in den]
    for d in dens:
        D = lcm(D, d)
    m['D'] = D
    m['M5'] = {s: D // den['L5'][s] for s in m['L5']}
    m['M3'] = {s: D // den['L3'][s] for s in m['L3']}
    m['M1'] = D // den['L1'] if m['L1'] is not None else 0
    m['MR'] = {t: D // (den['LR'][t] * cden) for t in m['LR']}
    m['MS3'] = {s: D // den['LS3'][s] for s in m['LS3']}
    m['MS1'] = D // den['LS1'] if m['LS1'] is not None else 0
    f = raw_table(3, 3, 7, P33)
    k = D // (lamden * cden)
    m['LAM'] = [lam[f[r]] * k for r in range(4096)]
    m['ALPHA'] = []
    for r in range(1024):                    # r = row-major code of the graph on 0..4
        m['ALPHA'].append(int(alpha[canon(r, 5, 0)] * D))
    m['eps'] = Fraction(cert['eps'][0], cert['eps'][1])
    fast(m)
    return m


def k3type(b04, b14, b24):
    return b04 | b14 << 1 | b24 << 2


def fast(m):
    """the shifted tables of the fast layer."""
    cnum, cden = m['cnum'], m['cden']
    q5 = {s: [[m['M5'][s] * dot(L[f], L[g]) for g in range(32)] for f in range(32)] for s, L in m['L5'].items()}
    q3 = {s: [[m['M3'][s] * dot(L[f], L[g]) for g in range(128)] for f in range(128)] for s, L in m['L3'].items()}
    q1 = [[m['M1'] * dot(m['L1'][f], m['L1'][g]) for g in range(64)] for f in range(64)]
    m['OFF5'] = max(0, -min(min(min(r) for r in q) for q in q5.values()))
    m['OFF3'] = max(0, -min(min(min(r) for r in q) for q in q3.values()))
    m['OFF1'] = max(0, -min(min(r) for r in q1))
    m['Q5o'] = {s: [[v + m['OFF5'] for v in r] for r in q] for s, q in q5.items()}
    m['Q3o'] = {s: [[v + m['OFF3'] for v in r] for r in q] for s, q in q3.items()}
    m['Q1o'] = [[v + m['OFF1'] for v in r] for r in q1]
    # X: r12 = bits (04,05,06,14,15,16,24,25,26,45,46,56)
    X = []
    for r in range(4096):
        b04, b05, b06, b14, b15, b16, b24, b25, b26, b45, b46, b56 = [(r >> i) & 1 for i in range(12)]
        x = m['LAM'][r]
        t = k3type(b04, b14, b24)
        if t in m['LR']:
            x += m['MR'][t] * dot(m['LR'][t][b05 | b15 << 1 | b25 << 2 | b45 << 3],
                                  m['LR'][t][b06 | b16 << 1 | b26 << 2 | b46 << 3])
        X.append(x)
    m['X'] = X
    m['OFFX'] = max(0, -min(X))
    m['Xo'] = [x + m['OFFX'] for x in X]
    m['XMAX'] = max(m['Xo'])
    phi = [cnum - cden * k for k in range(4)]
    m['PHI'] = phi
    m['OFFK'] = max([m['OFFX'] * p for p in phi if p > 0] + [(m['XMAX'] - m['OFFX']) * (-p) for p in phi if p < 0] + [0])
    m['AK'] = [m['OFFK'] + 1 - m['OFFX'] * p for p in phi]
    assert all(a >= 0 for a in m['AK']) and all(m['AK'][k] >= m['XMAX'] * (-phi[k]) for k in range(4) if phi[k] < 0)
    # Y: r10 = bits (01,02,12,03,13,23,04,14,24,34)
    idx5 = pair_index(5)
    Y = []
    for r in range(1024):
        b = {p: (r >> i) & 1 for i, p in enumerate(PAIRS[:10])}
        code = sum(b[p] << idx5[p] for p in PAIRS[:10])
        y = m['ALPHA'][code]
        t = b[(0, 1)] | b[(0, 2)] << 1 | b[(1, 2)] << 2
        if t in m['LS3']:
            y += m['MS3'][t] * dot(m['LS3'][t][b[(0, 3)] | b[(1, 3)] << 1 | b[(2, 3)] << 2],
                                   m['LS3'][t][b[(0, 4)] | b[(1, 4)] << 1 | b[(2, 4)] << 2])
        if m['LS1'] is not None:
            y += m['MS1'] * dot(m['LS1'][b[(0, 1)] | b[(0, 2)] << 1 | b[(1, 2)] << 2],
                                m['LS1'][b[(0, 3)] | b[(0, 4)] << 1 | b[(3, 4)] << 2])
        Y.append(y)
    m['Y'] = Y
    m['OFFY'] = max(abs(y) for y in Y)
    m['Yo'] = [y + m['OFFY'] for y in Y]
    m['OFF'] = m['OFF5'] + m['OFF3'] + m['OFF1'] + m['OFFK'] + m['OFFY']


def split(bits):
    """the index arguments of the tables for a labelled graph (21 bits, vertex-major)."""
    (b01, b02, b12, b03, b13, b23, b04, b14, b24, b34, b05, b15, b25, b35, b45,
     b06, b16, b26, b36, b46, b56) = bits
    sg5 = (b01 | b02 << 1 | b03 << 2 | b04 << 3 | b12 << 4 | b13 << 5 | b14 << 6 | b23 << 7 | b24 << 8 | b34 << 9)
    return dict(
        sg5=sg5, f5=b05 | b15 << 1 | b25 << 2 | b35 << 3 | b45 << 4, g5=b06 | b16 << 1 | b26 << 2 | b36 << 3 | b46 << 4,
        t3=b01 | b02 << 1 | b12 << 2,
        f3=b03 | b04 << 1 | b13 << 2 | b14 << 3 | b23 << 4 | b24 << 5 | b34 << 6,
        g3=b05 | b06 << 1 | b15 << 2 | b16 << 3 | b25 << 4 | b26 << 5 | b56 << 6,
        f1=b01 | b02 << 1 | b03 << 2 | b12 << 3 | b13 << 4 | b23 << 5,
        g1=b04 | b05 << 1 | b06 << 2 | b45 << 3 | b46 << 4 | b56 << 5,
        tri=b01 & b02 & b12, k=b03 + b13 + b23,
        x=(b04 | b05 << 1 | b06 << 2 | b14 << 3 | b15 << 4 | b16 << 5 | b24 << 6 | b25 << 7 | b26 << 8 | b45 << 9
           | b46 << 10 | b56 << 11),
        y=b01 | b02 << 1 | b12 << 2 | b03 << 3 | b13 << 4 | b23 << 5 | b04 << 6 | b14 << 7 | b24 << 8 | b34 << 9,
        b56=b56)


def W21(m, bits):
    a = split(bits)
    w = 0
    if a['sg5'] in m['L5']:
        L = m['L5'][a['sg5']]
        w += m['M5'][a['sg5']] * dot(L[a['f5']], L[a['g5']])
    if a['t3'] in m['L3']:
        L = m['L3'][a['t3']]
        w += m['M3'][a['t3']] * dot(L[a['f3']], L[a['g3']])
    if m['L1'] is not None:
        w += m['M1'] * dot(m['L1'][a['f1']], m['L1'][a['g1']])
    if a['tri']:
        w += m['X'][a['x']] * (m['cnum'] - m['cden'] * a['k']) + 1
    w += m['Y'][a['y']] * (2 * a['b56'] - 1)
    return w


def F21o(m, bits):
    a = split(bits)
    w = m['Q5o'][a['sg5']][a['f5']][a['g5']] if a['sg5'] in m['Q5o'] else m['OFF5']
    w += m['Q3o'][a['t3']][a['f3']][a['g3']] if a['t3'] in m['Q3o'] else m['OFF3']
    w += m['Q1o'][a['f1']][a['g1']]
    if a['tri']:
        p = m['PHI'][a['k']]
        xo = m['Xo'][a['x']]
        w += m['AK'][a['k']] + xo * p if p >= 0 else m['AK'][a['k']] - xo * (-p)
    else:
        w += m['OFFK']
    w += m['Yo'][a['y']] if a['b56'] else 2 * m['OFFY'] - m['Yo'][a['y']]
    return w


_PIDX = {}


def perm_bits(bits, p):
    """bits of the relabelled graph B'(i, j) = B(p[i], p[j])."""
    ix = _PIDX.get(p)
    if ix is None:
        ix = _PIDX[p] = tuple(POS[(min(p[i], p[j]), max(p[i], p[j]))] for (i, j) in PAIRS)
    return tuple([bits[t] for t in ix])


def code21(bits):
    """the first bit is the most significant."""
    c = 0
    for b in bits:
        c = 2 * c + b
    return c


HALF = [p for p in itertools.permutations(range(N)) if p[5] < p[6]]       # lexicographic order
TRANS = {k: [(i, j) for j in range(1, k) for i in range(j)] for k in range(2, N + 1)}


def swap_perm(i, j):
    p = list(range(N))
    p[i], p[j] = j, i
    return tuple(p)


def level_ok(bits, k):
    """the graph on the first k vertices (prefix of bits) is not lexicographically decreased by a transposition."""
    n = k * (k - 1) // 2
    pre = tuple(bits[:n])
    full = pre + (0,) * (21 - n)
    for (i, j) in TRANS[k]:
        if perm_bits(full, swap_perm(i, j))[:n] < pre:
            return False
    return True


def prefixes(k):
    """all bit prefixes for the first k vertices that pass level_ok at the levels 3..k."""
    cur = [()]
    for j in range(2, k + 1):
        nxt = []
        for pre in cur:
            for ext in itertools.product((0, 1), repeat=j - 1):
                b = pre + ext
                if level_ok(b, j):
                    nxt.append(b)
        cur = nxt
    return cur


def canonical(bits):
    """(minimum code over all relabellings, a permutation attaining it)."""
    best, bp = None, None
    for p in itertools.permutations(range(N)):
        c = perm_bits(bits, p)
        if best is None or c < best:
            best, bp = c, p
    return best, bp


def triangles(bits):
    B = [[0] * N for _ in range(N)]
    for (i, j), b in zip(PAIRS, bits):
        B[i][j] = B[j][i] = b
    return sum(1 for x, y, z in itertools.combinations(range(N), 3) if B[x][y] and B[x][z] and B[y][z])


if __name__ == '__main__':
    m = load(sys.argv[1] if len(sys.argv) > 1 else CERT)
    D = m['D']
    print('D =', D, '(%d bits); OFF =' % D.bit_length(), m['OFF'], '(%d bits)' % m['OFF'].bit_length())
    mins = prefixes(7)
    print([len(prefixes(k)) for k in range(2, 7)], len(mins), 'labelled graphs pass the transposition test')
    seen = {}
    for bits in mins:
        seen.setdefault(canonical(bits)[0], bits)
    print(len(seen), 'isomorphism classes')
    assert len(seen) == 1044
    worst, eps = None, None
    import random
    rnd = random.Random(1)
    for cbits in seen:
        vals = [W21(m, perm_bits(cbits, p)) for p in HALF]
        if rnd.random() < 0.05:              # the fast layer and the symmetry under exchanging 5 and 6
            sw = swap_perm(5, 6)
            for p in HALF:
                pb = perm_bits(cbits, p)
                assert F21o(m, pb) == W21(m, pb) + m['OFF'] and W21(m, perm_bits(pb, sw)) == W21(m, pb)
        v = 2 * sum(vals)
        assert v <= 0, cbits
        T = triangles(cbits)
        if T:
            e = -Fraction(v - 144 * T, 5040 * D) / Fraction(T, 35)
            eps = e if eps is None or e < eps else eps
        worst = v if worst is None or v > worst else worst
    print('all of them: symmetrised sum <= 0; maximum =', worst)
    print('eps recomputed from the labelled model =', eps, ' certificate file says', m['eps'])
    assert eps == m['eps']
    print('OK')
