#!/usr/bin/env python3
"""Labelled, unsymmetrised integer model of a 6-vertex certificate of format erdos1033-k3-v1.

Families (see PROOF.md of ukniusanqian-alt/erdos1033-bounds, k3/, section 2); a labelled graph on {0,..,5} is
given by its 15 bits b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45:

  sos (4,1) : type on 0,1,2,3 (code = [01] + 2[02] + 4[03] + 8[12] + 16[13] + 32[23]); flag of a vertex w over the
              type = [0w] + 2[1w] + 4[2w] + 8[3w];  A = 4, B = 5
  sos (2,2) : type on 0,1 (code [01]); flag of an ordered pair (x, y) given by the five bits
              ([0x], [0y], [1x], [1y], [xy]), up to swapping x and y;  A = (2,3), B = (4,5)
  sos (0,3) : flag of a triple = its number of edges;  A = (0,1,2), B = (3,4,5)
  k3lin     : labelled triangle 0,1,2; flag of the ordered pair (3,4) given by the seven bits
              ([03], [04], [13], [14], [23], [24], [34]), up to swapping; test vertex 5
  k3sos     : labelled triangle 0,1,2; flag of a vertex w = [0w] + 2[1w] + 4[2w]; A = 3, B = 4, test vertex 5
  k2lin     : graph on 0,1,2,3 up to isomorphism; sign of the pair (4,5)
  k2sos(2,1): type on 0,1; flag of a vertex w = [0w] + 2[1w]; A = 2, B = 3; sign of the pair (4,5)

With D the least common multiple of the denominators, the weight of a labelled graph is the integer

   W15 =   M4[type] * <L4[type][flag 4], L4[type][flag 5]>
         + M2[b01] * <L2[b01][flag(2,3)], L2[b01][flag(4,5)]>
         + M0 * <L0[edges(0,1,2)], L0[edges(3,4,5)]>
         + [b01 b02 b12] * ( (LAM[flag(3,4)] + MR * <LR[flag 3], LR[flag 4]>) * (cnum - cden*(b05+b15+b25)) + 1 )
         + (ALPHA[graph(0,1,2,3)] + MS[b01] * <LS[b01][flag 2], LS[b01][flag 3]>) * (2*b45 - 1)

and  sum over the 720 orderings of W15 = 720 * D * val_c(H) + 36 * T(H),  so the claim

   for every labelled graph on 6 vertices:  sum over the 720 orderings of W15  <=  0

says val_c(H) <= -(1/D) * t(H) with t(H) = T(H)/20 (triangle density).  The sum is invariant under relabelling,
so this script evaluates it for the labelled graphs whose code is a local minimum under the five adjacent
transpositions (the same 325 graphs as the kernel check in Lean); every graph can be relabelled to such a graph.
"""
import itertools
import json
import os
import sys
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'cert_k3_N6_c99_68.json')
N = 6
PAIRS = [(a, b) for a in range(N) for b in range(a + 1, N)]
POS = {p: i for i, p in enumerate(PAIRS)}
PERMS = list(itertools.permutations(range(N)))


def lcm(a, b):
    return a * b // gcd(a, b)


def pair_index(m):
    idx = {}
    n = 0
    for a in range(m):
        for b in range(a + 1, m):
            idx[(a, b)] = idx[(b, a)] = n
            n += 1
    return idx


def code_of(bit, order, m):
    """code of the graph on ordered vertices order[0..m-1]; bit(x, y) = adjacency."""
    idx = pair_index(m)
    c = 0
    for a in range(m):
        for b in range(a + 1, m):
            if bit(order[a], order[b]):
                c |= 1 << idx[(a, b)]
    return c


def canon(code, m, s):
    """minimum code over the orders of the last m - s vertices."""
    idx = pair_index(m)

    def bit(x, y):
        return (code >> idx[(x, y)]) & 1
    return min(code_of(bit, tuple(range(s)) + p, m) for p in itertools.permutations(range(s, m)))


def flag_index_table(s, u, sigma):
    """dict: raw code on s+u vertices (labelled part = sigma) -> index of its flag."""
    m = s + u
    idx = pair_index(m)
    base = 0
    idx_s = pair_index(s)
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


def load(path=CERT):
    cert = json.load(open(path))
    assert cert['format'] == 'erdos1033-k3-v1' and cert['N'] == 6
    cnum, cden = cert['c']
    m = dict(cnum=cnum, cden=cden, L4={}, L2={}, L0=None, LR=None, LS={})
    den = dict(L4={}, L2={}, LS={})
    for blk in cert['sos']:
        s, u, sg = blk['s'], blk['u'], blk['sigma']
        if (s, u) == (4, 1):
            assert len(blk['L']) == 16
            m['L4'][sg] = blk['L']; den['L4'][sg] = blk['den']
        elif (s, u) == (2, 2):
            assert len(blk['L']) == 20
            m['L2'][sg] = blk['L']; den['L2'][sg] = blk['den']
        else:
            assert (s, u) == (0, 3) and sg == 0 and len(blk['L']) == 4 and m['L0'] is None
            m['L0'] = blk['L']; den['L0'] = blk['den']
    for blk in cert['k3sos']:
        assert (blk['s'], blk['u'], blk['sigma'], blk['tri']) == (3, 1, 7, [0, 1, 2]) and len(blk['L']) == 8
        assert m['LR'] is None
        m['LR'] = blk['L']; den['LR'] = blk['den']
    for blk in cert['k2sos']:
        assert (blk['s'], blk['u']) == (2, 1) and len(blk['L']) == 4, 'only the K2-SOS family (2,1) is supported'
        m['LS'][blk['sigma']] = blk['L']; den['LS'][blk['sigma']] = blk['den']
    lam, lamden = cert['k3lin']['lam'], cert['k3lin']['den']
    assert len(lam) == 72 and all(x >= 0 for x in lam)
    # alpha by canonical code of the 4-vertex graph
    alpha = {}
    for adj, (num, d) in zip(cert['k2lin']['graphs'], cert['k2lin']['alpha']):
        assert len(adj) == 4 and num >= 0 and d > 0
        c = canon(code_of(lambda x, y: (adj[x] >> y) & 1, (0, 1, 2, 3), 4), 4, 0)
        assert c not in alpha
        alpha[c] = Fraction(num, d)
    assert len(alpha) == 11
    D = lamden * cden
    dens = list(den['L4'].values()) + list(den['L2'].values()) + list(den['LS'].values())
    dens += [den[k] for k in ('L0', 'LR') if k in den] + [a.denominator for a in alpha.values()]
    if 'LR' in den:
        dens.append(den['LR'] * cden)
    for d in dens:
        D = lcm(D, d)
    m['D'] = D
    m['M4'] = {s: D // den['L4'][s] for s in m['L4']}
    m['M2'] = {s: D // den['L2'][s] for s in m['L2']}
    m['M0'] = D // den['L0'] if m['L0'] is not None else 0
    m['MR'] = D // (den['LR'] * cden) if m['LR'] is not None else 0
    m['MS'] = {s: D // den['LS'][s] for s in m['LS']}
    m['LAM72'] = [x * (D // (lamden * cden)) for x in lam]
    m['ALPHAC'] = {c: int(a * D) for c, a in alpha.items()}
    m['eps'] = Fraction(cert['eps'][0], cert['eps'][1])
    # tables indexed by raw bits
    t2 = {sg: flag_index_table(2, 2, sg) for sg in (0, 1)}
    # raw 5 bits (x02, x03, x12, x13, x23) -> flag index, for each type b01
    m['F2'] = {}
    for sg in (0, 1):
        tab = []
        for r in range(32):
            x02, x03, x12, x13, x23 = [(r >> i) & 1 for i in range(5)]
            tab.append(t2[sg][sg | x02 << 1 | x03 << 2 | x12 << 3 | x13 << 4 | x23 << 5])
        m['F2'][sg] = tab
    t3 = flag_index_table(3, 2, 7)
    # raw 7 bits (x03, x04, x13, x14, x23, x24, x34) -> flag index
    tab = []
    for r in range(128):
        x03, x04, x13, x14, x23, x24, x34 = [(r >> i) & 1 for i in range(7)]
        tab.append(t3[1 | 2 | x03 << 2 | x04 << 3 | 16 | x13 << 5 | x14 << 6 | x23 << 7 | x24 << 8 | x34 << 9])
    m['LAM'] = [m['LAM72'][i] for i in tab]            # 128 entries, by raw bits
    m['ALPHA'] = [m['ALPHAC'][canon(r, 4, 0)] for r in range(64)]   # 64 entries, by raw code of (0,1,2,3)
    return m


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def make_W15(m):
    L4, M4, L2, M2, L0, M0, LR, MR, LS, MS = (m[k] for k in ('L4', 'M4', 'L2', 'M2', 'L0', 'M0', 'LR', 'MR', 'LS', 'MS'))
    LAM, ALPHA, F2, cnum, cden = (m[k] for k in ('LAM', 'ALPHA', 'F2', 'cnum', 'cden'))

    def W15(b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45):
        w = 0
        sg = b01 | b02 << 1 | b03 << 2 | b12 << 3 | b13 << 4 | b23 << 5
        if sg in L4:
            w += M4[sg] * dot(L4[sg][b04 | b14 << 1 | b24 << 2 | b34 << 3], L4[sg][b05 | b15 << 1 | b25 << 2 | b35 << 3])
        if b01 in L2:
            fa = F2[b01][b02 | b03 << 1 | b12 << 2 | b13 << 3 | b23 << 4]
            fb = F2[b01][b04 | b05 << 1 | b14 << 2 | b15 << 3 | b45 << 4]
            w += M2[b01] * dot(L2[b01][fa], L2[b01][fb])
        if L0 is not None:
            w += M0 * dot(L0[b01 + b02 + b12], L0[b34 + b35 + b45])
        if b01 and b02 and b12:
            x = LAM[b03 | b04 << 1 | b13 << 2 | b14 << 3 | b23 << 4 | b24 << 5 | b34 << 6]
            if LR is not None:
                x += MR * dot(LR[b03 | b13 << 1 | b23 << 2], LR[b04 | b14 << 1 | b24 << 2])
            w += x * (cnum - cden * (b05 + b15 + b25)) + 1
        y = ALPHA[sg]
        if b01 in LS:
            y += MS[b01] * dot(LS[b01][b02 | b12 << 1], LS[b01][b03 | b13 << 1])
        w += y * (2 * b45 - 1)
        return w
    return W15


def perm_bits(bits, p):
    """bits of the relabelled graph B'(i, j) = B(p[i], p[j])."""
    out = []
    for (i, j) in PAIRS:
        x, y = sorted((p[i], p[j]))
        out.append(bits[POS[(x, y)]])
    return tuple(out)


def code15(bits):
    return sum(b << i for i, b in enumerate(bits))


def adjacent_swaps():
    out = []
    for k in range(N - 1):
        p = list(range(N))
        p[k], p[k + 1] = p[k + 1], p[k]
        out.append(tuple(p))
    return out


def is_min(bits):
    c = code15(bits)
    return all(code15(perm_bits(bits, p)) >= c for p in adjacent_swaps())


def symsum(W15, bits):
    return sum(W15(*perm_bits(bits, p)) for p in PERMS)


def triangles(bits):
    B = [[0] * N for _ in range(N)]
    for (i, j), b in zip(PAIRS, bits):
        B[i][j] = B[j][i] = b
    return sum(1 for x, y, z in itertools.combinations(range(N), 3) if B[x][y] and B[x][z] and B[y][z])


if __name__ == '__main__':
    m = load(sys.argv[1] if len(sys.argv) > 1 else CERT)
    W15 = make_W15(m)
    D = m['D']
    mins = [bits for bits in itertools.product((0, 1), repeat=15) if is_min(bits)]
    print('D =', D, '(%d bits);' % D.bit_length(), len(mins), 'labelled graphs are local minima under adjacent transpositions')
    worst, eps = None, None
    for bits in mins:
        v = symsum(W15, bits)
        assert v <= 0, bits
        T = triangles(bits)
        if T:
            e = -Fraction(v - 36 * T, 720 * D) / Fraction(T, 20)
            eps = e if eps is None or e < eps else eps
        worst = v if worst is None or v > worst else worst
    print('all of them: symmetrised sum <= 0; maximum =', worst)
    print('eps recomputed from the labelled model =', eps, ' certificate file says', m['eps'])
    assert eps == m['eps']
    # relabelling invariance, spot check
    import random
    rnd = random.Random(1)
    for _ in range(20):
        bits = tuple(rnd.randint(0, 1) for _ in range(15))
        p = rnd.choice(PERMS)
        assert symsum(W15, bits) == symsum(W15, perm_bits(bits, p)) <= 0
    print('OK')
