#!/usr/bin/env python3
"""Labelled, unsymmetrised integer model of a 5-vertex certificate of format erdos1033-k3-v1.

The certificate uses four families (see PROOF.md of ukniusanqian-alt/erdos1033-bounds, k3/, section 2):
  sos (3,1) : types with code 3, 4, 7 on the labels 0,1,2 (code = [0~1] + 2[0~2] + 4[1~2]); flag of an extra
              vertex w = [0~w] + 2[1~w] + 4[2~w]
  sos (1,2) : one label 0 and an ordered pair (p, q); flag index = ([0~p] + [0~q]) + 3[p~q]
  k3lin     : labelled triangle 0,1,2, flag vertex 3, test vertex 4
  k2lin     : graph on 0,1,2 (given by its number of edges), sign of the pair (3,4)

With D the least common multiple of the denominators, the weight of a labelled graph on {0,..,4} with bits
(b01,b02,b03,b04,b12,b13,b14,b23,b24,b34) is the integer

   W10 =   M3[type] * <L3[type][flag 3], L3[type][flag 4]>          type = (b01,b02,b12)
         + M1 * <L1[flag(1,2)], L1[flag(3,4)]>
         + [b01 b02 b12] * ( LAM[flag 3] * (cnum - cden*(b04+b14+b24)) + 1 )
         + ALPHA[b01+b02+b12] * (2*b34 - 1)

and  sum over the 120 orderings of W10 = 120 * D * val_c(H) + 6 * T(H) * 2,  hence the claim checked here,

   for every labelled graph on 5 vertices:  sum over the 120 orderings of W10  <=  0,

says val_c(H) <= -(1/D) * t(H) with t(H) = T(H)/10 (triangle density).  The "+ 1" is the triangle term.
"""
import itertools
import json
import os
import sys
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'cert_k3_N5_c143.json')


def lcm(a, b):
    return a * b // gcd(a, b)


def load(path=CERT):
    cert = json.load(open(path))
    assert cert['format'] == 'erdos1033-k3-v1' and cert['N'] == 5
    assert cert['k3sos'] == [] and cert['k2sos'] == []
    cnum, cden = cert['c']
    L3, den3, L1, den1 = {}, {}, None, None
    for blk in cert['sos']:
        if blk['s'] == 3:
            assert blk['u'] == 1 and len(blk['L']) == 8
            L3[blk['sigma']] = blk['L']
            den3[blk['sigma']] = blk['den']
        else:
            assert blk['s'] == 1 and blk['u'] == 2 and blk['sigma'] == 0 and len(blk['L']) == 6 and L1 is None
            L1, den1 = blk['L'], blk['den']
    lam, lamden = cert['k3lin']['lam'], cert['k3lin']['den']
    assert len(lam) == 8 and all(x >= 0 for x in lam)
    alpha = [None] * 4
    for adj, (num, den) in zip(cert['k2lin']['graphs'], cert['k2lin']['alpha']):
        assert len(adj) == 3 and num >= 0 and den > 0
        edges = sum(bin(a).count('1') for a in adj) // 2
        assert alpha[edges] is None
        alpha[edges] = Fraction(num, den)
    assert all(a is not None for a in alpha)
    D = lamden * cden
    for d in list(den3.values()) + [den1] + [a.denominator for a in alpha]:
        D = lcm(D, d)
    M3 = {s: D // den3[s] for s in L3}
    M1 = D // den1
    LAM = [x * (D // (lamden * cden)) for x in lam]
    ALPHA = [int(a * D) for a in alpha]
    return dict(cnum=cnum, cden=cden, L3=L3, M3=M3, L1=L1, M1=M1, LAM=LAM, ALPHA=ALPHA, D=D,
                eps=Fraction(cert['eps'][0], cert['eps'][1]))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def flag1(x01, x02, x12):
    """index of the flag with one labelled vertex 0 and unlabelled vertices 1, 2."""
    return (x01 + x02) + 3 * x12


def make_W10(m):
    L3, M3, L1, M1, LAM, ALPHA, cnum, cden = (m[k] for k in ('L3', 'M3', 'L1', 'M1', 'LAM', 'ALPHA', 'cnum', 'cden'))

    def W10(b01, b02, b03, b04, b12, b13, b14, b23, b24, b34):
        w = 0
        sigma = b01 + 2 * b02 + 4 * b12
        if sigma in L3:
            w += M3[sigma] * dot(L3[sigma][b03 + 2 * b13 + 4 * b23], L3[sigma][b04 + 2 * b14 + 4 * b24])
        w += M1 * dot(L1[flag1(b01, b02, b12)], L1[flag1(b03, b04, b34)])
        if b01 and b02 and b12:
            w += LAM[b03 + 2 * b13 + 4 * b23] * (cnum - cden * (b04 + b14 + b24)) + 1
        w += ALPHA[b01 + b02 + b12] * (2 * b34 - 1)
        return w
    return W10


PAIRS = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
PERMS = list(itertools.permutations(range(5)))


def symsum(W10, bits):
    B = [[0] * 5 for _ in range(5)]
    for (i, j), b in zip(PAIRS, bits):
        B[i][j] = B[j][i] = b
    return sum(W10(*[B[p[i]][p[j]] for (i, j) in PAIRS]) for p in PERMS)


if __name__ == '__main__':
    m = load(sys.argv[1] if len(sys.argv) > 1 else CERT)
    W10 = make_W10(m)
    D = m['D']
    worst = None
    eps = None
    for bits in itertools.product((0, 1), repeat=10):
        v = symsum(W10, bits)
        assert v <= 0, bits
        b01, b02, b03, b04, b12, b13, b14, b23, b24, b34 = bits
        B = [[0] * 5 for _ in range(5)]
        for (i, j), b in zip(PAIRS, bits):
            B[i][j] = B[j][i] = b
        T = sum(1 for x, y, z in itertools.combinations(range(5), 3) if B[x][y] and B[x][z] and B[y][z])
        if T:
            # symsum = 120*D*val + 12*T ;  -val / (T/10)
            e = -Fraction(v - 12 * T, 120 * D) / Fraction(T, 10)
            eps = e if eps is None or e < eps else eps
        worst = v if worst is None or v > worst else worst
    print('D =', D, '(%d bits)' % D.bit_length())
    print('all 1024 labelled graphs: symmetrised sum <= 0; maximum =', worst)
    print('eps recomputed from the labelled model =', eps, ' certificate file says', m['eps'])
    assert eps == m['eps']
    print('OK')
