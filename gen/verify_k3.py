#!/usr/bin/env python3
"""
verify_k3.py -- exact, self-contained checker for certificates of format "erdos1033-k3-v1" (Erdos problem 1033).

Usage:   python3 verify_k3.py CERT.json [nproc]
Only the Python standard library is used (integers and fractions.Fraction; no floating point enters any decision).

WHAT IS CHECKED.  The certificate contains N, a rational c, the list of all N-vertex graphs, and multipliers
   Q_sigma = L L^T / den   (SOS blocks; s labelled + 2u unlabelled = N vertices)
   lambda_F >= 0           (K3-flags F: a labelled triangle plus N-4 unlabelled vertices)
   R_j = L L^T / den       (types sigma_j on s labels containing the triangle tri_j, flags with u unlabelled,
                            s + 2u + 1 = N)
   alpha_F >= 0            ((N-2)-vertex graphs F)
   S_tau = L L^T / den     (types tau on s labels, flags with u unlabelled, s + 2u = N - 2).
For a graph H on N vertices let pi be a uniformly random ordering (bijection {0..N-1} -> V(H)) and put

   val(H) =  sum_sigma  E[ 1{pi_0..pi_{s-1} induces sigma} * Q_sigma[ flag(theta,A), flag(theta,B) ] ]
           + sum_F lambda_F E[ 1{pi_0 pi_1 pi_2 is a triangle, flag(theta, pi_3..pi_{N-2}) = F} * (c - k) ],
                                                   k = number of neighbours of pi_{N-1} among pi_0, pi_1, pi_2
           + sum_j   E[ 1{pi_0..pi_{s-1} induces sigma_j} * R_j[ flag(theta,A), flag(theta,B) ] * (c - k_j) ],
                                                   k_j = number of neighbours of pi_{N-1} among pi_t, t in tri_j
           + sum_F alpha_F E[ e(pi_{N-2}, pi_{N-1}) * 1{H[pi_0..pi_{N-3}] is isomorphic to F} ]
           + sum_tau E[ e(pi_{N-2}, pi_{N-1}) * 1{pi_0..pi_{s-1} induces tau} * S_tau[ flag(theta,A), flag(theta,B) ] ]

with theta = (pi_0..pi_{s-1}), A = the next u vertices, B = the u vertices after A, and e(x,y) = +1 if x ~ y,
-1 otherwise.  The script verifies, for the complete list of N-vertex graphs,

        val(H) <= 0  for every triangle-free H,      val(H) <= - eps * t(H)  for every H with a triangle,

where t(H) = (number of triangles)/C(N,3) and eps > 0 is computed here as min over H of -val(H)/t(H).
By Theorem 1 of PROOF.md this implies:  every graph G on n vertices with 4 e(G) >= n^2 that contains a triangle
has a triangle uvw with d(u)+d(v)+d(w) > c n;  in particular h(n) > c n for every n >= 3.

Conventions (they define what the numbers in the file mean): a graph on ordered vertices v_0..v_{m-1} has
code = sum over pairs a<b in lexicographic order of [v_a ~ v_b] << index; a flag is represented by the minimum code
over all orders of its unlabelled vertices (labelled ones first); the flags of a labelled type are indexed by
increasing canonical code.
"""
import itertools
import json
import sys
from fractions import Fraction
from math import comb, factorial, perm


def pair_index(m):
    """idx[a][b] = position of the pair (a,b), a<b, in the lexicographic list of pairs of {0..m-1}."""
    idx = [[-1] * m for _ in range(m)]
    n = 0
    for a in range(m):
        for b in range(a + 1, m):
            idx[a][b] = idx[b][a] = n
            n += 1
    return idx, n


class Flags:
    """flags with s labelled and u unlabelled vertices."""

    def __init__(self, s, u):
        self.s, self.u, self.m = s, u, s + u
        self.idx, self.npairs = pair_index(self.m)
        self.orders = [tuple(range(s)) + p for p in itertools.permutations(range(s, self.m))]
        self.cache = {}
        self.fam = {}
        idx_s, _ = pair_index(s)
        self.sig_pos = [(idx_s[a][b], self.idx[a][b]) for a in range(s) for b in range(a + 1, s)]
        self.free = [self.idx[a][b] for a in range(self.m) for b in range(a + 1, self.m) if b >= s]

    def embed_type(self, sigma):
        """bits of the type sigma placed at their positions in the (s+u)-vertex code."""
        c = 0
        for ps, pm in self.sig_pos:
            if (sigma >> ps) & 1:
                c |= 1 << pm
        return c

    def canon(self, code):
        r = self.cache.get(code)
        if r is None:
            if self.u <= 1:
                r = code
            else:
                m, idx = self.m, self.idx
                bits = [[(code >> idx[a][b]) & 1 if a != b else 0 for b in range(m)] for a in range(m)]
                r = None
                for o in self.orders:
                    c = 0
                    for a in range(m):
                        ba = bits[o[a]]
                        ia = idx[a]
                        for b in range(a + 1, m):
                            if ba[o[b]]:
                                c |= 1 << ia[b]
                    if r is None or c < r:
                        r = c
            self.cache[code] = r
        return r

    def family(self, sigma):
        """dict canonical code -> index, for the flags of type sigma."""
        f = self.fam.get(sigma)
        if f is None:
            base = self.embed_type(sigma)
            codes = set()
            for bits in range(1 << len(self.free)):
                c = base
                for t, p in enumerate(self.free):
                    if (bits >> t) & 1:
                        c |= 1 << p
                codes.add(self.canon(c))
            f = {c: i for i, c in enumerate(sorted(codes))}
            self.fam[sigma] = f
        return f

    def code(self, A, labelled, extra):
        """code of the graph induced by the ordered vertices labelled + extra (A = adjacency matrix)."""
        vs = labelled + extra
        c = 0
        idx = self.idx
        for a in range(len(vs)):
            Aa = A[vs[a]]
            ia = idx[a]
            for b in range(a + 1, len(vs)):
                if Aa[vs[b]]:
                    c |= 1 << ia[b]
        return c


def gram(L):
    rows = len(L)
    G = [[0] * rows for _ in range(rows)]
    for a in range(rows):
        La = L[a]
        for b in range(a, rows):
            v = sum(x * y for x, y in zip(La, L[b]))
            G[a][b] = v
            G[b][a] = v
    return G


def check_int_matrix(L, rows):
    assert isinstance(L, list) and len(L) == rows and rows > 0
    width = len(L[0])
    for row in L:
        assert isinstance(row, list) and len(row) == width
        for v in row:
            assert isinstance(v, int) and not isinstance(v, bool)


def type_prefixes(s, sigmas):
    """for the depth-first search over injective tuples: pref[d] = set of codes (in the s-vertex pair indexing,
    restricted to the first d vertices) of prefixes of the given labelled types."""
    idx, _ = pair_index(s)
    pref = [set() for _ in range(s + 1)]
    masks = []
    for d in range(s + 1):
        m = 0
        for a in range(d):
            for b in range(a + 1, d):
                m |= 1 << idx[a][b]
        masks.append(m)
    for sg in sigmas:
        for d in range(s + 1):
            pref[d].add(sg & masks[d])
    return idx, pref


def typed_tuples(A, verts, s, idx, pref):
    """all injective s-tuples theta of the given vertices whose induced labelled graph is one of the types;
    yields (theta, type code)."""
    out = []

    def rec(theta, code):
        d = len(theta)
        if d == s:
            out.append((tuple(theta), code))
            return
        for v in verts:
            if v in theta:
                continue
            c = code
            Av = A[v]
            for a in range(d):
                if Av[theta[a]]:
                    c |= 1 << idx[a][d]
            if c in pref[d + 1]:
                theta.append(v)
                rec(theta, c)
                theta.pop()

    rec([], 0)
    return out


def refine(A, N):
    col = [sum(A[v]) for v in range(N)]
    while True:
        sig = [(col[v], tuple(sorted(col[w] for w in range(N) if A[v][w]))) for v in range(N)]
        order = sorted(set(sig))
        new = [order.index(x) for x in sig]
        if len(set(new)) == len(set(col)):          # no class was split: stable (colours are isomorphism-invariant ranks)
            return new
        col = new


def canon_graph(A, N, idx):
    """(isomorphism-invariant key, |Aut|) via colour refinement and brute force inside the colour classes."""
    col = refine(A, N)
    classes = {}
    for v in range(N):
        classes.setdefault(col[v], []).append(v)
    keys = sorted(classes)
    best = None
    cnt = 0
    for combo in itertools.product(*[itertools.permutations(classes[k_]) for k_ in keys]):
        o = [v for part in combo for v in part]
        c = 0
        for a in range(N):
            Aa = A[o[a]]
            ia = idx[a]
            for b in range(a + 1, N):
                if Aa[o[b]]:
                    c |= 1 << ia[b]
        if best is None or c < best:
            best, cnt = c, 1
        elif c == best:
            cnt += 1
    return (tuple(len(classes[k_]) for k_ in keys), best), cnt


def small_canon(F, m, idx, cache):
    """canonical code of a graph on m vertices given by adjacency matrix F: minimum over all m! orderings."""
    raw = 0
    for a in range(m):
        for b in range(a + 1, m):
            if F[a][b]:
                raw |= 1 << idx[a][b]
    r = cache.get(raw)
    if r is None:
        r = raw
        for o in itertools.permutations(range(m)):
            c = 0
            for a in range(m):
                Fa = F[o[a]]
                ia = idx[a]
                for b in range(a + 1, m):
                    if Fa[o[b]]:
                        c |= 1 << ia[b]
            if c < r:
                r = c
        cache[raw] = r
    return r


def adj_matrix(adj, n):
    assert isinstance(adj, (list, tuple)) and len(adj) == n
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        assert isinstance(adj[i], int) and 0 <= adj[i] < (1 << n) and not (adj[i] >> i) & 1
        for j in range(n):
            A[i][j] = (adj[i] >> j) & 1
    for i in range(n):
        for j in range(n):
            assert A[i][j] == A[j][i]
    return A


CTX = {}


def prepare(cert):
    assert cert.get('format') == 'erdos1033-k3-v1'
    N = cert['N']
    assert isinstance(N, int) and N >= 5
    c = Fraction(cert['c'][0], cert['c'][1])
    assert c > 0
    F = {}

    def flags(s, u):
        if (s, u) not in F:
            F[(s, u)] = Flags(s, u)
        return F[(s, u)]

    def load_block(blk, s, u):
        sigma, den, L = blk['sigma'], blk['den'], blk['L']
        assert isinstance(sigma, int) and 0 <= sigma < (1 << (s * (s - 1) // 2))
        assert isinstance(den, int) and not isinstance(den, bool) and den > 0
        fam = flags(s, u).family(sigma)
        check_int_matrix(L, len(fam))
        return sigma, den, fam, gram(L)

    sos = {}
    for blk in cert['sos']:
        s, u = blk['s'], blk['u']
        assert isinstance(s, int) and isinstance(u, int) and s >= 0 and u >= 1 and s + 2 * u == N
        sigma, den, fam, G = load_block(blk, s, u)
        d = sos.setdefault((s, u), {})
        assert sigma not in d
        d[sigma] = (den, fam, G)
    k3sos = {}
    for blk in cert['k3sos']:
        s, u, tri = blk['s'], blk['u'], blk['tri']
        assert isinstance(s, int) and isinstance(u, int) and s >= 3 and u >= 1 and s + 2 * u + 1 == N
        assert len(tri) == 3 and len(set(tri)) == 3 and all(isinstance(t, int) and 0 <= t < s for t in tri)
        sigma, den, fam, G = load_block(blk, s, u)
        idx_s, _ = pair_index(s)
        for a, b in itertools.combinations(tri, 2):
            assert (sigma >> idx_s[a][b]) & 1, 'tri is not a triangle of the type'
        k3sos.setdefault((s, u), {}).setdefault(sigma, (fam, []))[1].append((tuple(tri), den, G))
    k2sos = {}
    for blk in cert['k2sos']:
        s, u = blk['s'], blk['u']
        assert isinstance(s, int) and isinstance(u, int) and s >= 0 and u >= 1 and s + 2 * u == N - 2
        sigma, den, fam, G = load_block(blk, s, u)
        d = k2sos.setdefault((s, u), {})
        assert sigma not in d
        d[sigma] = (den, fam, G)
    lin = cert['k3lin']
    assert isinstance(lin['den'], int) and lin['den'] > 0
    linfam = flags(3, N - 4).family(7)
    assert len(lin['lam']) == len(linfam)
    for v in lin['lam']:
        assert isinstance(v, int) and not isinstance(v, bool) and v >= 0
    # K2 linear multipliers
    m = N - 2
    idx_m, _ = pair_index(m)
    cache = {}
    alpha = {}
    assert len(cert['k2lin']['graphs']) == len(cert['k2lin']['alpha'])
    for adj, (num, den) in zip(cert['k2lin']['graphs'], cert['k2lin']['alpha']):
        assert isinstance(num, int) and isinstance(den, int) and den > 0 and num >= 0
        key = small_canon(adj_matrix(adj, m), m, idx_m, cache)
        assert key not in alpha, 'two isomorphic graphs in the k2lin list'
        if num:
            alpha[key] = Fraction(num, den)
    CTX.update(N=N, c=c, flags=F, sos=sos, k3sos=k3sos, k2sos=k2sos, lam=lin['lam'], lamden=lin['den'], linfam=linfam,
               alpha=alpha, idx_m=idx_m, small_cache=cache,
               sos_pref={(s, u): type_prefixes(s, list(d)) for (s, u), d in sos.items()},
               k3_pref={(s, u): type_prefixes(s, list(d)) for (s, u), d in k3sos.items()},
               k2_pref={(s, u): type_prefixes(s, list(d)) for (s, u), d in k2sos.items()},
               idxN=pair_index(N)[0])


def value(adj):
    """returns (invariant key, |Aut|, number of triangles, val(H)) for one graph."""
    N, c = CTX['N'], CTX['c']
    A = adj_matrix(adj, N)
    verts = list(range(N))
    key, aut = canon_graph(A, N, CTX['idxN'])
    ntri = sum(1 for x, y, z in itertools.combinations(verts, 3) if A[x][y] and A[x][z] and A[y][z])
    val = Fraction(0)
    # ---- SOS blocks:  probability over (theta, A, B) = 1 / (perm(N,s) C(N-s,u))   (B is the complement of A)
    for (s, u), blocks in CTX['sos'].items():
        fl = CTX['flags'][(s, u)]
        idx, pref = CTX['sos_pref'][(s, u)]
        acc = {}
        for theta, sigma in typed_tuples(A, verts, s, idx, pref):
            den, fam, G = blocks[sigma]
            rest = [v for v in verts if v not in theta]
            fc = {}
            for S in itertools.combinations(rest, u):
                fc[S] = fam[fl.canon(fl.code(A, theta, S))]
            tot = 0
            for S in itertools.combinations(rest, u):
                T = tuple(v for v in rest if v not in S)
                tot += G[fc[S]][fc[T]]
            acc[den] = acc.get(den, 0) + tot
        for den, tot in acc.items():
            val += Fraction(tot, den * perm(N, s) * comb(N - s, u))
    if ntri:
        # ---- linear K3 multipliers: theta ordered triangle, w one further vertex, R the other N-4 vertices
        fl = CTX['flags'][(3, N - 4)]
        lam, linfam = CTX['lam'], CTX['linfam']
        accA = accB = 0
        for theta in itertools.permutations(verts, 3):
            if not (A[theta[0]][theta[1]] and A[theta[0]][theta[2]] and A[theta[1]][theta[2]]):
                continue
            rest = [v for v in verts if v not in theta]
            for w in rest:
                R = tuple(v for v in rest if v != w)
                lf = lam[linfam[fl.canon(fl.code(A, theta, R))]]
                if lf:
                    k = A[w][theta[0]] + A[w][theta[1]] + A[w][theta[2]]
                    accA += lf
                    accB += lf * k
        val += (c * accA - accB) / (CTX['lamden'] * perm(N, 3) * (N - 3))
        # ---- PSD K3 multipliers: theta (s labels, type containing tri), A, B disjoint u-sets, w the last vertex
        for (s, u), blocks in CTX['k3sos'].items():
            fl = CTX['flags'][(s, u)]
            idx, pref = CTX['k3_pref'][(s, u)]
            acc = {}
            for theta, sigma in typed_tuples(A, verts, s, idx, pref):
                fam, lst = blocks[sigma]
                rest = [v for v in verts if v not in theta]
                fc = {}
                for S in itertools.combinations(rest, u):
                    fc[S] = fam[fl.canon(fl.code(A, theta, S))]
                for w in rest:
                    rest2 = [v for v in rest if v != w]
                    pairs_ab = []
                    for S in itertools.combinations(rest2, u):
                        T = tuple(v for v in rest2 if v not in S)
                        pairs_ab.append((fc[S], fc[T]))
                    for tri, den, G in lst:
                        k = A[w][theta[tri[0]]] + A[w][theta[tri[1]]] + A[w][theta[tri[2]]]
                        g = 0
                        for fa, fb in pairs_ab:
                            g += G[fa][fb]
                        a = acc.setdefault(den, [0, 0])
                        a[0] += g
                        a[1] += g * k
            for den, (ga, gb) in acc.items():
                val += (c * ga - gb) / (den * perm(N, s) * (N - s) * comb(N - s - 1, u))
    # ---- K2 multipliers: unordered pair {p,q} (sign +1 for an edge, -1 for a non-edge), the other N-2 vertices
    m = N - 2
    lin_acc = Fraction(0)
    k2acc = {}
    for p, q in itertools.combinations(verts, 2):
        sign = 1 if A[p][q] else -1
        rest = [v for v in verts if v != p and v != q]
        if CTX['alpha']:
            Fm = [[A[x][y] for y in rest] for x in rest]
            a = CTX['alpha'].get(small_canon(Fm, m, CTX['idx_m'], CTX['small_cache']))
            if a is not None:
                lin_acc += sign * a
        for (s, u), blocks in CTX['k2sos'].items():
            fl = CTX['flags'][(s, u)]
            idx, pref = CTX['k2_pref'][(s, u)]
            for theta, sigma in typed_tuples(A, rest, s, idx, pref):
                den, fam, G = blocks[sigma]
                rest2 = [v for v in rest if v not in theta]
                fc = {}
                for S in itertools.combinations(rest2, u):
                    fc[S] = fam[fl.canon(fl.code(A, theta, S))]
                tot = 0
                for S in itertools.combinations(rest2, u):
                    T = tuple(v for v in rest2 if v not in S)
                    tot += G[fc[S]][fc[T]]
                kk = (den, s, u)
                k2acc[kk] = k2acc.get(kk, 0) + sign * tot
    val += lin_acc / comb(N, 2)
    for (den, s, u), tot in k2acc.items():
        val += Fraction(tot, den * comb(N, 2) * perm(m, s) * comb(m - s, u))
    return key, aut, ntri, val


def main(path, nproc=1):
    cert = json.load(open(path))
    prepare(cert)
    N, c = CTX['N'], CTX['c']
    graphs = [tuple(a) for a in cert['graphs']]
    print('verify_k3: N = %d, c = %s, %d graphs; blocks: %d sos, %d k3sos, %d k2sos; %d K3-flag multipliers, %d K2 multipliers'
          % (N, c, len(graphs), len(cert['sos']), len(cert['k3sos']), len(cert['k2sos']),
             sum(1 for v in cert['k3lin']['lam'] if v), len(CTX['alpha'])), flush=True)
    if nproc > 1:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(nproc) as pool:
            res = pool.map(value, graphs, chunksize=16)
    else:
        res = [value(a) for a in graphs]
    keys = [r[0] for r in res]
    assert len(set(keys)) == len(keys), 'two isomorphic graphs in the list'
    total = 0
    for r in res:
        assert factorial(N) % r[1] == 0
        total += factorial(N) // r[1]
    assert total == 2 ** comb(N, 2), 'graph list is not complete'
    print('graph list: %d pairwise non-isomorphic graphs whose orbit sizes add up to 2^%d: complete' % (len(graphs), comb(N, 2)))
    eps = None
    worst_free = None
    nzero = 0
    for (key, aut, ntri, val) in res:
        if ntri == 0:
            assert val <= 0, 'a triangle-free graph has positive value'
            nzero += (val == 0)
            worst_free = val if worst_free is None or val > worst_free else worst_free
        else:
            e = -val * comb(N, 3) / ntri
            eps = e if eps is None or e < eps else eps
    assert eps is not None and eps > 0, 'eps is not positive'
    print('triangle-free graphs: all values <= 0 (%d of them exactly 0)' % nzero)
    print('eps = min over graphs with a triangle of -val(H)/t(H) = %s' % eps)
    print('    ~ %s' % format(eps.numerator / eps.denominator, '.6e'))
    print('CERTIFIED (Theorem 1 of PROOF.md): every graph on n vertices with 4e >= n^2 and at least one triangle has a')
    print('   triangle with degree sum > c n,  c = %s = %s;   hence h(n) > c n for all n >= 3.' % (c, format(c.numerator / c.denominator, '.8f')))
    return eps


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1)
