# Erdős Problem 1033: a lower bound of 4574/3125 for every n, and h(3682) = 5390

Lean 4 / Mathlib proofs for a problem of Bollobás and Erdős
([Erdős Problem #1033](https://www.erdosproblems.com/1033)): a lower bound for every `n`, an upper
bound from an explicit graph, and one exact value.

For `n ≥ 3` let `h(n)` be the largest number such that every graph on `n` vertices with more than
`n²/4` edges contains a triangle whose vertex degrees sum to at least `h(n)`. (For `n ≤ 2` no graph
has more than `n²/4` edges, so `h(n)` is not defined.) Fan (J. Graph Theory 12 (1988), 249–263)
proved `h(n) ≥ (21/16) n`. The known upper bound is about `1.46388 n` (see
[erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds)).

The statements of `Challenge.lean` are registered with Palomar as
[PALOMAR-2026-12-11-000012](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000012).
Version 1 holds the `99/68` statements, version 2 adds the `4574/3125` statements (commit
`89f15b5`), and version 3, registered on 14 December 2026 from commit `342e35c`, adds the upper
bound and the exact value.

## Lower bound

For every `n`, every graph on `n` vertices with more than `n²/4` edges contains a triangle whose
vertex degrees sum to more than `(4574/3125) n` (`4574/3125 = 1.46368`). For `n ≥ 3` this says
`h(n) > (4574/3125) n`.

```lean
theorem Erdos1033.erdos_1033.variants.lower_4574_3125 (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v

theorem Erdos1033.erdos_1033.variants.lower_4574_3125_of_triangle (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 ≤ 4 * G.edgeFinset.card) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 4574 * n < 3125 * ∑ v ∈ t, G.degree v
```

The first statement has the shape of `erdos_1033.variants.fan` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1033.lean).
There is no hypothesis on `n`.

The library also contains independent proofs of the same two statements with smaller constants:
`99/68 = 1.45588…` from a 6-vertex certificate (`Erdos1033.erdos_1033.variants.lower_99_68`,
`…lower_99_68_of_triangle`, also stated in `Challenge.lean`) and `143/100` from a 5-vertex
certificate (`Erdos1033Lower.lower_143_100`, `Erdos1033Lower.lower_143_100_of_triangle`).

## Upper bound and an exact value

For every `k ≥ 1` there is a graph on `n = 3682 k` vertices with more than `n²/4` edges in which
every triangle has degree sum at most `5390 k`, so `h(3682 k) ≤ 5390 k`
(`5390/3682 = 385/263 = 1.4638783…`). For `k = 1` the lower bound gives a triangle of degree sum
more than `(4574/3125) · 3682 = 5389.26…`, hence at least `5390`. Therefore `h(3682) = 5390`:

```lean
theorem Erdos1033.erdos_1033.variants.upper_385_263 (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (3682 * k)), (3682 * k) ^ 2 < 4 * G.edgeFinset.card ∧
      ∀ t, G.IsNClique 3 t → ∑ v ∈ t, G.degree v ≤ 5390 * k

theorem Erdos1033.erdos_1033.variants.exact_3682 :
    IsGreatest {h : ℕ | ∀ (G : SimpleGraph (Fin 3682)) [DecidableRel G.Adj],
      3682 ^ 2 < 4 * G.edgeFinset.card → ∃ t, G.IsNClique 3 t ∧ h ≤ ∑ v ∈ t, G.degree v} 5390
```

The first statement is stated with classical decidability (`open scoped Classical in`).

The graph is a blow-up of the butterfly graph (two triangles `abc` and `ade` sharing the vertex
`a`). This construction was found on the erdosproblems.com forum (June–July 2026) and optimised in
W. CvB, [*Optimized density argument for Erdős 1033*](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf)
(2026), with real densities and random bipartite subgraphs; the optimum of this shape is
`1.4638772…`. `Erdos1033Lower/Upper.lean` uses integer part sizes and circulant bipartite graphs:
parts `a, b, c, d, e` of sizes `1572 k, 910 k, 262 k, 469 k, 469 k`; all edges between `a–b`,
`b–c`, `a–d`, `a–e`; a circulant rule joins every vertex of `a` to `114 k` of the `262 k` vertices
of `c`, and every vertex of `d` to `142 k` of the `469 k` vertices of `e`. The degrees are
`1962 k, 1834 k, 1594 k, 1714 k, 1714 k` and the number of edges is `3389282 k²`
(`4|E| − n² = 4k²`). A triangle has one vertex in each of `a, b, c` or one in each of `a, d, e`;
in both cases its degree sum is `5390 k`.

The file is taken from `constructions/Erdos1033Better.lean` of
[erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds); the exact value
`h(3682) = 5390` is the corollary in Section 7 of `k3/PROOF.md` there. An earlier Lean proof with
smaller parameters (`n = 668 k`, ratio `978/668`) is registered as
[PALOMAR-2026-11-03-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-03-000006).

The exact value holds because the two bounds differ by less than `1` at `n = 3682`. It does not
determine the optimal constant: `inf h(n)/n` over `n ≥ 3` is only known to lie between `1.46368`
(this repository; `1.463875` outside Lean) and `1.4638773`.

## Proof of the lower bound

The argument is Theorem 1 of `k3/PROOF.md` in
[ukniusanqian-alt/erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds),
specialised to a 7-vertex certificate. The constant `4574/3125` is the constant of the 7-vertex
certificate of that repository; neither the argument nor the constant is new here. What is new is
the proof checked by the Lean kernel, valid for every `n`, and the certificate file it uses, which
was recomputed with smaller integers (see "Certificates and generators").

1. **Certificate** (`Erdos1033Lower/Cert7.lean`; data in `Cert7Base`, `Cert7S5a`, `Cert7S5b`,
   `Cert7S3a`–`Cert7S3d`, `Cert7K`, generated from `gen/cert_k3_N7_c4574_3125.json`). A weight
   `W21` on labelled 7-vertex graphs, a function of the 21 adjacency bits, built from: three kinds
   of sums of squares (with five, three and one labelled vertices); multiples of
   `4574/3125 − (number of neighbours of a test vertex in a triangle)` by a non-negative table and
   by a sum of squares of flags rooted at the triangle and one more vertex; multiples of the sign
   `±1` of a pair of vertices (edge or non-edge) by a non-negative table and by two kinds of sums
   of squares; and `+1` for a triangle on the first three vertices. All numbers are integers (the
   certificate multiplied by its common denominator `D`).
2. **Tables** (`Erdos1033Lower/Fast7.lean` and the data files). For the kernel, every quadratic
   form of the certificate is also given as a table of natural numbers (its value plus a fixed
   offset), written as a tree indexed by adjacency bits. Each table is checked against the integer
   factor of its form by kernel evaluation, which gives `(F21o a : ℤ) = W21 a + OFF` for the
   weight `F21o` read off the tables (`F21o_cast`). The positivity argument of step 4 uses the
   factors, not the tables.
3. **Certificate check** (`Sym7.lean`, `Enum7.lean`, `Check7P01.lean`–`Check7P16.lean`,
   `Check7.lean`). For every labelled graph on 7 vertices, the sum of `W21` over the relabellings
   is `≤ 0`. `W21` does not change when the last two vertices are exchanged, so the sum over the
   5040 relabellings is twice the sum over the 2520 relabellings `p` with `p 5 < p 6` (`halfSum`),
   and `halfSum` is invariant under every relabelling of the graph (`halfSum_perm`). Kernel
   evaluation (`decide +kernel`; no `native_decide`) checks `halfSum ≤ 0` on the tables for 1044
   labelled graphs: in each isomorphism class, the graph with the smallest code (the 21 bits read
   as a binary number). For the other labelled graphs the inequality follows by induction on the
   code, because each of them has a relabelling with a smaller code: either some transposition of
   two of the first `k` vertices lowers the code of the graph on the first `k` vertices (tests
   `c3`, …, `c7`), or the graph is one of 2114 graphs that pass all tests, and then a relabelling
   with a smaller code is supplied as data and checked by the kernel. The graphs on six vertices
   that pass `c3`, …, `c6` are a list of 276 graphs (`topChk_eq`, checked by the kernel); the 64
   extensions of each are handled by one theorem (`pre0`, …, `pre275`).
4. **Exact transfer** (`Erdos1033Lower/Transfer7.lean`). Let `G` be a graph on `m` vertices in
   which every triangle has degree sum at most `(4574/3125) m` and which has at least `m²/4`
   edges. Sum `W21` of the pulled-back graph over all maps from a 7-element set to the vertex set,
   injective or not. By step 3 the sum is `≤ 0`. The sums of squares contribute `≥ 0`; the
   degree-sum terms contribute `≥ 0` by the hypothesis on triangles; the edge terms contribute
   `≥ 0` by the hypothesis on edges; the triangle term contributes `m⁴` times the number of
   ordered triangles. Hence `G` has no triangle. Every identity is exact, so there is no error
   term and no threshold on `m`.
5. **Conclusion** (`Erdos1033Lower/Main.lean`). A graph with at least `n²/4` edges and a triangle
   therefore has a triangle of degree sum more than `(4574/3125) n`; a graph with more than `n²/4`
   edges has a triangle by Mantel's theorem (`Erdos1033Lower/Basic.lean`).

6. **Upper bound and exact value** (`Erdos1033Lower/Upper.lean`, `Erdos1033Lower/Exact.lean`). The
   degrees of the blow-up are computed by counting in the circulant rules; the number of edges
   follows from the degree sum; a triangle meets three parts that are pairwise adjacent in the
   butterfly graph, which bounds its degree sum (`Butterfly.triangle_sum_le`). The graph is moved
   to `Fin (3682 k)` by a bijection (`upper_385_263`). `exact_3682` combines `upper_385_263` for
   `k = 1` with `lower_4574_3125` for `n = 3682`.

`Cert6.lean`, `Check6.lean` and `Transfer6.lean` do the same with a 6-vertex certificate and the
constant `99/68`, without tables: the kernel evaluates the integer weight for 325 labelled graphs
and the 720 relabellings. `Cert5.lean`, `Check5.lean` and `Transfer5.lean` do the same with a
5-vertex certificate and the constant `143/100`; there the kernel check runs over all 1024
labelled graphs and the 120 relabellings.

## Check it

```sh
lake exe cache get
lake build
lake env lean check/Axioms.lean
```

Lean 4.35.0, Mathlib v4.35.0. The last command prints
`[propext, Classical.choice, Quot.sound]` for the eight theorems (its output is recorded in
`check/axioms.txt`). There is no `sorry` outside `Challenge.lean`, which states the six theorems
of the namespace `Erdos1033.erdos_1033.variants` with Mathlib imports only. Once Mathlib is
available, building the files of this repository takes about two minutes on eight threads (eight
to nine minutes of processor time). No module takes more than half a minute: the 7-vertex check is
split over 16 modules of 11 to 19 seconds each, and the heaviest modules are `Check6` and `Sym7`
(20 to 23 seconds each).

## Certificates and generators

- `gen/cert_k3_N7_c4574_3125.json`, `gen/cert_k3_N6_c99_68.json`, `gen/cert_k3_N5_c143.json`: the
  certificates (format `erdos1033-k3-v1`, described in `k3/PROOF.md` of erdos1033-bounds). All
  entries are integers.
- The 7-vertex certificate has the same constant as `k3/certs/cert_k3_N7_c146368.json` of
  erdos1033-bounds but is a different file: it was recomputed for this formalization from the same
  semidefinite program, with one sum-of-squares multiplier of the degree-sum hypothesis for each
  4-vertex type (not one for each choice of the triangle inside the type), and rounded to 36-bit
  integers. It has 44 blocks with 515 factor columns and margin about `3.56·10⁻¹⁰`; the file of
  erdos1033-bounds has 52 blocks with 1460 factor columns, 60-bit integers and margin about
  `5.67·10⁻¹⁰`. The 6-vertex and 5-vertex certificates are not in erdos1033-bounds either.
- `python3 -I gen/verify_k3.py gen/cert_k3_N7_c4574_3125.json`: exact check of a certificate
  outside Lean (standard library only; the same checker as in erdos1033-bounds).
- `python3 gen/model7.py`, `python3 gen/model6.py`, `python3 gen/model5.py`: the labelled integer
  models used in Lean, evaluated outside Lean and compared with the margin computed by
  `verify_k3.py`.
- `python3 gen/gen_cert7.py`: regenerates the Lean files `Cert7*.lean`, `Sym7.lean`, `Enum7.lean`
  and `Check7*.lean` (run it from the root of the repository).
  `python3 gen/gen_cert6.py Erdos1033Lower/Cert6.lean`,
  `python3 gen/gen_cert5.py Erdos1033Lower/Cert5.lean`: regenerate the other data files.
- `python3 gen/clean_cert.py IN.json OUT.json`: removes zero columns from a certificate.

No proof depends on Python.

## Provenance and limits

The certificates, the argument and the Lean proof were produced by an AI system (Claude Fable 5.2,
Anthropic, in Claude Code), operated by the GitHub user `ukniusanqian-alt`. No human mathematician
has checked the argument; it is checked by Lean. The optimal constant is open. The construction of
the upper bound is not ours (see "Credit and related work"); the integer parameters and the
circulant rules are.

## Credit and related work

- The formulation of the certificate is due to L. Eriksson,
  [erdos-1033-triangle-degree-sum](https://github.com/lluiseriksson/erdos-1033-triangle-degree-sum)
  (2 December 2026): the hypothesis on the number of edges is used inside the certificate, the
  degree-sum hypothesis is multiplied by sums of squares of triangle-rooted flags, and the
  conclusion is a statement about the triangle density. His repository reports `(117/80) n` for
  very large `n` from a 7-vertex certificate, `(2911/2000) n` from a 6-vertex certificate, and
  `(663/500) n` for `n ≥ 4.2·10⁷` with a Lean proof.
- The butterfly blow-up of the upper bound: erdosproblems.com
  [forum thread](https://www.erdosproblems.com/forum/thread/1033) (June–July 2026) and W. CvB,
  [*Optimized density argument for Erdős 1033*](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf)
  (2026). `Upper.lean` uses that construction with integer parameters.
- R. Arun, [erdos-1033-triangle-degree](https://github.com/rohanarun/erdos-1033-triangle-degree)
  (4 December 2026): `1.447 n` asymptotically from a 6-vertex certificate checked outside Lean; its
  Lean file contains a 5-vertex certificate table with constant `143/100`.
- [ukniusanqian-alt/erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds):
  the paper proof formalized here (`k3/PROOF.md`), its own 7-vertex certificate with the constant
  `4574/3125`, and certificates on 8 vertices with larger constants (up to `1.463875`), checked by
  exact-arithmetic programs and not formalized. Also the source of `Upper.lean`
  (`constructions/Erdos1033Better.lean`) and of the corollary `h(3682) = 5390`.
- [ukniusanqian-alt/erdos1033-lower-lean](https://github.com/ukniusanqian-alt/erdos1033-lower-lean):
  an earlier Lean proof of `(7/5) n` for `n ≥ 2000`.
- G. Fan, *Degree sum for a triangle in a graph*, J. Graph Theory 12 (1988), 249–263:
  `h(n) ≥ (21/16) n`.

We have not verified the certificates of Eriksson and Arun.

## License

Apache-2.0.
