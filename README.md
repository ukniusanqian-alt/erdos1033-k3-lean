# Erdős Problem 1033: a lower bound of 99/68 for every n

Lean 4 / Mathlib proof of a lower bound for a problem of Bollobás and Erdős
([Erdős Problem #1033](https://www.erdosproblems.com/1033)).

Let `h(n)` be the largest number such that every graph on `n` vertices with more than `n²/4` edges
contains a triangle whose vertex degrees sum to at least `h(n)`. Fan (J. Graph Theory 12 (1988),
249–263) proved `h(n) ≥ (21/16) n`. The known upper bound is about `1.46388 n` (see
[erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds)).

This repository proves `h(n) > (99/68) n` for every `n` (`99/68 = 1.45588…`):

```lean
theorem Erdos1033.erdos_1033.variants.lower_99_68 (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v

theorem Erdos1033.erdos_1033.variants.lower_99_68_of_triangle (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 ≤ 4 * G.edgeFinset.card) (hK : ¬G.CliqueFree 3) :
    ∃ t, G.IsNClique 3 t ∧ 99 * n < 68 * ∑ v ∈ t, G.degree v
```

The first statement has the shape of `erdos_1033.variants.fan` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1033.lean).
There is no hypothesis on `n`.

The library also contains an independent proof of the same two statements with the constant
`143/100`, from a 5-vertex certificate (`Erdos1033Lower.lower_143_100`,
`Erdos1033Lower.lower_143_100_of_triangle`); its kernel check is lighter.

## Proof

The argument is Theorem 1 of `k3/PROOF.md` in
[ukniusanqian-alt/erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds),
specialised to a 6-vertex certificate.

1. **Certificate** (`Erdos1033Lower/Cert6.lean`, generated from `gen/cert_k3_N6_c99_68.json`). A
   weight `W` on labelled 6-vertex graphs, built from: three kinds of sums of squares; multiples
   of `99/68 − (number of neighbours of a test vertex in a triangle)` by a non-negative table and
   by a sum of squares of flags rooted at the triangle; multiples of the sign `±1` of a pair of
   vertices (edge or non-edge) by a non-negative table and by a sum of squares; and `+1` for a
   triangle on the first three vertices.
2. **Certificate check** (`Erdos1033Lower/Check6.lean`). For every labelled graph on 6 vertices,
   the sum of `W` over the 720 relabellings is `≤ 0`. Kernel evaluation (`decide +kernel`; no
   `native_decide`) checks this for the 325 labelled graphs whose code does not decrease when two
   consecutive vertices are exchanged. For the other labelled graphs it follows by induction on
   the code: exchanging two consecutive vertices lowers the code and does not change the sum over
   all relabellings (the list of 720 relabellings contains every permutation exactly once).
3. **Exact transfer** (`Erdos1033Lower/Transfer6.lean`). Let `G` be a graph on `m` vertices in
   which every triangle has degree sum at most `(99/68) m` and which has at least `m²/4` edges.
   Sum `W` of the pulled-back graph over all maps from a 6-element set to the vertex set,
   injective or not. By step 2 the sum is `≤ 0`. The sums of squares contribute `≥ 0`; the
   degree-sum terms contribute `≥ 0` by the hypothesis on triangles; the edge terms contribute
   `≥ 0` by the hypothesis on edges; the triangle term contributes `m³` times the number of
   ordered triangles. Hence `G` has no triangle. Every identity is exact, so there is no error
   term and no threshold on `m`.
4. **Conclusion** (`Erdos1033Lower/Main.lean`). A graph with at least `n²/4` edges and a triangle
   therefore has a triangle of degree sum more than `(99/68) n`; a graph with more than `n²/4`
   edges has a triangle by Mantel's theorem (`Erdos1033Lower/Basic.lean`).

`Cert5.lean`, `Check5.lean` and `Transfer5.lean` do the same with a 5-vertex certificate and the
constant `143/100`; there the kernel check runs over all 1024 labelled graphs and the 120
relabellings.

## Check it

```sh
lake exe cache get
lake build
lake env lean check/Axioms.lean
```

Lean 4.35.0, Mathlib v4.35.0. The last command prints
`[propext, Classical.choice, Quot.sound]` for the four theorems (its output is recorded in
`check/axioms.txt`). There is no `sorry` outside `Challenge.lean`, which states the two theorems
above with Mathlib imports only. Building the files of this repository takes about one minute once
Mathlib is available; the two kernel checks take about 20 and 10 seconds.

## Certificates and generators

- `gen/cert_k3_N6_c99_68.json`, `gen/cert_k3_N5_c143.json`: the certificates (format
  `erdos1033-k3-v1`, described in `k3/PROOF.md` of erdos1033-bounds). All entries are integers.
- `python3 -I gen/verify_k3.py gen/cert_k3_N6_c99_68.json`: exact check of a certificate outside
  Lean (standard library only; the same checker as in erdos1033-bounds).
- `python3 gen/model6.py`, `python3 gen/model5.py`: the labelled integer models used in Lean,
  evaluated outside Lean and compared with the margin computed by `verify_k3.py`.
- `python3 gen/gen_cert6.py Erdos1033Lower/Cert6.lean`,
  `python3 gen/gen_cert5.py Erdos1033Lower/Cert5.lean`: regenerate the Lean data files.
- `python3 gen/clean_cert.py IN.json OUT.json`: removes zero columns from a certificate.

No proof depends on Python.

## Provenance and limits

The certificates, the argument and the Lean proof were produced by an AI system (Claude Fable 5.2,
Anthropic, in Claude Code), operated by the GitHub user `ukniusanqian-alt`. No human mathematician
has checked the argument; it is checked by Lean. The optimal constant is open.

## Credit and related work

- The formulation of the certificate is due to L. Eriksson,
  [erdos-1033-triangle-degree-sum](https://github.com/lluiseriksson/erdos-1033-triangle-degree-sum)
  (2 December 2026): the hypothesis on the number of edges is used inside the certificate, the
  degree-sum hypothesis is multiplied by sums of squares of triangle-rooted flags, and the
  conclusion is a statement about the triangle density. His repository reports `(117/80) n` for
  very large `n` from a 7-vertex certificate, `(2911/2000) n` from a 6-vertex certificate, and
  `(663/500) n` for `n ≥ 4.2·10⁷` with a Lean proof.
- R. Arun, [erdos-1033-triangle-degree](https://github.com/rohanarun/erdos-1033-triangle-degree)
  (4 December 2026): `1.447 n` asymptotically from a 6-vertex certificate checked outside Lean; its
  Lean file contains a 5-vertex certificate table with constant `143/100`.
- [ukniusanqian-alt/erdos1033-bounds](https://github.com/ukniusanqian-alt/erdos1033-bounds):
  the paper proof formalized here (`k3/PROOF.md`), and certificates on 7 and 8 vertices with larger
  constants, checked by exact-arithmetic programs and not formalized.
- [ukniusanqian-alt/erdos1033-lower-lean](https://github.com/ukniusanqian-alt/erdos1033-lower-lean):
  an earlier Lean proof of `(7/5) n` for `n ≥ 2000`.
- G. Fan, *Degree sum for a triangle in a graph*, J. Graph Theory 12 (1988), 249–263:
  `h(n) ≥ (21/16) n`.

We have not verified the certificates of Eriksson and Arun.

## License

Apache-2.0.
