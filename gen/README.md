# Certificates and generators

Nothing in this directory is used by the Lean proofs; the Lean data files (`Erdos1033Lower/Cert7*.lean`,
`Sym7.lean`, `Enum7.lean`, `Check7*.lean`, `Cert6.lean`, `Cert5.lean`) are generated from here.

| file | what it is |
|---|---|
| `cert_k3_N7_c4574_3125.json` | 7-vertex certificate, constant `4574/3125` (format `erdos1033-k3-v1`) |
| `cert_k3_N6_c99_68.json` | 6-vertex certificate, constant `99/68` (same format) |
| `cert_k3_N5_c143.json` | 5-vertex certificate, constant `143/100` (same format) |
| `verify_k3.py` | exact checker for that format (standard library only; from `k3/` of ukniusanqian-alt/erdos1033-bounds) |
| `model7.py`, `model6.py`, `model5.py` | the labelled integer weights `W21`, `W15`, `W10` used in Lean, evaluated in Python |
| `gen_cert7.py`, `gen_cert6.py`, `gen_cert5.py` | write the Lean data files |
| `clean_cert.py` | drops zero columns and zero blocks from a certificate |

```sh
python3 -I gen/verify_k3.py gen/cert_k3_N7_c4574_3125.json   # exact check, prints the margin eps
python3 -I gen/verify_k3.py gen/cert_k3_N6_c99_68.json
python3 -I gen/verify_k3.py gen/cert_k3_N5_c143.json
python3 gen/model7.py                                     # labelled model; same eps as verify_k3.py
python3 gen/model6.py
python3 gen/model5.py
python3 gen/gen_cert7.py                                  # regenerate Cert7*, Sym7, Enum7, Check7*
python3 gen/gen_cert6.py Erdos1033Lower/Cert6.lean        # regenerate the Lean data
python3 gen/gen_cert5.py Erdos1033Lower/Cert5.lean
```

All commands are run from the root of the repository. `gen_cert7.py` also accepts the arguments
`data`, `sym` and `check` to write only a part of the files.

The certificates were found with the semidefinite programming solver CSDP and rounded to integers
(fixed point with 36 bits for seven vertices, 26 bits for six, 14 bits for five). The format and
the meaning of every field are described in Sections 2 and 6 of `k3/PROOF.md` of
ukniusanqian-alt/erdos1033-bounds.

The 7-vertex certificate has the same constant `4574/3125` as `k3/certs/cert_k3_N7_c146368.json`
of ukniusanqian-alt/erdos1033-bounds, but it is a different file, recomputed for the Lean check:
the same semidefinite program with one sum-of-squares multiplier of the degree-sum hypothesis for
each 4-vertex type (not one for each choice of the triangle inside the type), rounded to 36-bit
integers and keeping fewer factor columns. It has 35 + 4 + 5 blocks with 515 factor columns and
margin `eps ≈ 3.56·10⁻¹⁰` (the file of erdos1033-bounds: 39 + 8 + 5 blocks, 1460 columns, 60-bit
integers, `eps ≈ 5.67·10⁻¹⁰`).

How the labelled weight relates to the certificate (`D` is the least common multiple of the
denominators, `val_c` as in `k3/PROOF.md`):

- seven vertices: for a labelled graph `H` with `T` triangles, the sum of `W21` over the 5040
  relabellings equals `5040 · D · val_c(H) + 144 · T`. The inequality checked in Lean, "this sum
  is `≤ 0`", is therefore `val_c(H) ≤ −(1/D) · t(H)` with the triangle density `t(H) = T / 35`.
  `W21` does not change when the vertices 5 and 6 are exchanged, so Lean evaluates the sum over
  the 2520 relabellings `p` with `p(5) < p(6)`, which is half of it. `model7.py` also computes the
  tables of natural numbers and the offsets that the kernel uses, and the 1044 graphs with the
  smallest code in their isomorphism class.
- six vertices: the sum of `W15` over the 720 relabellings equals `720 · D · val_c(H) + 36 · T`,
  and the inequality checked in Lean is `val_c(H) ≤ −(1/D) · t(H)` with `t(H) = T / 20`.
