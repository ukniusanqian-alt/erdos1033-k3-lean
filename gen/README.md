# Certificates and generators

Nothing in this directory is used by the Lean proofs; the Lean data files
`Erdos1033Lower/Cert6.lean` and `Erdos1033Lower/Cert5.lean` are generated from here.

| file | what it is |
|---|---|
| `cert_k3_N6_c99_68.json` | 6-vertex certificate, constant `99/68` (format `erdos1033-k3-v1`) |
| `cert_k3_N5_c143.json` | 5-vertex certificate, constant `143/100` (same format) |
| `verify_k3.py` | exact checker for that format (standard library only; from `k3/` of ukniusanqian-alt/erdos1033-bounds) |
| `model6.py`, `model5.py` | the labelled integer weights `W15`, `W10` used in Lean, evaluated in Python |
| `gen_cert6.py`, `gen_cert5.py` | write the Lean data files |
| `clean_cert.py` | drops zero columns and zero blocks from a certificate |

```sh
python3 -I gen/verify_k3.py gen/cert_k3_N6_c99_68.json    # exact check, prints the margin eps
python3 -I gen/verify_k3.py gen/cert_k3_N5_c143.json
python3 gen/model6.py                                     # labelled model; same eps as verify_k3.py
python3 gen/model5.py
python3 gen/gen_cert6.py Erdos1033Lower/Cert6.lean        # regenerate the Lean data
python3 gen/gen_cert5.py Erdos1033Lower/Cert5.lean
```

The certificates were found with the semidefinite programming solver CSDP and rounded to integers
(fixed point with 26 bits for six vertices, 14 bits for five). The format and the meaning of every
field are described in Sections 2 and 6 of `k3/PROOF.md` of ukniusanqian-alt/erdos1033-bounds.

How the labelled weight relates to the certificate (six vertices; `D` is the least common multiple
of the denominators, `val_c` as in `k3/PROOF.md`): for a labelled graph `H` with `T` triangles,
the sum of `W15` over the 720 relabellings equals `720 · D · val_c(H) + 36 · T`. The inequality
checked in Lean, "this sum is `≤ 0`", is therefore `val_c(H) ≤ −(1/D) · t(H)` with the triangle
density `t(H) = T / 20`.
