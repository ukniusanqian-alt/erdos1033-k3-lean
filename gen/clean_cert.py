#!/usr/bin/env python3
"""Tidy a certificate of format erdos1033-k3-v1: drop all-zero columns of the factors L and drop blocks whose
factor is zero.  The matrices L L^T are unchanged, so the certificate is the same; verify_k3.py must still accept it.

Usage: python3 clean_cert.py IN.json OUT.json
"""
import json
import sys

cert = json.load(open(sys.argv[1]))
for fam in ('sos', 'k3sos', 'k2sos'):
    kept = []
    for blk in cert[fam]:
        L = blk['L']
        cols = [j for j in range(len(L[0])) if any(row[j] for row in L)]
        if not cols:
            continue
        blk['L'] = [[row[j] for j in cols] for row in L]
        kept.append(blk)
    cert[fam] = kept
json.dump(cert, open(sys.argv[2], 'w'), separators=(',', ':'))
print('wrote', sys.argv[2], {fam: len(cert[fam]) for fam in ('sos', 'k3sos', 'k2sos')})
