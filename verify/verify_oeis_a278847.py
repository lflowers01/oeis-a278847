#!/usr/bin/env python3
"""Standalone exact-integer reproducibility checker for OeisA278847.

Recomputes:
1. Exact agreement between permutation permanent and additive symmetric-polynomial expansion
   for n = 0..7, r = 0..3, d in {-2, -1, 0, 1, 2, 3}, and OEIS A278847 terms a(0)..a(10).
2. Biconditional (2n + 1) | a(n) <-> not Prime(2n + 1) and Sun's prime congruence for n = 0..100.
3. Composite divisibility (2n + 1) | per[i^(2r) + d * j^(2r)]_{1<=i,j<=n} across composite
   2n + 1 <= 105, r = 1..6, and d in {-3, -2, -1, 0, 1, 2, 3, 5, 9}.
4. Boundary counterexamples at n = 4 (odd exponent 1 -> 12052, r = 0 -> 384, modulus 81 -> 620964),
   Table 1 modular residues a(0)..a(6) mod (2n + 1), squared-modulus residues a(n) mod (2n + 1)^2
   for n in {4, 7, 10, 12, 13}, and half-order factorial coprimality at 2n + 1 = 3p for 5 <= p <= 47.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

OEIS_A278847_0_10 = [
    1,
    2,
    41,
    3176,
    620964,
    246796680,
    174252885732,
    199381727959680,
    345875291854507584,
    864860593764292790400,
    2996169331694350840741440,
]


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    f = 3
    while f * f <= m:
        if m % f == 0:
            return False
        f += 2
    return True


def perm_bruteforce(r: int, d: int, n: int) -> int:
    if n == 0:
        return 1
    return sum(
        math.prod(((i + 1) ** (2 * r)) + d * ((sigma[i] + 1) ** (2 * r)) for i in range(n))
        for sigma in itertools.permutations(range(n))
    )


def esymm_even_powers(r: int, n: int) -> list[int]:
    coeffs = [1] + [0] * n
    for j in range(1, n + 1):
        val = j ** (2 * r)
        for k in range(n, 0, -1):
            coeffs[k] += val * coeffs[k - 1]
    return coeffs


def perm_additive_expansion(r: int, d: int, n: int) -> int:
    e = esymm_even_powers(r, n)
    return sum(
        (d ** (n - k)) * math.factorial(k) * math.factorial(n - k) * e[k] * e[n - k]
        for k in range(n + 1)
    )


def run_checks() -> dict:
    iso_checks = 0
    for n in range(8):
        for r in range(4):
            for d in (-2, -1, 0, 1, 2, 3):
                assert perm_bruteforce(r, d, n) == perm_additive_expansion(r, d, n)
                iso_checks += 1

    computed_0_10 = [perm_additive_expansion(1, 1, n) for n in range(11)]
    assert computed_0_10 == OEIS_A278847_0_10
    table_1_residues = [computed_0_10[n] % (2 * n + 1) for n in range(7)]
    assert table_1_residues == [0, 2, 1, 5, 0, 9, 3]

    for n in range(101):
        m = 2 * n + 1
        val = perm_additive_expansion(1, 1, n)
        pr = is_prime(m)
        assert (val % m == 0) == (not pr)
        if pr:
            rhs = (((-1) ** (n - 1)) * 2 * math.factorial(n)) % m
            assert val % m == rhs

    comp_triples = 0
    for n in range(4, 53):
        m = 2 * n + 1
        if is_prime(m):
            continue
        for r in range(1, 7):
            for d in (-3, -2, -1, 0, 1, 2, 3, 5, 9):
                assert perm_additive_expansion(r, d, n) % m == 0
                comp_triples += 1

    linear_n4 = sum(
        math.prod((i + 1) + (sigma[i] + 1) for i in range(4))
        for sigma in itertools.permutations(range(4))
    )
    r0_n4 = perm_bruteforce(0, 1, 4)
    a4 = perm_additive_expansion(1, 1, 4)
    assert linear_n4 == 12052 and linear_n4 % 9 == 1
    assert r0_n4 == 384 and r0_n4 % 9 == 6
    assert a4 == 620964 and a4 % 81 == 18
    sq_modulus_residues = {
        str(n): perm_additive_expansion(1, 1, n) % ((2 * n + 1) ** 2)
        for n in (4, 7, 10, 12, 13)
    }
    assert sq_modulus_residues == {"4": 18, "7": 30, "10": 252, "12": 250, "13": 0}

    semiprime_pairs = 0
    for p in range(5, 48, 2):
        if not is_prime(p):
            continue
        n = (3 * p - 1) // 2
        for k in range((p + 1) // 2, p):
            assert math.gcd(math.factorial(k) * math.factorial(n - k), p) == 1
            semiprime_pairs += 1

    return {
        "pass": True,
        "definitional_isomorphism_checks": iso_checks,
        "oeis_a278847_0_10_match": True,
        "table_1_residues_0_6": table_1_residues,
        "biconditional_and_prime_residue_0_100": 101,
        "composite_even_power_triples_checked": comp_triples,
        "boundary_counterexamples": {
            "linear_sum_n4": linear_n4,
            "linear_sum_n4_mod_9": linear_n4 % 9,
            "r0_d1_n4": r0_n4,
            "r0_d1_n4_mod_9": r0_n4 % 9,
            "a4": a4,
            "a4_mod_81": a4 % 81,
            "sq_modulus_residues": sq_modulus_residues,
        },
        "semiprime_3p_coprime_factorial_pairs": semiprime_pairs,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Independent exact verifier for OeisA278847.")
    ap.add_argument("--out", type=Path, default=None, help="Optional relative output JSON path.")
    args = ap.parse_args()
    report = run_checks()
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
