#!/usr/bin/env python3
"""Standalone exact-integer reproducibility checker for OeisA278847.

Recomputes:
1. Finite permanent-evaluation agreement between permutation enumeration and the additive
   symmetric-polynomial expansion across all 192 triples (n, r, d) with n = 0..7, r = 0..3,
   and d in {-2, -1, 0, 1, 2, 3}, plus comparison against a hard-coded fixture of OEIS
   A278847 terms a(0)..a(10) copied from revision 47 (2026-10-26T06:48:15-04:00; offline
   fixture check, distinct from fetching or authenticating the live OEIS entry).
2. All 101 biconditional instances (2n + 1) | a(n) <-> not Prime(2n + 1) and all 45 prime
   congruence instances a(n) == (-1)^(n - 1) * 2 * n! (mod 2n + 1) across n = 0..100.
3. Composite divisibility (2n + 1) | per[i^(2r) + d * j^(2r)]_{1<=i,j<=n} across 1,404
   composite triples with 2n + 1 <= 105, r = 1..6, and d in {-3, -2, -1, 0, 1, 2, 3, 5, 9}.
4. Boundary counterexamples at n = 4 (odd exponent 1, d = 1 -> 12052; r = 0, d = 1 -> 384;
   modulus 81 -> 620964 == 18 mod 81), Table 1 residues a(0)..a(6) mod (2n + 1), squared-modulus
   residues a(n) mod (2n + 1)^2 for n in {4, 7, 10, 12, 13}, and 155 semiprime factorial
   coprimality pairs at 2n + 1 = 3p for 5 <= p <= 47.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

# Hard-coded fixture of a(0)..a(10) copied from OEIS A278847 revision 47 (2026-10-26T06:48:15-04:00).
OEIS_A27847_REV47_NOTE = "offline_fixture_from_oeis_a278847_rev47"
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


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"Verification check failed: {message}")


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
    agreement_checks = 0
    for n in range(8):
        for r in range(4):
            for d in (-2, -1, 0, 1, 2, 3):
                lhs = perm_bruteforce(r, d, n)
                rhs = perm_additive_expansion(r, d, n)
                require(lhs == rhs, f"permanent mismatch at (r={r}, d={d}, n={n}): {lhs} != {rhs}")
                agreement_checks += 1

    computed_0_10 = [perm_additive_expansion(1, 1, n) for n in range(11)]
    require(computed_0_10 == OEIS_A278847_0_10, "OEIS A278847 a(0)..a(10) mismatch")
    table_1_residues = [computed_0_10[n] % (2 * n + 1) for n in range(7)]
    require(table_1_residues == [0, 2, 1, 5, 0, 9, 3], "Table 1 residue mismatch")

    biconditional_checks = 0
    prime_congruence_checks = 0
    for n in range(101):
        m = 2 * n + 1
        val = perm_additive_expansion(1, 1, n)
        pr = is_prime(m)
        require((val % m == 0) == (not pr), f"biconditional failed at n={n}")
        biconditional_checks += 1
        if pr:
            rhs = (((-1) ** (n - 1)) * 2 * math.factorial(n)) % m
            require(val % m == rhs, f"prime congruence failed at n={n}")
            prime_congruence_checks += 1

    comp_triples = 0
    for n in range(4, 53):
        m = 2 * n + 1
        if is_prime(m):
            continue
        for r in range(1, 7):
            for d in (-3, -2, -1, 0, 1, 2, 3, 5, 9):
                require(
                    perm_additive_expansion(r, d, n) % m == 0,
                    f"composite divisibility failed at (r={r}, d={d}, n={n})",
                )
                comp_triples += 1

    linear_n4 = sum(
        math.prod((i + 1) + (sigma[i] + 1) for i in range(4))
        for sigma in itertools.permutations(range(4))
    )
    linear_d0_n4 = perm_bruteforce(0, 0, 4) * (math.factorial(4))
    r0_n4 = perm_bruteforce(0, 1, 4)
    a4 = perm_additive_expansion(1, 1, 4)
    require(linear_n4 == 12052 and linear_n4 % 9 == 1, "linear d=1 n=4 counterexample mismatch")
    require(linear_d0_n4 == 576 and linear_d0_n4 % 9 == 0, "linear d=0 n=4 check mismatch")
    require(r0_n4 == 384 and r0_n4 % 9 == 6, "r=0 d=1 n=4 counterexample mismatch")
    require(a4 == 620964 and a4 % 81 == 18, "a(4) mod 81 mismatch")
    sq_modulus_residues = {
        str(n): perm_additive_expansion(1, 1, n) % ((2 * n + 1) ** 2)
        for n in (4, 7, 10, 12, 13)
    }
    require(
        sq_modulus_residues == {"4": 18, "7": 30, "10": 252, "12": 250, "13": 0},
        "squared-modulus residues mismatch",
    )

    semiprime_pairs = 0
    for p in range(5, 48, 2):
        if not is_prime(p):
            continue
        n = (3 * p - 1) // 2
        for k in range((p + 1) // 2, p):
            require(
                math.gcd(math.factorial(k) * math.factorial(n - k), p) == 1,
                f"semiprime coprimality failed at (p={p}, k={k})",
            )
            semiprime_pairs += 1

    return {
        "pass": True,
        "finite_permanent_agreement_checks": agreement_checks,
        "oeis_a278847_rev47_fixture_0_10_match": True,
        "table_1_residues_0_6": table_1_residues,
        "biconditional_checks_0_100": biconditional_checks,
        "prime_congruence_checks_0_100": prime_congruence_checks,
        "composite_even_power_triples_checked": comp_triples,
        "boundary_counterexamples": {
            "linear_sum_d1_n4": linear_n4,
            "linear_sum_d1_n4_mod_9": linear_n4 % 9,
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
