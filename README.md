# Composite-Modulus Divisibility of Half-Order Even-Power Additive Permanents (OEIS A278847)

[![Palomar Mechanical Preflight](https://github.com/lflowers01/oeis-a278847/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/oeis-a278847/actions/workflows/palomar-preflight.yml)

## At a glance

For each integer n ≥ 0, sequence [OEIS A278847](https://oeis.org/A278847) defines a(n) as the permanent of the n × n matrix whose (i, j)-entry is i² + j² for 1 ≤ i, j ≤ n (with a(0) = 1). In August 2021, Zhi-Wei Sun proved that a(n) ≡ (−1)^(n−1) · 2 · n! (mod 2n + 1) whenever 2n + 1 is prime and conjectured that 2n + 1 divides a(n) whenever 2n + 1 is composite (Conjecture 1). Unlike (2n) × (2n) integer additive matrices, whose permanents are divisible by every odd composite 2n + 1 via universal factorial divisibility, half-order n × n matrices fail universal factorial divisibility at every semiprime 2n + 1 = 3p (prime p ≥ 5) and fail composite divisibility for odd powers at n = 4. This repository proves and formalizes in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) Sun's composite-modulus conjecture, the all-n primality criterion (2n + 1) ∣ a(n) ↔ ¬ Prime(2n + 1), and the generalization (2n + 1) ∣ per [i^(2r) + d·j^(2r)]_{1 ≤ i, j ≤ n} for all integers r ≥ 1, d ∈ ℤ, and composite 2n + 1.

## Results and scope of evidence

### Checked by `leanprover/comparator` ([Challenge.lean](Challenge.lean) → `Solution.lean`)

1. `OeisA278847.conjecture_1` — For every n : ℕ with 1 < 2n + 1 and ¬ Nat.Prime (2n + 1), (2n + 1 : ℤ) ∣ a n.
2. `OeisA278847.dvd_iff_not_prime` — For every n : ℕ, (2n + 1 : ℤ) ∣ a n ↔ ¬ Nat.Prime (2n + 1).
3. `OeisA278847.evenPowMatrix_permanent_dvd_of_composite` — For every r : ℕ with 1 ≤ r, every d : ℤ, and every n : ℕ with 1 < 2n + 1 and ¬ Nat.Prime (2n + 1), (2n + 1 : ℤ) ∣ (evenPowMatrix r d n).permanent.

### Proved in Lean as internal helper declarations (not selected by [comparator.json](comparator.json))

- `permanent_add_eq_sum_coeff` (`Solution/AdditivePermanent.lean`) — Commutative-ring additive permanent expansion per [x_i + y_j] = ∑_{k=0}^n k!(n − k)! e_k(x) e_{n−k}(y) (known lemma due to Marcus 2021, Jovovic 2026, and Ma–Zhang 2026).
- `evenPowGenPolyMod_eq` (`Solution/HalfBlockPoly.lean`) — Half-interval reflection and Frobenius polynomial identity ∏_{j=1}^n (1 + j^(2r) X) = (1 − (−X)^(L·p^(a−1)))^(q·(g/2)) in (ZMod p)[X] when 2n + 1 = q·p^a.
- `prime_residue_from_poly`, `composite_modulus_dvd_sum`, and `dvd_iff_not_prime_from_poly` (`Solution/CompositeDivisibility.lean`) — Polynomial-parameterized Case A, Case B, prime-residue, and coprime-recombination engines.
- `prime_residue` (`Solution.lean`) — Sun's known prime congruence a(n) ≡ (−1)^(n−1) · 2 · n! (mod 2n + 1) for prime 2n + 1, proved alongside the three comparator-selected theorems by instantiating the shared `prime_residue_from_poly` engine that also discharges the prime direction of `dvd_iff_not_prime`.
- `linear_sum_permanent_not_dvd_nine`, `zero_pow_permanent_not_dvd_nine`, `sq_modulus_not_dvd_four`, and `semiprime_3p_middle_factorial_coprime` (`Solution/Sharpness.lean`) — Kernel-checked n = 4 counterexamples for odd exponent 1 (12052 ≡ 1 mod 9), zero exponent r = 0 (384 ≡ 6 mod 9), and squared modulus 81 (620964 ≡ 18 mod 81), together with gcd(k!(n − k)!, p) = 1 for every prime p ≥ 5 and (p + 1)/2 ≤ k ≤ p − 1 at n = (3p − 1)/2.

### Companion computational verification

- [verify/verify_oeis_a278847.py](verify/verify_oeis_a278847.py) ([verify/expected_output.json](verify/expected_output.json)) — Standalone Python integer check confirming 192 definitional-isomorphism instances, OEIS A278847 terms a(0)..a(10) and Table 1 residues mod (2n + 1), n = 0..100 biconditional and prime-residue instances, 1,404 composite (r, d, n) triples, squared-modulus residues for n ∈ {4, 7, 10, 12, 13}, and 155 semiprime factorial-coprimality pairs.

## Prior work

- **Vaclav Kotesovec (2016) and Zhi-Wei Sun (2021):** Kotesovec authored [OEIS A278847](https://oeis.org/A278847) in November 2016. On August 19, 2021, Sun recorded his prime-modulus congruence (`arXiv:2108.07723v7`, Theorem 1.2(ii), eq. (1.9), and Corollary 1.1, eq. (1.12)) and posed Conjecture 1 (composite-modulus divisibility) and Conjecture 2 (a prime-modulus reciprocal derangement congruence).
- **Adam W. Marcus (2021) and Vladeta Jovovic (2026):** Marcus (`arXiv:2108.02528v1`, Lemma 4) established the rank-two permanent expansion in elementary symmetric polynomials; Jovovic recorded the specialization to x_i = y_i = i² in OEIS A278847 (`FORMULA`, October 25, 2026).
- **Haobo Ma and Wenlin Zhang (November 2026):** In [`doi:10.5281/zenodo.24484829`](https://doi.org/10.5281/zenodo.24484829) (concept [`doi:10.5281/zenodo.24484828`](https://doi.org/10.5281/zenodo.24484828), v1 November 17, 2026; v2 November 23, 2026, with full-order Lean 4 module [`SunA346934CompositeModulus.lean`](https://github.com/the-omega-institute/trureturing/blob/6c33e63a4d7fbd29c43f710a372cd82348708f12/D5/S3/Combinatorics/Permanental/SunA346934CompositeModulus.lean)), Ma and Zhang proved that q divides every (q − 1) × (q − 1) integer additive permanent for composite q ≠ 4 via q ∣ r!(q − 1 − r)!, gave an alternative proof of Sun's prime congruence for A278847 (Corollary 8), and explicitly noted in Section 5 (p. 6) that A278847 Conjecture 1 at half-order (q − 1)/2 is not covered.
- **Conjecture 2 exclusion:** Sun's separate reciprocal derangement congruence (`OEIS A278847` Conjecture 2 / `arXiv:2108.07723v7` Conjecture 4.4(ii)) was proved in a September 29, 2026 Principia Math note (`MathDB 351647`, building on Guo, Li, Tao, and Wei, `doi:10.1080/03081087.2023.2172380`) and is not claimed here.
- **Search scope:** Public, indexed, and searched sources as of December 12, 2026 show no prior solution of OEIS A278847 Conjecture 1; private, unindexed, or in-review work cannot be ruled out.

## Reproduce

```bash
lake exe cache get
lake build Challenge Solution
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
python verify/verify_oeis_a278847.py
```

## Repository layout

| Path | Contents |
|---|---|
| [Challenge.lean](Challenge.lean) | Self-frozen definitions and target declarations (`OeisA278847`) |
| `Solution.lean`, `Solution/` | Complete Lean `v4.36.0` proofs (`0` `sorry`, standard axioms only) |
| [comparator.json](comparator.json) | `leanprover/comparator` configuration |
| `formalization.yaml` | Palomar metadata record (schema `v0.4`) |
| [verify/verify_oeis_a278847.py](verify/verify_oeis_a278847.py) | Standalone exact-integer verification script and [expected_output.json](verify/expected_output.json) |
| [paper/oeis-a278847.tex](paper/oeis-a278847.tex) | Companion `amsart` manuscript and [oeis-a278847.md](paper/oeis-a278847.md) twin |
| [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) | Citation metadata and Apache-2.0 license |

## Attribution and AI disclosure

Author: Lucas Daniel Flowers (Purdue University). Google Antigravity (`gemini-4-carbon`, Google DeepMind) assisted with candidate triage, mathematical derivations, Lean 4 formalization, manuscript drafting, and isolated read-only pre-submission editorial checks (same model family), and OpenAI Codex CLI (`gpt-6.2-sol`, OpenAI) performed read-only prior-art and proof-bottleneck checks under the author's direction. AI systems are not listed as authors, and the human author takes responsibility for the repository contents.

## License

Apache-2.0 ([LICENSE](LICENSE)).
