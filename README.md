# Lean 4 Proof of Zhi-Wei Sun's Composite-Modulus Conjecture for OEIS A278847

[![Palomar Mechanical Preflight](https://github.com/lflowers01/oeis-a278847/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/oeis-a278847/actions/workflows/palomar-preflight.yml) [![Palomar registered](https://img.shields.io/badge/Palomar-registered%20%C2%B7%20PALOMAR--2026--12--15--000049-2ea44f)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000049) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25248546.svg)](https://doi.org/10.5281/zenodo.25248546)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code)  
**Paper (PDF):** [`paper/oeis-a278847.pdf`](paper/oeis-a278847.pdf) ([LaTeX source](paper/oeis-a278847.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean`  

---

## At a Glance (Plain-English Summary)

- **Background & status:** Sequence [OEIS A278847](https://oeis.org/A278847) (created by Vaclav Kotesovec on November 29, 2016) records the permanent `a(n)` of the `n × n` grid whose `(i, j)`-entry is `i² + j²` for `1 ≤ i, j ≤ n` (with `a(0) = 1`), formed by choosing one entry from each row and column and summing all `n!` products. In an August 19, 2021 comment on OEIS A278847, Zhi-Wei Sun reported a remainder formula modulo `2n + 1` when `2n + 1` is prime (proved at half-order in [`arXiv:2108.07723v7`](https://arxiv.org/abs/2108.07723v7), June 6, 2022, Corollary 1.1, eq. (1.12)) and posed Conjecture 1: whenever `2n + 1` is composite, `2n + 1` divides `a(n)`. In November 2026, Haobo Ma and Wenlin Zhang ([`doi:10.5281/zenodo.24484829`](https://doi.org/10.5281/zenodo.24484829)) proved composite divisibility for full-order `(2n) × (2n)` integer additive matrices via uniform factorial divisibility while noting in Section 5 (p. 6) that Sun's half-order `n × n` conjecture is not covered (and OEIS A278847 revision 47, timestamped October 26, 2026, still lists Conjecture 1 as open; beyond the cited comparisons below, coverage across unindexed, private, or concurrent work is undetermined).
- **Contribution of this repository:** **Lucas Daniel Flowers** and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind) prove and formalize three theorems in **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`): (1) **Sun's Conjecture 1** (`conjecture_1`): whenever `2n + 1` is composite, `2n + 1` divides `a(n)`; (2) **All-n primality criterion** (`dvd_iff_not_prime`): for every integer `n ≥ 0`, `2n + 1` divides `a(n)` if and only if `2n + 1` is not prime (combining the composite proof with Sun's known prime remainder formula and `1 ∣ a(0)`); and (3) **Two-parameter even-power generalization** (`evenPowMatrix_permanent_dvd_of_composite`): for every positive even exponent `2r` (`r ≥ 1`), every integer weight `d ∈ ℤ`, and every composite `2n + 1`, `2n + 1` divides the permanent of the `n × n` matrix with entries `i^(2r) + d·j^(2r)`.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects the three target declarations (`OeisA278847.conjecture_1`, `OeisA278847.dvd_iff_not_prime`, and `OeisA278847.evenPowMatrix_permanent_dvd_of_composite`) from [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) for [`leanprover/comparator`](https://github.com/leanprover/comparator), using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Unselected supporting Lean declarations in [`Solution.lean`](Solution.lean) and `Solution/` also kernel-check Sun's `d = 1` prime congruence (`prime_residue`), the `n = 4` boundary counterexamples (odd exponent `1` with `d = 1` giving `12,052`, zero exponent `r = 0` with `d = 1` giving `384`, and squared modulus `81` not dividing `a(4) = 620,964`), and the `2n + 1 = 3p` middle-factorial coprimality obstruction (`semiprime_3p_middle_factorial_coprime`). Independently, [`verify/verify_oeis_a278847.py`](verify/verify_oeis_a278847.py) runs finite exact-integer checks across `n ≤ 100` and `1,404` composite `(r, d, n)` triples, and [`paper/oeis-a278847.pdf`](paper/oeis-a278847.pdf) presents the human-readable proofs, tables, prior-art comparisons, and further research directions.

---

## Mathematical Statement and Scope of Evidence

For each integer `n ≥ 0`, let `M_n = [i² + j²]_{1 ≤ i, j ≤ n}` denote the `n × n` integer matrix whose `(i, j)`-entry is `i² + j²`, and define sequence [OEIS A278847](https://oeis.org/A278847) as its permanent:

> `a(n) := per [i² + j²]_{1 ≤ i, j ≤ n} = ∑_{σ ∈ S_n} ∏_{i=1}^n (i² + σ(i)²)`  (with `a(0) = 1`).

**Conjecture 1** of Zhi-Wei Sun ([OEIS A278847](https://oeis.org/A278847), comment dated August 19, 2021) asserts that whenever `2n + 1` is composite (`1 < 2n + 1` and `¬ Prime(2n + 1)`):

> `a(n) ≡ 0 (mod 2n + 1)`,  equivalently  `(2n + 1) ∣ a(n)`.

More generally, for every integer `r ≥ 1` and every integer weight `d ∈ ℤ`, let `M^(r,d)(n) = [i^(2r) + d·j^(2r)]_{1 ≤ i, j ≤ n}` (`evenPowMatrix r d n` in [`Challenge.lean`](Challenge.lean), indexed over zero-based `Fin n` via `(i.1 + 1)^(2r) + d · (j.1 + 1)^(2r)` with ring convention `0⁰ = 1` at `d = 0`). We prove that `(2n + 1) ∣ per M^(r,d)(n)` whenever `2n + 1` is composite, and that `(2n + 1) ∣ a(n) ↔ ¬ Prime(2n + 1)` for all integers `n ≥ 0`.

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. `OeisA278847.conjecture_1`: For every `n : ℕ` with `1 < 2n + 1` and `¬ Nat.Prime (2n + 1)`, `(2n + 1 : ℤ) ∣ a n`.
2. `OeisA278847.dvd_iff_not_prime`: For every `n : ℕ`, `(2n + 1 : ℤ) ∣ a n ↔ ¬ Nat.Prime (2n + 1)`.
3. `OeisA278847.evenPowMatrix_permanent_dvd_of_composite`: For every `r : ℕ` with `1 ≤ r`, every `d : ℤ`, and every `n : ℕ` with `1 < 2n + 1` and `¬ Nat.Prime (2n + 1)`, `(2n + 1 : ℤ) ∣ (evenPowMatrix r d n).permanent`.

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected:** `evenPowMatrix` and `permanent_add_eq_sum_coeff` ([`Solution/AdditivePermanent.lean`](Solution/AdditivePermanent.lean), imported by [`Solution.lean`](Solution.lean)): Defines `evenPowMatrix` and proves the commutative-ring additive permanent expansion `per [x_i + y_j] = ∑_{k=0}^n k!(n − k)! e_k(x) e_{n−k}(y)` (stated over commutative rings in Ma–Zhang 2026, Lemma 1; antecedents in Marcus 2021, Lemma 4 for real `[1 + u_i v_j]`, Sun `arXiv:2108.07723v7` proof of Theorem 1.2(ii), eq. (1.9), p. 11 for the weighted half-order square-sum subset-image expansion with factorial weights, and Jovovic 2026 for the OEIS A278847 `FORMULA` entry).
- **Lean, not selected:** `evenPowGenPolyMod_eq` and `evenPowGenPolyMod_prime_r1` ([`Solution/HalfBlockPoly.lean`](Solution/HalfBlockPoly.lean), imported by [`Solution.lean`](Solution.lean)): For any odd prime `p`, integers `r, a, q ≥ 1` with `q` odd, `2n + 1 = q·p^a`, `g = gcd(2r, p − 1)`, and `L = (p − 1)/g`, factors `∏_{j=1}^n (1 + j^(2r) X)` modulo `p` in `(ZMod p)[X]` as `(1 − (−X)^(L·p^(a−1)))^(q·(g/2))`; for prime `2n + 1 = p` and `r = 1`, the square-coefficient congruences modulo `p` match Sun 2022, Lemma 2.2, eq. (2.5), and Ma–Zhang 2026, Corollary 8.
- **Lean, not selected:** `composite_modulus_dvd_sum`, `r_one_q3_vacuous`, `prime_residue_from_poly`, `prime_not_dvd_sum_from_poly`, and `dvd_iff_not_prime_from_poly` ([`Solution/CompositeDivisibility.lean`](Solution/CompositeDivisibility.lean), imported by [`Solution.lean`](Solution.lean)): Polynomial-parameterized Case A, Case B, coprime prime-power recombination, and prime-modulus Wilson-congruence engines; in `dvd_iff_not_prime_from_poly`, the `n = 0` case uses divisibility by `1` and `Nat.not_prime_one`, the composite branch calls `composite_modulus_dvd_sum` directly at `r = 1, d = 1` with `r_one_q3_vacuous`, and the prime branch calls `prime_not_dvd_sum_from_poly`, which in turn calls `prime_residue_from_poly`.
- **Lean, not selected:** `prime_residue` ([`Solution.lean`](Solution.lean)): Separately proved unselected `d = 1` modulo-`p` companion establishing Sun's known prime congruence `a(n) ≡ (−1)^(n−1) · 2 · n! (mod 2n + 1)` for prime `2n + 1` (Sun `arXiv:2108.07723v7`, Corollary 1.1, eq. (1.12), which more generally covers `p ∤ d`, with a modulo-`p²` refinement for `p > 3` in Theorem 1.2(ii), eq. (1.9); alternative proof in Ma–Zhang 2026, Corollary 8).
- **Lean, not selected:** `a`, `a_initial_terms`, `linear_sum_permanent_not_dvd_nine`, `zero_pow_permanent_not_dvd_nine`, `sq_modulus_not_dvd_four`, and `semiprime_3p_middle_factorial_coprime` ([`Solution/Sharpness.lean`](Solution/Sharpness.lean)): Supplies `OeisA278847.a` used by the selected theorems and separately proves unselected companions: exact values `a(0)..a(5)` including `a 4 = 620964` (`a_initial_terms`), `n = 4` counterexamples for odd exponent `1` with weight `d = 1` (`12052`, `¬ (9 ∣ 12052)`) and zero exponent `r = 0` with weight `d = 1` (`384`, `¬ (9 ∣ 384)`), failed squared-modulus strengthening `¬ (81 ∣ a 4)` (`sq_modulus_not_dvd_four`; `a 4 = 620964` comes from `a_initial_terms` and `620964 ≡ 18 mod 81` is computed in Python), and the obstruction `gcd(k!(n − k)!, p) = 1` to uniform termwise factorial divisibility for prime `p ≥ 5` and `(p + 1)/2 ≤ k ≤ p − 1` at `n = (3p − 1)/2`.
- **Computational:** [`verify/verify_oeis_a278847.py`](verify/verify_oeis_a278847.py) ([`verify/expected_output.json`](verify/expected_output.json)): Standalone Python exact-integer check (using explicit runtime checks active even under `python -O`) confirming `192` finite permanent-evaluation agreement checks across `(n, r, d)`, comparison against a hard-coded fixture of `a(0)..a(10)` copied from OEIS A278847 revision 47 (`2026-10-26T06:48:15-04:00`; offline fixture check, distinct from fetching or authenticating the live OEIS entry), Table 1 residues mod `(2n + 1)`, `101` biconditional checks and `45` prime-congruence checks across `n = 0..100`, `1,404` composite `(r, d, n)` triples, squared-modulus residues for `n ∈ {4, 7, 10, 12, 13}`, and `155` semiprime factorial-coprimality pairs.

---

## Prior Work and Provenance

- **Vaclav Kotesovec (2016) and Zhi-Wei Sun (2021–2022):** Kotesovec created [OEIS A278847](https://oeis.org/A278847) on November 29, 2016. In a comment dated August 19, 2021 on OEIS A278847, Sun reported his prime-modulus congruence and posed Conjecture 1 (composite-modulus divisibility) and Conjecture 2 (a prime-modulus reciprocal derangement congruence). Sun's preprint [`arXiv:2108.07723v7`](https://arxiv.org/abs/2108.07723v7) (June 6, 2022; cited specifically because v1 of August 17, 2021 printed a different matrix order in the statement while proving the half-order case) proves the prime square-coefficient congruences (Lemma 2.2, eq. (2.5)), expands `per [j² + d·k²]_{1 ≤ j,k ≤ (p−1)/2}` by subset-image grouping with factorial weights `k!((p − 1)/2 − k)!` and intermediate square-symmetric coefficient products to establish the modulo-`p²` congruence for `p > 3` (Theorem 1.2(ii), eq. (1.9), proof on p. 11), and deduces the modulo-`p` congruence for `p ∤ d` (Corollary 1.1, eq. (1.12)). The OEIS JSON endpoint `https://oeis.org/search?q=id:A278847&fmt=json` retrieved on December 12, 2026 records `revision = 47`, `time = 2026-10-26T06:48:15-04:00` (`2,425` bytes, SHA-256 `6ab057d70ad7b168324e4f56b07a494d9d1c93e0d61fb2028fbeb9b5b7d2f38a`); because OEIS URLs resolve to an editable database without public immutable per-revision URLs, the entry is cited as the attributed source of the conjecture statement and no priority assertion is inferred from it.
- **Adam W. Marcus (2021) and Vladeta Jovovic (2026):** Marcus ([`arXiv:2108.02528v1`](https://arxiv.org/abs/2108.02528v1), August 5, 2021, Lemma 4) proved the elementary-symmetric-polynomial permanent expansion for real matrices with entries `1 + u_i v_j` and supplied a subset-image counting antecedent; Jovovic recorded the `x_i = y_i = i²` formula in OEIS A278847 (`FORMULA`, October 25, 2026).
- **Haobo Ma and Wenlin Zhang (November 2026):** In [`doi:10.5281/zenodo.24484829`](https://doi.org/10.5281/zenodo.24484829) (concept [`doi:10.5281/zenodo.24484828`](https://doi.org/10.5281/zenodo.24484828), v1 November 17, 2026; v2 November 23, 2026; pinned v2 TeX mirror at [`mathesis-papers` commit `1ba68514aa06e085e3f0f716032e7506b424150d`](https://github.com/mathesis-papers/10.5281-zenodo.24484828-alternative-proofs-for-sun-s-difference-permanent-conjectures-and-kunisky/blob/1ba68514aa06e085e3f0f716032e7506b424150d/versions/v2/manuscript/note.tex)), Ma and Zhang stated the general commutative-ring additive permanent formula (Lemma 1), proved the universal order-`(q − 1)` composite divisibility classification and its converse for composite `q ≠ 4` via `q ∣ r!(q − 1 − r)!` (Theorem 2 and Corollary 4), gave the intermediate-vanishing, endpoint, and Wilson-theorem proof of Sun's prime congruence for A278847 (Corollary 8), and noted in Section 5 (p. 6) that A278847 Conjecture 1 at half-order `(q − 1)/2` is not covered because its dimension differs from Corollary 4. Their pinned Lean 4 file [`SunA346934CompositeModulus.lean`](https://github.com/the-omega-institute/trureturing/blob/becbb1dba03707a7b7a5de903db7cb31c686b45f/D5/S3/Combinatorics/Permanental/SunA346934CompositeModulus.lean) (commit `becbb1dba03707a7b7a5de903db7cb31c686b45f`) proves odd-composite divisibility `(2n + 1) ∣ per [i − j]_{1 ≤ i, j ≤ 2n}` for full-order OEIS A346934 Conjecture 1.
- **Conjecture 2 exclusion:** Sun's separate reciprocal derangement congruence (`OEIS A278847` Conjecture 2 / `arXiv:2108.07723v7` Conjecture 4.4(ii)) was proved in a September 29, 2026 Principia Math note (`MathDB 351647`, building on Guo, Li, Tao, and Wei, `doi:10.1080/03081087.2023.2172380`) and is not claimed here.
- **Scope of contribution and novelty boundary:** The claimed contribution of this package is the composite half-order proof (`conjecture_1`), its two-parameter `(r, d)` even-power extension (`evenPowMatrix_permanent_dvd_of_composite`), the resulting all-`n` primality criterion (`dvd_iff_not_prime`), and the half-order boundary/obstruction companions. Beyond the cited comparisons above, novelty across unindexed, private, or concurrent work is undetermined, and no priority claim is made.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Self-frozen definitions and target declarations (`OeisA278847`, `3` intentional `sorry` placeholders) |
| [`Solution.lean`](Solution.lean) | Top-level `sorry`-free, `native_decide`-free Lean 4 proofs of all three Challenge theorems |
| [`Solution/AdditivePermanent.lean`](Solution/AdditivePermanent.lean) | Commutative-ring additive permanent expansion (`permanent_add_eq_sum_coeff`) and `evenPowMatrix` |
| [`Solution/HalfBlockPoly.lean`](Solution/HalfBlockPoly.lean) | Half-block reflection and Frobenius factorization in `(ZMod p)[X]` (`evenPowGenPolyMod_eq`) |
| [`Solution/CompositeDivisibility.lean`](Solution/CompositeDivisibility.lean) | Polynomial-parameterized Case A, Case B, prime-residue, and coprime recombination engines |
| [`Solution/Sharpness.lean`](Solution/Sharpness.lean) | Definition of `OeisA278847.a`, `n = 4` boundary counterexamples, and `3p` factorial obstruction |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`verify/verify_oeis_a278847.py`](verify/verify_oeis_a278847.py) | Standalone exact-integer verification script and [`verify/expected_output.json`](verify/expected_output.json) |
| [`paper/oeis-a278847.pdf`](paper/oeis-a278847.pdf) | Compiled `amsart` mathematical paper |
| [`paper/oeis-a278847.tex`](paper/oeis-a278847.tex) | LaTeX source for `oeis-a278847.pdf` |
| [`paper/oeis-a278847.md`](paper/oeis-a278847.md) | Markdown companion summary of the mathematical paper |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`.zenodo.json`](.zenodo.json) | Zenodo archival metadata |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |

---

## Building and Verifying Locally

```bash
lake exe cache get
lake build Challenge Solution
lake env leanchecker -v Challenge
lake env leanchecker --fresh Solution
python verify/verify_oeis_a278847.py
```

All three proved theorems in [`Solution.lean`](Solution.lean) depend exclusively on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

This formalization and companion paper were produced jointly by **Lucas Daniel Flowers** (Purdue University, `lflowers01`; human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code), which carried out candidate triage, mathematical derivations, Lean 4 formalization, manuscript drafting, and isolated read-only same-family checks under the author's direction, with **OpenAI Codex CLI** (`gpt-6.2-sol`, OpenAI) performing cross-family read-only prior-art, proof-bottleneck, and pre-submission AI editorial reviews. In compliance with Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list the responsible human author while `automation` and `review` document the automated systems' roles.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
