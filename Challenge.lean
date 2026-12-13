/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Challenge: Zhi-Wei Sun's Composite-Modulus Permanent Conjecture (OEIS A278847)

*Primary source of conjecture statement:* Zhi-Wei Sun, comment dated Aug 19, 2021 in
[OEIS A278847](https://oeis.org/A278847) (sequence authored by Vaclav Kotesovec,
Nov 29, 2016; live editable database, JSON snapshot `https://oeis.org/search?q=id:A278847&fmt=json`
retrieved `2026-12-12` at `revision = 47`, `time = 2026-10-26T06:48:15-04:00`, `2,425` bytes,
SHA-256 `6ab057d70ad7b168324e4f56b07a494d9d1c93e0d61fb2028fbeb9b5b7d2f38a`; OEIS provides
no public immutable per-revision URL).

For `n : ℕ`, let `a(n) = per [i^2 + j^2]_{1 ≤ i, j ≤ n}` (with `a(0) = 1` for the `0 × 0`
matrix). In his Aug 19, 2021 OEIS comment, Sun reported `a(n) ≡ (-1)^(n - 1) * 2 * n! (mod 2n + 1)`
whenever `2n + 1` is prime (proved at half-order `(p - 1)/2` in `arXiv:2108.07723v7`, Jun 6,
2022, Theorem 1.2(ii), eq. (1.9), and Corollary 1.1, eq. (1.12)) and conjectured:

* **Conjecture 1 (`conjecture_1`):** If `2n + 1` is composite, then `a(n) ≡ 0 (mod 2n + 1)`.

This challenge module also states the all-`n` primality biconditional
(`dvd_iff_not_prime`) and the two-parameter generalization to arbitrary positive even
exponents `2r` and integer weights `d` (`evenPowMatrix_permanent_dvd_of_composite`).
-/

@[expose] public section

namespace OeisA278847

/-- The `n × n` generalized even-power additive matrix with `(i, j)`-entry
`(i + 1)^(2r) + d * (j + 1)^(2r)` (`Fin n` models `{1, ..., n}` via `i ↦ i.1 + 1`). -/
def evenPowMatrix (r : ℕ) (d : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((i.1 + 1 : ℤ) ^ (2 * r)) + d * ((j.1 + 1 : ℤ) ^ (2 * r))

/-- OEIS A278847: `a(n)` is the permanent of `[i^2 + j^2]_{1 ≤ i, j ≤ n}`. -/
def a (n : ℕ) : ℤ :=
  (evenPowMatrix 1 1 n).permanent

/-- Zhi-Wei Sun's Conjecture 1, posed in an OEIS A278847 comment dated Aug 19, 2021:
If `2n + 1` is composite (`1 < 2n + 1` and `¬ Nat.Prime (2n + 1)`), then
`(2n + 1)` divides `a(n)`. -/
theorem conjecture_1 (n : ℕ) (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1)) :
    (2 * n + 1 : ℤ) ∣ a n := sorry

/-- Primality biconditional for OEIS A278847 across all `n ≥ 0`:
`(2n + 1)` divides `a(n)` if and only if `2n + 1` is not prime. -/
theorem dvd_iff_not_prime (n : ℕ) :
    (2 * n + 1 : ℤ) ∣ a n ↔ ¬ Nat.Prime (2 * n + 1) := sorry

/-- Two-parameter even-power half-modulus permanent divisibility:
For every `r ≥ 1`, every `d : ℤ`, and every composite `2n + 1`,
`(2n + 1)` divides `per [i^(2r) + d * j^(2r)]_{1 ≤ i, j ≤ n}`. -/
theorem evenPowMatrix_permanent_dvd_of_composite
    (r : ℕ) (hr : 1 ≤ r) (d : ℤ) (n : ℕ)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1)) :
    (2 * n + 1 : ℤ) ∣ (evenPowMatrix r d n).permanent := sorry

end OeisA278847
