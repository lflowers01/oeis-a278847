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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Composite-Modulus Divisibility, CRT Assembly, and Prime Biconditional (`OeisA278847`)

This standalone arithmetic module proves the decoupled polynomial-to-permanent divisibility
engine for OEIS A278847 (`conjecture_1`, `dvd_iff_not_prime`, and
`evenPowMatrix_permanent_dvd_of_composite`):

1. `pow_div_dvd_factorial`: elementary prime-power factorial bound `p ^ (k / p) ∣ k!`.
2. `prime_pow_dvd_summand_core`: for composite `2n + 1`, any prime `p ∣ 2n + 1` with
   `a = (2n + 1).factorization p` and `L = (p - 1) / gcd(2r, p - 1)`, and any
   `P : Polynomial ℤ` satisfying the endpoint conditions `P.coeff 0 = 1` and
   `P.coeff n = (n!)^(2r)`, the coefficient-support condition `(p : ℤ) ∣ P.coeff k`
   whenever `L * p^(a - 1) ∤ k`, and (when `a = 1`, `(2n + 1) / p = 3`, and `L = 1`)
   middle-range divisibility `(p : ℤ) ∣ P.coeff k` for `(p + 1)/2 ≤ k ≤ p - 1`, `p ^ a`
   divides every core summand `k! * (n - k)! * P.coeff k * P.coeff (n - k)`.
3. `composite_modulus_dvd_summand`, `composite_modulus_dvd_sum`, and
   `composite_modulus_dvd_sum_pow_k`: coprime prime-power recombination lifting those
   same hypotheses on `P` across all prime divisors `p ∣ 2n + 1` to divisibility by
   `2n + 1` of each core summand and of
   `∑_{k=0}^n d^(n - k) * (k! * (n - k)! * P.coeff k * P.coeff (n - k))`.
4. `prime_residue_from_poly` and `dvd_iff_not_prime_from_poly`: when `p = 2n + 1` is
   prime, `P.coeff 0 = 1`, `P.coeff n = (n!)^2`, and `p ∣ P.coeff k` for `1 ≤ k ≤ n - 1`,
   the `d = 1` sum satisfies `S ≡ (-1)^(n - 1) * 2 * n! [ZMOD 2n + 1]` via intermediate
   vanishing, endpoint evaluation, and Wilson's theorem (Sun, arXiv:2108.07723v7,
   Lemma 2.2 eq. (2.5) and Corollary 1.1 eq. (1.12); Ma-Zhang,
   doi:10.5281/zenodo.24484829, Corollary 8), yielding
   `(2n + 1) ∣ a(n) ↔ ¬ Nat.Prime (2n + 1)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OeisA278847

/-! ### Section 1: Elementary Quotient and Factorial Prime-Power Helpers -/

/-- Exact quotient extraction from `x = p * q + r` with `r < p`. -/
lemma div_eq_of_eq_mul_add {p q r x : ℕ} (hr : r < p) (hx : x = p * q + r) :
    x / p = q := by
  have hp : 0 < p := Nat.zero_lt_of_lt hr
  rw [hx, add_comm, Nat.add_mul_div_left r q hp, Nat.div_eq_of_lt hr, zero_add]

/-- Elementary Legendre-quotient lower bound: `p ^ (k / p)` divides `k!` for `0 < p`. -/
theorem pow_div_dvd_factorial {p : ℕ} (hp : 0 < p) : ∀ k : ℕ, p ^ (k / p) ∣ k.factorial
  | 0 => by simp
  | m + 1 => by
    have ih : p ^ (m / p) ∣ m.factorial := pow_div_dvd_factorial hp m
    have hm_eq : p * (m / p) + m % p = m := Nat.div_add_mod m p
    have hm_lt : m % p < p := Nat.mod_lt m hp
    rw [Nat.factorial_succ]
    by_cases hrem : m % p + 1 = p
    · have hm1 : m + 1 = p * (m / p + 1) + 0 := by
        calc
          m + 1 = p * (m / p) + (m % p + 1) := by omega
          _ = p * (m / p) + p := by rw [hrem]
          _ = p * (m / p + 1) + 0 := by ring
      have hdiv_eq : (m + 1) / p = m / p + 1 := div_eq_of_eq_mul_add hp hm1
      have hp_dvd : p ∣ m + 1 := ⟨m / p + 1, by simpa using hm1⟩
      rw [hdiv_eq, pow_succ']
      exact mul_dvd_mul hp_dvd ih
    · have hr_lt : m % p + 1 < p := by omega
      have hm1 : m + 1 = p * (m / p) + (m % p + 1) := by omega
      have hdiv_eq : (m + 1) / p = m / p := div_eq_of_eq_mul_add hr_lt hm1
      rw [hdiv_eq]
      exact dvd_mul_of_dvd_right ih (m + 1)

/-- Superadditivity up to `1` of floor division: `n / p ≤ k / p + (n - k) / p + 1`. -/
lemma div_le_add_div_add_one {n k p : ℕ} (hk : k ≤ n) (hp : 0 < p) :
    n / p ≤ k / p + (n - k) / p + 1 := by
  have hk_eq : p * (k / p) + k % p = k := Nat.div_add_mod k p
  have hk_lt : k % p < p := Nat.mod_lt k hp
  have hnk_eq : p * ((n - k) / p) + (n - k) % p = n - k := Nat.div_add_mod (n - k) p
  have hnk_lt : (n - k) % p < p := Nat.mod_lt (n - k) hp
  by_cases hsum : k % p + (n - k) % p < p
  · have hn_eq : n = p * (k / p + (n - k) / p) + (k % p + (n - k) % p) := by
      calc
        n = k + (n - k) := (Nat.add_sub_of_le hk).symm
        _ = (p * (k / p) + k % p) + (p * ((n - k) / p) + (n - k) % p) := by
          rw [hk_eq, hnk_eq]
        _ = p * (k / p + (n - k) / p) + (k % p + (n - k) % p) := by ring
    rw [div_eq_of_eq_mul_add hsum hn_eq]
    exact Nat.le_succ _
  · have hrem_lt : k % p + (n - k) % p - p < p := by omega
    have hrem_eq : k % p + (n - k) % p = p + (k % p + (n - k) % p - p) := by omega
    have hn_eq : n = p * (k / p + (n - k) / p + 1) + (k % p + (n - k) % p - p) := by
      calc
        n = k + (n - k) := (Nat.add_sub_of_le hk).symm
        _ = (p * (k / p) + k % p) + (p * ((n - k) / p) + (n - k) % p) := by
          rw [hk_eq, hnk_eq]
        _ = p * (k / p + (n - k) / p) + (k % p + (n - k) % p) := by ring
        _ = p * (k / p + (n - k) / p) + (p + (k % p + (n - k) % p - p)) := by
          rw [← hrem_eq]
        _ = p * (k / p + (n - k) / p + 1) + (k % p + (n - k) % p - p) := by ring
    rw [div_eq_of_eq_mul_add hrem_lt hn_eq]

/-- Exponential growth `2 * a + 3 ≤ 3 ^ (a - 1)` for all `a ≥ 3`. -/
lemma two_mul_add_three_le_three_pow {a : ℕ} (ha : 3 ≤ a) : 2 * a + 3 ≤ 3 ^ (a - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = d + 3 := ⟨a - 3, by omega⟩
  clear ha
  change 2 * (d + 3) + 3 ≤ 3 ^ (d + 2)
  induction d with
  | zero => decide
  | succ d ih =>
    have hpos : 1 ≤ 3 ^ (d + 2) := Nat.one_le_pow _ _ (by decide)
    calc
      2 * (d + 1 + 3) + 3 = (2 * (d + 3) + 3) + 2 := by ring
      _ ≤ 3 ^ (d + 2) + 2 := Nat.add_le_add_right ih 2
      _ ≤ 3 * 3 ^ (d + 2) := by omega
      _ = 3 ^ ((d + 2) + 1) := (pow_succ' 3 (d + 2)).symm
      _ = 3 ^ (d + 1 + 2) := by ring

/-! ### Section 2: Exceptional Small Prime-Square Cases `(3, 2, 1)` and `(5, 2, 1)` -/

/-- Exceptional case `(p, a, q) = (3, 2, 1)`, i.e. `2n + 1 = 9`, `n = 4`. -/
private lemma dvd_summand_p3_a2 (r : ℕ) (hr : 1 ≤ r) (P : Polynomial ℤ)
    (hn : P.coeff 4 = ((4 : ℕ).factorial : ℤ) ^ (2 * r))
    (hdiv3 : ∀ j : ℕ, ¬ (3 ∣ j) → (3 : ℤ) ∣ P.coeff j)
    {k : ℕ} (hk : k ≤ 4) :
    (9 : ℤ) ∣ ((k.factorial * (4 - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (4 - k) := by
  have h3_p4 : (3 : ℤ) ∣ P.coeff 4 := by
    rw [hn]
    have h24 : (3 : ℤ) ∣ ((4 : ℕ).factorial : ℤ) := by decide
    exact dvd_pow h24 (by omega)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · have hf : (3 : ℤ) ∣ (((0 : ℕ).factorial * (4 - 0 : ℕ).factorial : ℕ) : ℤ) := by decide
    have h9 : (9 : ℤ) ∣ (((0 : ℕ).factorial * (4 - 0 : ℕ).factorial : ℕ) : ℤ) * P.coeff 4 :=
      by simpa using mul_dvd_mul hf h3_p4
    simpa [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left h9 (P.coeff 0)
  · have hf : (3 : ℤ) ∣ (((1 : ℕ).factorial * (4 - 1 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp1 : (3 : ℤ) ∣ P.coeff 1 := hdiv3 1 (by decide)
    exact dvd_mul_of_dvd_left (by simpa using mul_dvd_mul hf hp1) (P.coeff 3)
  · have hp2 : (3 : ℤ) ∣ P.coeff 2 := hdiv3 2 (by decide)
    have h9 : (9 : ℤ) ∣ P.coeff 2 * P.coeff 2 := by simpa using mul_dvd_mul hp2 hp2
    simpa [mul_assoc] using
      dvd_mul_of_dvd_right h9 (((2 : ℕ).factorial * (4 - 2 : ℕ).factorial : ℕ) : ℤ)
  · have hf : (3 : ℤ) ∣ (((3 : ℕ).factorial * (4 - 3 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp1 : (3 : ℤ) ∣ P.coeff 1 := hdiv3 1 (by decide)
    have h9 : (9 : ℤ) ∣ (((3 : ℕ).factorial * (4 - 3 : ℕ).factorial : ℕ) : ℤ) * P.coeff 1 :=
      by simpa using mul_dvd_mul hf hp1
    simpa [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left h9 (P.coeff 3)
  · have hf : (3 : ℤ) ∣ (((4 : ℕ).factorial * (4 - 4 : ℕ).factorial : ℕ) : ℤ) := by decide
    have h9 : (9 : ℤ) ∣ (((4 : ℕ).factorial * (4 - 4 : ℕ).factorial : ℕ) : ℤ) * P.coeff 4 :=
      by simpa using mul_dvd_mul hf h3_p4
    exact dvd_mul_of_dvd_left h9 (P.coeff 0)

/-- Exceptional case `(p, a, q) = (5, 2, 1)`, i.e. `2n + 1 = 25`, `n = 12`. -/
private lemma dvd_summand_p5_a2 (P : Polynomial ℤ)
    (hdiv5 : ∀ j : ℕ, ¬ (5 ∣ j) → (5 : ℤ) ∣ P.coeff j)
    {k : ℕ} (hk : k ≤ 12) :
    (25 : ℤ) ∣ ((k.factorial * (12 - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (12 - k) := by
  have lift25 : ∀ u v : ℕ, 25 ∣ u.factorial * v.factorial →
      (25 : ℤ) ∣ ((u.factorial * v.factorial : ℕ) : ℤ) * P.coeff u * P.coeff v := by
    intro u v huv
    have hz : (25 : ℤ) ∣ ((u.factorial * v.factorial : ℕ) : ℤ) := by exact_mod_cast huv
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz (P.coeff u)) (P.coeff v)
  have hk_cases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift25 0 12 (by decide)
  · exact lift25 1 11 (by decide)
  · exact lift25 2 10 (by decide)
  · have hf : (5 : ℤ) ∣ (((3 : ℕ).factorial * (9 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp3 : (5 : ℤ) ∣ P.coeff 3 := hdiv5 3 (by decide)
    exact dvd_mul_of_dvd_left (by simpa using mul_dvd_mul hf hp3) (P.coeff 9)
  · have hf : (5 : ℤ) ∣ (((4 : ℕ).factorial * (8 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp4 : (5 : ℤ) ∣ P.coeff 4 := hdiv5 4 (by decide)
    exact dvd_mul_of_dvd_left (by simpa using mul_dvd_mul hf hp4) (P.coeff 8)
  · exact lift25 5 7 (by decide)
  · exact lift25 6 6 (by decide)
  · exact lift25 7 5 (by decide)
  · have hf : (5 : ℤ) ∣ (((8 : ℕ).factorial * (4 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp4 : (5 : ℤ) ∣ P.coeff 4 := hdiv5 4 (by decide)
    have h25 : (25 : ℤ) ∣ (((8 : ℕ).factorial * (4 : ℕ).factorial : ℕ) : ℤ) * P.coeff 4 :=
      by simpa using mul_dvd_mul hf hp4
    simpa [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left h25 (P.coeff 8)
  · have hf : (5 : ℤ) ∣ (((9 : ℕ).factorial * (3 : ℕ).factorial : ℕ) : ℤ) := by decide
    have hp3 : (5 : ℤ) ∣ P.coeff 3 := hdiv5 3 (by decide)
    have h25 : (25 : ℤ) ∣ (((9 : ℕ).factorial * (3 : ℕ).factorial : ℕ) : ℤ) * P.coeff 3 :=
      by simpa using mul_dvd_mul hf hp3
    simpa [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_of_dvd_left h25 (P.coeff 9)
  · exact lift25 10 2 (by decide)
  · exact lift25 11 1 (by decide)
  · exact lift25 12 0 (by decide)

/-! ### Section 3: Core Prime-Power Summand Divisibility -/

/-- **Prime-Power Summand Divisibility (`prime_pow_dvd_summand_core`)**:
Let `m = 2n + 1 > 1` be composite (`r ≥ 1`), `p ∣ m` be prime with `a = m.factorization p`
and `L = (p - 1) / gcd(2r, p - 1)`, and `P : Polynomial ℤ` satisfy:
* `h0`: `P.coeff 0 = 1` and `hn`: `P.coeff n = (n!)^(2r)`;
* `hdiv`: `(p : ℤ) ∣ P.coeff k` whenever `L * p^(a - 1) ∤ k`; and
* `hq3`: when `a = 1`, `m / p^a = 3`, and `L = 1`, `(p : ℤ) ∣ P.coeff k` for all
  `(p + 1) / 2 ≤ k ≤ p - 1`.
Then `((p ^ a : ℕ) : ℤ)` divides `k! * (n - k)! * P.coeff k * P.coeff (n - k)` for every
`k ∈ range (n + 1)`. -/
theorem prime_pow_dvd_summand_core
    (r n : ℕ) (hr : 1 ≤ r)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1))
    (p : ℕ) (hp : Nat.Prime p) (hpm : p ∣ 2 * n + 1)
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ (2 * r))
    (hdiv : ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ P.coeff k)
    (hq3 : (2 * n + 1).factorization p = 1 →
      (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3 →
      (p - 1) / Nat.gcd (2 * r) (p - 1) = 1 →
      ∀ k : ℕ, (p + 1) / 2 ≤ k → k ≤ p - 1 → (p : ℤ) ∣ P.coeff k)
    {k : ℕ} (hk : k ∈ Finset.range (n + 1)) :
    ((p ^ ((2 * n + 1).factorization p) : ℕ) : ℤ) ∣
      ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k) := by
  have _ := h0
  have _ := hgt
  set m : ℕ := 2 * n + 1 with hm_def
  set a : ℕ := m.factorization p with ha_def
  set q : ℕ := m / p ^ a with hq_def
  set g : ℕ := Nat.gcd (2 * r) (p - 1) with hg_def
  set L : ℕ := (p - 1) / g with hL_def
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm_ne : m ≠ 0 := by omega
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hnot_p_q : ¬ (p ∣ q) := Nat.not_dvd_ordCompl hp hm_ne
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have ha_zero : a = 0 := by omega
    have hq_eq : q = m := by simp [hq_def, ha_zero]
    exact hnot_p_q (hq_eq ▸ hpm)
  have hqp_eq : q * p ^ a = 2 * n + 1 := by
    simpa [hq_def, hm_def] using Nat.div_mul_cancel hpa_dvd
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hqz => by
    simp [hqz] at hqp_eq
  have hq_odd : q % 2 = 1 := by
    by_contra hqe
    have h2q : 2 ∣ q := ⟨q / 2, by omega⟩
    have h2m : 2 ∣ 2 * n + 1 := hqp_eq ▸ dvd_mul_of_dvd_left h2q (p ^ a)
    omega
  -- Case split on `a = 1` vs `2 ≤ a`
  by_cases ha1 : a = 1
  · -- Case A: `a = 1`, `2n + 1 = q * p` with `q ≥ 3` odd
    have hqp1 : q * p = 2 * n + 1 := by simpa [ha1] using hqp_eq
    have hq_ne1 : q ≠ 1 := by
      intro hq1
      have hp_eq : p = m := by
        calc
          p = 1 * p := (one_mul p).symm
          _ = q * p := by rw [hq1]
          _ = 2 * n + 1 := hqp1
          _ = m := hm_def.symm
      exact hcomp (hp_eq ▸ hp)
    have hq3_le : 3 ≤ q := by omega
    rw [ha1, pow_one]
    have lift_fac_left : p ≤ k →
        (p : ℤ) ∣ ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k) := by
      intro hpk
      have hd : p ∣ k.factorial * (n - k).factorial :=
        dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hpk) _
      have hdz : (p : ℤ) ∣ ((k.factorial * (n - k).factorial : ℕ) : ℤ) := by exact_mod_cast hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdz _) _
    have lift_fac_right : p ≤ n - k →
        (p : ℤ) ∣ ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k) := by
      intro hpnk
      have hd : p ∣ k.factorial * (n - k).factorial :=
        dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpnk) _
      have hdz : (p : ℤ) ∣ ((k.factorial * (n - k).factorial : ℕ) : ℤ) := by exact_mod_cast hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdz _) _
    by_cases hq5 : 5 ≤ q
    · -- Subcase A1: `q ≥ 5` forces `p ≤ k ∨ p ≤ n - k`
      have h5p : 5 * p ≤ 2 * n + 1 := by
        calc
          5 * p ≤ q * p := Nat.mul_le_mul_right p hq5
          _ = 2 * n + 1 := hqp1
      have hsplit : p ≤ k ∨ p ≤ n - k := by omega
      exact hsplit.elim lift_fac_left lift_fac_right
    · -- Subcase A2: `q = 3`
      have hq_eq3 : q = 3 := by omega
      have h3p : 3 * p = 2 * n + 1 := by simpa [hq_eq3] using hqp1
      have h2_dvd_g : 2 ∣ g := Nat.dvd_gcd ⟨r, rfl⟩ ⟨(p - 1) / 2, by omega⟩
      have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_right (2 * r) (p - 1)
      have hLg : L * g = p - 1 := Nat.div_mul_cancel hg_dvd
      have hg_le : g ≤ p - 1 := Nat.le_of_dvd (by omega) hg_dvd
      have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun hLz => by
        have hp1_zero : 0 = p - 1 := by simpa [hLz] using hLg
        omega
      by_cases hL1 : L = 1
      · -- Subcase A2b: `q = 3, L = 1`
        by_cases hpk : p ≤ k
        · exact lift_fac_left hpk
        · by_cases hpnk : p ≤ n - k
          · exact lift_fac_right hpnk
          · have hk_hi : k ≤ p - 1 := by omega
            have hk_lo : (p + 1) / 2 ≤ k := by omega
            have hpk_dvd : (p : ℤ) ∣ P.coeff k := hq3 ha1 hq_eq3 hL1 k hk_lo hk_hi
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk_dvd _) _
      · -- Subcase A2a: `q = 3, L ≥ 2`; `n = L * (3 * (g / 2)) + 1`, so `L` cannot divide both
        have hL2 : 2 ≤ L := by omega
        obtain ⟨g2, hg2⟩ : ∃ g2 : ℕ, g = 2 * g2 := h2_dvd_g
        have hn_mod : n = L * (3 * g2) + 1 := by
          have hp_eq : p = 2 * (L * g2) + 1 := by
            have hp_sub : p - 1 = 2 * (L * g2) := by
              calc
                p - 1 = L * g := hLg.symm
                _ = L * (2 * g2) := by rw [hg2]
                _ = 2 * (L * g2) := by ring
            omega
          have h2n : 2 * n + 1 = 2 * (L * (3 * g2) + 1) + 1 := by
            calc
              2 * n + 1 = 3 * p := h3p.symm
              _ = 3 * (2 * (L * g2) + 1) := by rw [hp_eq]
              _ = 2 * (L * (3 * g2) + 1) + 1 := by ring
          exact Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel h2n)
        have hnot_both : ¬ (L ∣ k) ∨ ¬ (L ∣ n - k) := by
          by_cases hLk : L ∣ k
          · refine Or.inr fun hLnk => ?_
            have hdvd_n : L ∣ n := by
              have hsum := dvd_add hLk hLnk
              rwa [Nat.add_sub_of_le hk_le] at hsum
            rw [hn_mod] at hdvd_n
            have hdvd_1 : L ∣ 1 := (Nat.dvd_add_right ⟨3 * g2, rfl⟩).mp hdvd_n
            have hL_le1 : L ≤ 1 := Nat.le_of_dvd (by decide) hdvd_1
            omega
          · exact Or.inl hLk
        rcases hnot_both with hnk1 | hnk2
        · have hpk_dvd : (p : ℤ) ∣ P.coeff k := by
            apply hdiv k
            simpa [ha1] using hnk1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk_dvd _) _
        · have hpnk_dvd : (p : ℤ) ∣ P.coeff (n - k) := by
            apply hdiv (n - k)
            simpa [ha1] using hnk2
          exact dvd_mul_of_dvd_right hpnk_dvd _
  · -- Case B: `a ≥ 2`
    have ha2 : 2 ≤ a := by omega
    -- Check whether `2 * a + 3 ≤ q * p ^ (a - 1)` holds (gives `a + 1 ≤ n / p`)
    by_cases hlarge : 2 * a + 3 ≤ q * p ^ (a - 1)
    · have hpa_split : p ^ a = p ^ (a - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ]
      have hm_mul : 2 * n + 1 = (q * p ^ (a - 1)) * p := by
        calc
          2 * n + 1 = q * p ^ a := hqp_eq.symm
          _ = q * (p ^ (a - 1) * p) := by rw [hpa_split]
          _ = (q * p ^ (a - 1)) * p := by ring
      have hqp_odd : (q * p ^ (a - 1)) % 2 = 1 := by
        by_contra h_even
        have h2 : 2 ∣ q * p ^ (a - 1) := ⟨(q * p ^ (a - 1)) / 2, by omega⟩
        have h2m : 2 ∣ 2 * n + 1 := hm_mul ▸ dvd_mul_of_dvd_left h2 p
        omega
      set t : ℕ := (q * p ^ (a - 1) - 1) / 2
      have ht_eq : q * p ^ (a - 1) = 2 * t + 1 := by omega
      have hn_decomp : n = p * t + (p - 1) / 2 := by
        have h2n1 : 2 * n + 1 = (2 * t + 1) * p := by rw [← ht_eq, ← hm_mul]
        have hp_decomp : p = 2 * ((p - 1) / 2) + 1 := by omega
        have h2n : 2 * n + 1 = 2 * (p * t + (p - 1) / 2) + 1 := by
          calc
            2 * n + 1 = (2 * t + 1) * p := h2n1
            _ = 2 * t * p + p := by ring
            _ = 2 * (p * t) + (2 * ((p - 1) / 2) + 1) := by
              rw [← hp_decomp]
              ring
            _ = 2 * (p * t + (p - 1) / 2) + 1 := by ring
        omega
      have hn_div : n / p = t := div_eq_of_eq_mul_add (by omega) hn_decomp
      have ha_le_t : a + 1 ≤ t := by omega
      have ha_le_sum : a ≤ k / p + (n - k) / p := by
        have hdiv_bound := div_le_add_div_add_one hk_le hp.pos
        omega
      have hpow_sum : p ^ (k / p + (n - k) / p) ∣ k.factorial * (n - k).factorial := by
        rw [pow_add]
        exact mul_dvd_mul (pow_div_dvd_factorial hp.pos k) (pow_div_dvd_factorial hp.pos (n - k))
      have hpa_fac : p ^ a ∣ k.factorial * (n - k).factorial :=
        dvd_trans (Nat.pow_dvd_pow p ha_le_sum) hpow_sum
      have hpa_z : ((p ^ a : ℕ) : ℤ) ∣ ((k.factorial * (n - k).factorial : ℕ) : ℤ) := by
        exact_mod_cast hpa_fac
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa_z _) _
    · -- Otherwise `q * p ^ (a - 1) < 2 * a + 3`, which forces `a = 2, q = 1, p ∈ {3, 5}`!
      have ha_lt3 : a < 3 := by
        by_contra ha3
        have h3_pow : 3 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp3 (a - 1)
        have hqp_ge : 3 ^ (a - 1) ≤ q * p ^ (a - 1) :=
          le_trans h3_pow (Nat.le_mul_of_pos_left _ hq_pos)
        have hge : 2 * a + 3 ≤ q * p ^ (a - 1) :=
          le_trans (two_mul_add_three_le_three_pow (by omega)) hqp_ge
        exact hlarge hge
      have ha_eq2 : a = 2 := by omega
      have hqp_lt7 : q * p < 7 := by
        have hlt : q * p ^ (a - 1) < 2 * a + 3 := Nat.lt_of_not_ge hlarge
        simpa [ha_eq2] using hlt
      have hq_lt3 : q < 3 := by
        by_contra hq3_ge
        have hge9 : 3 * 3 ≤ q * p := Nat.mul_le_mul (by omega : 3 ≤ q) hp3
        omega
      have hq_eq1 : q = 1 := by omega
      have hp_lt7 : p < 7 := by simpa [hq_eq1] using hqp_lt7
      have hp_cases : p = 3 ∨ p = 5 := by omega
      rcases hp_cases with rfl | rfl
      · -- `(p, a, q) = (3, 2, 1)` => `n = 4`
        have hn4 : n = 4 := by
          have h9 : 1 * 3 ^ 2 = 2 * n + 1 := by simpa [hq_eq1, ha_eq2] using hqp_eq
          omega
        subst hn4
        have hg2 : g = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right (2 * r) (3 - 1)) (Nat.dvd_gcd ⟨r, rfl⟩ (by decide))
        have hL_eq1 : L = 1 := by simp [hL_def, hg2]
        have hdiv3 : ∀ j : ℕ, ¬ (3 ∣ j) → (3 : ℤ) ∣ P.coeff j := by
          intro j hj
          apply hdiv j
          simpa [ha_eq2, hL_eq1] using hj
        simpa [ha_eq2] using dvd_summand_p3_a2 r hr P hn hdiv3 hk_le
      · -- `(p, a, q) = (5, 2, 1)` => `n = 12`
        have hn12 : n = 12 := by
          have h25 : 1 * 5 ^ 2 = 2 * n + 1 := by simpa [hq_eq1, ha_eq2] using hqp_eq
          omega
        subst hn12
        have hdiv5 : ∀ j : ℕ, ¬ (5 ∣ j) → (5 : ℤ) ∣ P.coeff j := by
          intro j hj
          apply hdiv j
          intro hmul
          apply hj
          have h5_mul : 5 ∣ L * 5 ^ (a - 1) := by
            rw [ha_eq2]
            exact ⟨L, by ring⟩
          exact dvd_trans h5_mul hmul
        simpa [ha_eq2] using dvd_summand_p5_a2 P hdiv5 hk_le

/-! ### Section 4: CRT / Prime-Factorization Assembly (`composite_modulus_dvd_sum`) -/

/-- Lift `Nat.Coprime a b` to `IsCoprime (a : ℤ) (b : ℤ)` via Bézout coefficients. -/
lemma natCoprime_isCoprime_int {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) := by
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [h, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  rw [mul_comm (Nat.gcdA a b) (a : ℤ), mul_comm (Nat.gcdB a b) (b : ℤ)]
  exact hbez.symm

/-- Lift prime-power factorization divisibility across `m.primeFactors` to `(m : ℤ) ∣ S`. -/
theorem dvd_of_primeFactors_pow_dvd {m : ℕ} {S : ℤ} (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ S) :
    (m : ℤ) ∣ S := by
  have hpair :
      (m.primeFactors : Set ℕ).Pairwise
        (Function.onFun IsCoprime fun p : ℕ => ((p ^ (m.factorization p) : ℕ) : ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hpr₁ : Nat.Prime p₁ := Nat.prime_of_mem_primeFactors hp₁
    have hpr₂ : Nat.Prime p₂ := Nat.prime_of_mem_primeFactors hp₂
    have hcop_p : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hpr₁ hpr₂).mpr hne
    exact natCoprime_isCoprime_int
      (Nat.Coprime.pow (m.factorization p₁) (m.factorization p₂) hcop_p)
  have hprod_dvd : (∏ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ)) ∣ S :=
    Finset.prod_dvd_of_coprime hpair h
  rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hm] at hprod_dvd
  exact hprod_dvd

/-- For `r ≥ 1`, composite `2n + 1 > 1`, and `P : Polynomial ℤ` satisfying `P.coeff 0 = 1`,
`P.coeff n = (n!)^(2r)`, and for every prime `p ∣ 2n + 1` (with `a = (2n + 1).factorization p`
and `L = (p - 1) / gcd(2r, p - 1)`) both `L * p^(a - 1) ∤ k → (p : ℤ) ∣ P.coeff k` (`hdiv`)
and the `(a = 1, q = 3, L = 1)` middle-range divisibility `(p + 1)/2 ≤ k ≤ p - 1 →
(p : ℤ) ∣ P.coeff k` (`hq3`), `(2n + 1 : ℤ)` divides each core summand
`k! * (n - k)! * P.coeff k * P.coeff (n - k)` for `k ∈ range (n + 1)`. -/
theorem composite_modulus_dvd_summand
    (r n : ℕ) (hr : 1 ≤ r)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1))
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ (2 * r))
    (hdiv : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 → ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ P.coeff k)
    (hq3 : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 →
      (2 * n + 1).factorization p = 1 →
      (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3 →
      (p - 1) / Nat.gcd (2 * r) (p - 1) = 1 →
      ∀ k : ℕ, (p + 1) / 2 ≤ k → k ≤ p - 1 → (p : ℤ) ∣ P.coeff k)
    {k : ℕ} (hk : k ∈ Finset.range (n + 1)) :
    (2 * n + 1 : ℤ) ∣
      ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k) := by
  have hm_ne : 2 * n + 1 ≠ 0 := by omega
  have hcast : ((2 * n + 1 : ℕ) : ℤ) = (2 * n + 1 : ℤ) := by push_cast; ring
  rw [← hcast]
  refine dvd_of_primeFactors_pow_dvd hm_ne fun p hp_mem => ?_
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hpm : p ∣ 2 * n + 1 := Nat.dvd_of_mem_primeFactors hp_mem
  exact prime_pow_dvd_summand_core r n hr hgt hcomp p hp hpm P h0 hn
    (hdiv p hp hpm) (hq3 p hp hpm) hk

/-- **Coprime Prime-Power Assembly (`composite_modulus_dvd_sum`)**:
Under the hypotheses of `composite_modulus_dvd_summand` on `r ≥ 1`, composite `2n + 1 > 1`,
and `P : Polynomial ℤ` (`h0`, `hn`, `hdiv`, and `hq3` across all primes `p ∣ 2n + 1`),
`(2n + 1 : ℤ)` divides the weighted sum
`∑ k ∈ range (n + 1), d ^ (n - k) * (k! * (n - k)! * P.coeff k * P.coeff (n - k))`
for every `d : ℤ`. -/
theorem composite_modulus_dvd_sum
    (r n : ℕ) (hr : 1 ≤ r) (d : ℤ)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1))
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ (2 * r))
    (hdiv : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 → ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ P.coeff k)
    (hq3 : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 →
      (2 * n + 1).factorization p = 1 →
      (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3 →
      (p - 1) / Nat.gcd (2 * r) (p - 1) = 1 →
      ∀ k : ℕ, (p + 1) / 2 ≤ k → k ≤ p - 1 → (p : ℤ) ∣ P.coeff k) :
    (2 * n + 1 : ℤ) ∣
      ∑ k ∈ Finset.range (n + 1),
        d ^ (n - k) * (((k.factorial * (n - k).factorial : ℕ) : ℤ) *
          P.coeff k * P.coeff (n - k)) := by
  refine Finset.dvd_sum fun k hk => ?_
  exact dvd_mul_of_dvd_right
    (composite_modulus_dvd_summand r n hr hgt hcomp P h0 hn hdiv hq3 hk) (d ^ (n - k))

/-- Companion `d ^ k`-weighted form of `composite_modulus_dvd_sum` under the same endpoint
(`h0`, `hn`), coefficient-support (`hdiv`), and `(a = 1, q = 3, L = 1)` (`hq3`) hypotheses
on `P : Polynomial ℤ`. -/
theorem composite_modulus_dvd_sum_pow_k
    (r n : ℕ) (hr : 1 ≤ r) (d : ℤ)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1))
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ (2 * r))
    (hdiv : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 → ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ P.coeff k)
    (hq3 : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 →
      (2 * n + 1).factorization p = 1 →
      (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3 →
      (p - 1) / Nat.gcd (2 * r) (p - 1) = 1 →
      ∀ k : ℕ, (p + 1) / 2 ≤ k → k ≤ p - 1 → (p : ℤ) ∣ P.coeff k) :
    (2 * n + 1 : ℤ) ∣
      ∑ k ∈ Finset.range (n + 1),
        d ^ k * (((k.factorial * (n - k).factorial : ℕ) : ℤ) *
          P.coeff k * P.coeff (n - k)) := by
  refine Finset.dvd_sum fun k hk => ?_
  exact dvd_mul_of_dvd_right
    (composite_modulus_dvd_summand r n hr hgt hcomp P h0 hn hdiv hq3 hk) (d ^ k)

/-! ### Section 5: Prime Residue & Exact All-`n` Primality Biconditional -/

/-- **Prime-Modulus Congruence Engine (`prime_residue_from_poly`)**:
When `p = 2n + 1` is prime, `P.coeff 0 = 1`, `P.coeff n = (n!)^2`, and `p ∣ P.coeff k` for
`1 ≤ k ≤ n - 1`, the `d = 1` sum satisfies `S ≡ (-1)^(n - 1) * 2 * n! [ZMOD 2n + 1]` by
intermediate vanishing, endpoint evaluation, and Wilson's theorem (Sun, arXiv:2108.07723v7,
Corollary 1.1, eq. (1.12); Ma-Zhang, doi:10.5281/zenodo.24484829, Corollary 8). -/
theorem prime_residue_from_poly
    (n : ℕ) (hp : Nat.Prime (2 * n + 1))
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ 2)
    (hmid : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → (2 * n + 1 : ℤ) ∣ P.coeff k) :
    (∑ k ∈ Finset.range (n + 1),
      ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k)) ≡
      (-1 : ℤ) ^ (n - 1) * 2 * (n.factorial : ℤ) [ZMOD (2 * n + 1 : ℤ)] := by
  have hn_ne : n ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one hp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  set p : ℕ := 2 * (m + 1) + 1 with hp_def
  have hcast_p : ((p : ℕ) : ℤ) = (2 * (m + 1 : ℕ) + 1 : ℤ) := by
    simp only [hp_def]; push_cast; ring
  rw [← hcast_p, ← ZMod.intCast_eq_intCast_iff]
  have : Fact p.Prime := ⟨hp⟩
  let term : ℕ → ℤ := fun k =>
    ((k.factorial * (m + 1 - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (m + 1 - k)
  change ((∑ k ∈ Finset.range (m + 1 + 1), term k : ℤ) : ZMod p) =
    (((-1 : ℤ) ^ (m + 1 - 1) * 2 * ((m + 1).factorial : ℤ) : ℤ) : ZMod p)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  push_cast
  have hmid_zero : ∑ i ∈ Finset.range m, ((term (i + 1) : ℤ) : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hdvd_i : (p : ℤ) ∣ P.coeff (i + 1) := by
      rw [hcast_p]
      exact hmid (i + 1) (by omega) (by omega)
    have hz_i : ((P.coeff (i + 1) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_i
    simp [term, hz_i]
  rw [hmid_zero, zero_add]
  have ht0 : ((term 0 : ℤ) : ZMod p) = (((m + 1).factorial : ZMod p) ^ 3) := by
    simp [term, h0, hn]
    ring
  have htn : ((term (m + 1) : ℤ) : ZMod p) = (((m + 1).factorial : ZMod p) ^ 3) := by
    simp [term, h0, hn]
    ring
  rw [ht0, htn]
  have hp_odd : Odd p := ⟨m + 1, hp_def⟩
  have hwilson : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hhalf := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq hp_odd
  have hp_div : (p - 1) / 2 = m + 1 := by omega
  rw [hwilson, hp_div] at hhalf
  have hsq : (((m + 1).factorial : ZMod p) ^ 2) = (-1 : ZMod p) ^ m := by
    calc
      (((m + 1).factorial : ZMod p) ^ 2)
        = (-1 : ZMod p) ^ (m + 1) *
            ((-1 : ZMod p) ^ (m + 1) * (((m + 1).factorial : ZMod p) ^ 2)) := by
          rw [← mul_assoc, ← mul_pow]
          ring
      _ = (-1 : ZMod p) ^ (m + 1) * (-1 : ZMod p) := by rw [← hhalf]
      _ = (-1 : ZMod p) ^ m := by
          rw [pow_succ]
          ring
  calc
    (((m + 1).factorial : ZMod p) ^ 3) + (((m + 1).factorial : ZMod p) ^ 3)
      = 2 * ((((m + 1).factorial : ZMod p) ^ 2) * ((m + 1).factorial : ZMod p)) := by ring
    _ = 2 * ((-1 : ZMod p) ^ m * ((m + 1).factorial : ZMod p)) := by rw [hsq]
    _ = (-1 : ZMod p) ^ m * 2 * ((m + 1).factorial : ZMod p) := by ring

/-- Corollary of `prime_residue_from_poly`: when `2n + 1` is prime, `(2n + 1 : ℤ)` does NOT
divide the `d = 1` sum. -/
theorem prime_not_dvd_sum_from_poly
    (n : ℕ) (hp : Nat.Prime (2 * n + 1))
    (P : Polynomial ℤ)
    (h0 : P.coeff 0 = 1)
    (hn : P.coeff n = (n.factorial : ℤ) ^ 2)
    (hmid : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → (2 * n + 1 : ℤ) ∣ P.coeff k) :
    ¬ ((2 * n + 1 : ℤ) ∣
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k)) := by
  have hcong := prime_residue_from_poly n hp P h0 hn hmid
  set p : ℕ := 2 * n + 1 with hp_def
  have hcast_p : ((p : ℕ) : ℤ) = (2 * n + 1 : ℤ) := by simp only [hp_def]; push_cast; ring
  rw [← hcast_p] at hcong ⊢
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff] at hcong
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcong]
  push_cast
  have hneg1_ne : (-1 : ZMod p) ^ (n - 1) ≠ 0 :=
    pow_ne_zero (n - 1) (neg_ne_zero.mpr one_ne_zero)
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    exact Nat.not_prime_one (by simpa [hp_def, hnz] using hp)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    have h2_cast : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hdvd2
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      omega
    simpa using h2_cast
  have hfac_ne : ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  exact mul_ne_zero (mul_ne_zero hneg1_ne h2_ne) hfac_ne

/-- At `r = 1`, the `(a = 1, q = 3, L = 1)` branch is vacuous because `q = 3` and `a = 1`
imply `¬ (p ∣ 3)`, hence `p ≥ 5` and `L = (p - 1) / 2 ≥ 2`. -/
lemma r_one_q3_vacuous {n p : ℕ} (hp : Nat.Prime p)
    (ha1 : (2 * n + 1).factorization p = 1)
    (hq3 : (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3)
    (hL1 : (p - 1) / Nat.gcd 2 (p - 1) = 1) : False := by
  have hm_ne : 2 * n + 1 ≠ 0 := by omega
  have hnot_p_q : ¬ (p ∣ (2 * n + 1) / p ^ ((2 * n + 1).factorization p)) :=
    Nat.not_dvd_ordCompl hp hm_ne
  rw [hq3] at hnot_p_q
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    have hdvd := Nat.ordProj_dvd (2 * n + 1) 2
    rw [ha1, pow_one] at hdvd
    omega
  have hp_ne_three : p ≠ 3 := fun hp3 => hnot_p_q (hp3 ▸ dvd_rfl)
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hg2 : Nat.gcd 2 (p - 1) = 2 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left 2 (p - 1)) (Nat.dvd_gcd dvd_rfl ⟨(p - 1) / 2, by omega⟩)
  rw [hg2] at hL1
  omega

/-- **All-`n` Primality Biconditional (`dvd_iff_not_prime_from_poly`)**:
For any `n : ℕ`, if `1 ≤ n` implies `a_val n` equals the `r = 1, d = 1` additive-expansion
sum of a polynomial `P` satisfying `P.coeff 0 = 1`, `P.coeff n = (n!)^2`, and prime-subgroup
coefficient divisibility, then `(2n + 1 : ℤ) ∣ a_val n ↔ ¬ Nat.Prime (2n + 1)`. -/
theorem dvd_iff_not_prime_from_poly
    (a_val : ℕ → ℤ) (P : Polynomial ℤ) (n : ℕ)
    (ha_sum : 1 ≤ n → a_val n =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k))
    (h0 : 1 ≤ n → P.coeff 0 = 1)
    (hn : 1 ≤ n → P.coeff n = (n.factorial : ℤ) ^ 2)
    (hdiv : 1 ≤ n → ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 → ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd 2 (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ P.coeff k) :
    (2 * n + 1 : ℤ) ∣ a_val n ↔ ¬ Nat.Prime (2 * n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · simp [Nat.not_prime_one]
  · have hn1 : 1 ≤ n := by omega
    rw [ha_sum hn1]
    by_cases hp : Nat.Prime (2 * n + 1)
    · refine ⟨fun hdvd => ?_, fun hnp => (hnp hp).elim⟩
      have hmid : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → (2 * n + 1 : ℤ) ∣ P.coeff k := by
        intro k hk1 hkn
        have hcast_p : (((2 * n + 1 : ℕ) : ℤ)) = (2 * n + 1 : ℤ) := by push_cast; ring
        rw [← hcast_p]
        apply hdiv hn1 (2 * n + 1) hp dvd_rfl k
        have hfac1 : (2 * n + 1).factorization (2 * n + 1) = 1 := hp.factorization_self
        have hg2 : Nat.gcd 2 (2 * n + 1 - 1) = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_left 2 (2 * n + 1 - 1))
            (Nat.dvd_gcd dvd_rfl ⟨n, by omega⟩)
        have hL_eq_n :
            (2 * n + 1 - 1) / Nat.gcd 2 (2 * n + 1 - 1) *
              (2 * n + 1) ^ ((2 * n + 1).factorization (2 * n + 1) - 1) = n := by
          rw [hfac1, hg2]
          simp
        rw [hL_eq_n]
        intro hnk
        have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
        have hle : n ≤ k := Nat.le_of_dvd hk_pos hnk
        have hk_lt_n : k < n := Nat.lt_of_le_of_lt hkn (Nat.sub_lt hn1 Nat.zero_lt_one)
        exact absurd hle (not_le_of_gt hk_lt_n)
      exact (prime_not_dvd_sum_from_poly n hp P (h0 hn1) (hn hn1) hmid hdvd).elim
    · refine ⟨fun _ => hp, fun _ => ?_⟩
      have hsim : ∑ k ∈ Finset.range (n + 1),
          ((k.factorial * (n - k).factorial : ℕ) : ℤ) * P.coeff k * P.coeff (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          (1 : ℤ) ^ (n - k) * (((k.factorial * (n - k).factorial : ℕ) : ℤ) *
            P.coeff k * P.coeff (n - k)) := by simp
      rw [hsim]
      exact composite_modulus_dvd_sum 1 n le_rfl 1 (by omega) hp P
        (h0 hn1) (by simpa using hn hn1) (hdiv hn1)
        (fun p hpr _ ha1 hq3 hL1 => (r_one_q3_vacuous hpr ha1 hq3 hL1).elim)

end OeisA278847
