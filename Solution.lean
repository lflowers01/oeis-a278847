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
public import Solution.AdditivePermanent
public import Solution.Sharpness
import Solution.HalfBlockPoly
import Solution.CompositeDivisibility

/-!
# Solution: Zhi-Wei Sun's Composite-Modulus Permanent Conjecture (OEIS A278847)

This top-level module imports `OeisA278847.a` from `Solution.Sharpness` together with
`Solution.AdditivePermanent`, `Solution.HalfBlockPoly`, and `Solution.CompositeDivisibility`
to prove the three `comparator.json` target declarations matching `Challenge.lean`:
* `OeisA278847.conjecture_1`
* `OeisA278847.dvd_iff_not_prime` (using `prime_not_dvd_sum_from_poly` and the shared
  `prime_residue_from_poly` engine for the prime direction)
* `OeisA278847.evenPowMatrix_permanent_dvd_of_composite`

It also proves the unselected `d = 1` modulo-`p` companion `OeisA278847.prime_residue`
(Sun, arXiv:2108.07723v7, Corollary 1.1, eq. (1.12); Ma-Zhang, doi:10.5281/zenodo.24484829,
Corollary 8).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OeisA278847

private lemma hdiv_evenPowGenPolyInt (r n : ℕ) (hr : 1 ≤ r) :
    ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 → ∀ k : ℕ,
      ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) *
          p ^ ((2 * n + 1).factorization p - 1) ∣ k) →
        (p : ℤ) ∣ (evenPowGenPolyInt r n).coeff k := by
  intro p hp hpm k hk
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := 2 * n + 1 with hm_def
  set e : ℕ := m.factorization p with he_def
  set q : ℕ := m / p ^ e with hq_def
  have hm_ne : m ≠ 0 := by omega
  have hp_odd : p ≠ 2 := by
    rintro rfl
    omega
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hnot_p_q : ¬ (p ∣ q) := Nat.not_dvd_ordCompl hp hm_ne
  have he_pos : 1 ≤ e := by
    by_contra he0
    have he_zero : e = 0 := by omega
    have hq_eq : q = m := by simp [hq_def, he_zero]
    exact hnot_p_q (hq_eq ▸ hpm)
  have hqp_eq : 2 * n + 1 = q * p ^ e := by
    symm
    simpa [hq_def, hm_def] using Nat.div_mul_cancel hpe_dvd
  have hq_odd_mod : q % 2 = 1 := by
    by_contra hqe
    have h2q : 2 ∣ q := ⟨q / 2, by omega⟩
    have h2m : 2 ∣ 2 * n + 1 := hqp_eq.symm ▸ dvd_mul_of_dvd_left h2q (p ^ e)
    omega
  have hq_odd : Odd q := ⟨q / 2, by omega⟩
  exact coeff_evenPowGenPolyInt_dvd_of_not_dvd p r e q n k hp_odd hr he_pos hq_odd hqp_eq hk

private lemma hq3_evenPowGenPolyInt (r n : ℕ) (hr : 1 ≤ r) :
    ∀ p : ℕ, Nat.Prime p → p ∣ 2 * n + 1 →
      (2 * n + 1).factorization p = 1 →
      (2 * n + 1) / p ^ ((2 * n + 1).factorization p) = 3 →
      (p - 1) / Nat.gcd (2 * r) (p - 1) = 1 →
      ∀ k : ℕ, (p + 1) / 2 ≤ k → k ≤ p - 1 →
        (p : ℤ) ∣ (evenPowGenPolyInt r n).coeff k := by
  intro p hp _ ha1 hq3 hL1 k hk_lo hk_hi
  have : Fact p.Prime := ⟨hp⟩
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
  have hp_odd_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have h3p : 2 * n + 1 = 3 * p := by
    have hdvd := Nat.ordProj_dvd (2 * n + 1) p
    have hmul := Nat.div_mul_cancel hdvd
    rw [hq3, ha1, pow_one] at hmul
    exact hmul.symm
  exact coeff_evenPowGenPolyInt_dvd_of_q3_L1 p r n k hp5 hr h3p hL1 hk_lo hk_hi

/-- Two-parameter even-power half-modulus permanent divisibility:
For every `r ≥ 1`, every `d : ℤ`, and every composite `2n + 1`,
`(2n + 1)` divides `per [i^(2r) + d * j^(2r)]_{1 ≤ i, j ≤ n}`. -/
theorem evenPowMatrix_permanent_dvd_of_composite
    (r : ℕ) (hr : 1 ≤ r) (d : ℤ) (n : ℕ)
    (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1)) :
    (2 * n + 1 : ℤ) ∣ (evenPowMatrix r d n).permanent := by
  rw [evenPowMatrix_permanent_eq_sum r d n]
  exact composite_modulus_dvd_sum r n hr d hgt hcomp (evenPowGenPolyInt r n)
    (coeff_evenPowGenPolyInt_zero r n)
    (coeff_evenPowGenPolyInt_self r n)
    (hdiv_evenPowGenPolyInt r n hr)
    (hq3_evenPowGenPolyInt r n hr)

/-- Zhi-Wei Sun's Conjecture 1 in OEIS A278847 (Aug 19, 2021):
If `2n + 1` is composite (`1 < 2n + 1` and `¬ Nat.Prime (2n + 1)`), then
`(2n + 1)` divides `a(n)`. -/
theorem conjecture_1 (n : ℕ) (hgt : 1 < 2 * n + 1) (hcomp : ¬ Nat.Prime (2 * n + 1)) :
    (2 * n + 1 : ℤ) ∣ a n :=
  evenPowMatrix_permanent_dvd_of_composite 1 (le_refl 1) 1 n hgt hcomp

/-- Known `d = 1` modulo-`p` prime congruence (`arXiv:2108.07723v7`, Corollary 1.1, eq. (1.12);
Ma-Zhang, `doi:10.5281/zenodo.24484829`, Corollary 8): whenever `2n + 1` is prime,
`a(n) ≡ (-1)^(n - 1) * 2 * n! (mod 2n + 1)`. -/
theorem prime_residue (n : ℕ) (hp : Nat.Prime (2 * n + 1)) :
    a n ≡ (-1 : ℤ) ^ (n - 1) * 2 * (n.factorial : ℤ) [ZMOD (2 * n + 1 : ℤ)] := by
  have ha_eq : a n =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial * (n - k).factorial : ℕ) : ℤ) *
          (evenPowGenPolyInt 1 n).coeff k *
          (evenPowGenPolyInt 1 n).coeff (n - k) := by
    simpa [a] using evenPowMatrix_permanent_eq_sum 1 1 n
  rw [ha_eq]
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  exact prime_residue_from_poly n hp (evenPowGenPolyInt 1 n)
    (coeff_evenPowGenPolyInt_zero 1 n)
    (by simpa using coeff_evenPowGenPolyInt_self 1 n)
    (fun k hk1 hkn => by
      simpa using coeff_evenPowGenPolyInt_prime_r1_dvd (2 * n + 1) n k hk1 hkn rfl)

/-- Primality biconditional for OEIS A278847 across all `n ≥ 0`:
`(2n + 1)` divides `a(n)` if and only if `2n + 1` is not prime. -/
theorem dvd_iff_not_prime (n : ℕ) :
    (2 * n + 1 : ℤ) ∣ a n ↔ ¬ Nat.Prime (2 * n + 1) := by
  refine dvd_iff_not_prime_from_poly a (evenPowGenPolyInt 1 n) n ?_ ?_ ?_ ?_
  · intro _
    simpa [a] using evenPowMatrix_permanent_eq_sum 1 1 n
  · intro _
    exact coeff_evenPowGenPolyInt_zero 1 n
  · intro _
    simpa using coeff_evenPowGenPolyInt_self 1 n
  · intro _ p hp hpm k hk
    simpa using hdiv_evenPowGenPolyInt 1 n (le_refl 1) p hp hpm k (by simpa using hk)

end OeisA278847
