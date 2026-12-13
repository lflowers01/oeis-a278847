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
public import Mathlib.Data.Nat.Prime.Factorial
public import Solution.AdditivePermanent

/-!
# Boundary Counterexamples and Semiprime Factorial Obstruction (`OeisA278847`)

This module defines `OeisA278847.a` and establishes companion counterexamples and the
half-order factorial-coprimality obstruction:
1. Initial OEIS A278847 terms `a(0)..a(5)` (`a_initial_terms`, including `a(4) = 620964`).
2. Odd exponent `1` with weight `d = 1` fails composite divisibility at `n = 4` (`12052`,
   not divisible by `9`; note `d = 0` gives `576`, which is divisible by `9`).
3. Zero exponent `r = 0` with weight `d = 1` fails composite divisibility at `n = 4` (`384`,
   not divisible by `9`).
4. Strengthening the conclusion to squared modulus `(2n + 1)^2 = 81` fails at `n = 4`:
   `81` does not divide `a(4)` (`sq_modulus_not_dvd_four`).
5. Obstruction to uniform termwise factorial divisibility: for every prime `p ≥ 5` and
   `(p + 1) / 2 ≤ k ≤ p - 1` at `n = (3p - 1) / 2` (`2n + 1 = 3p`), `k! * (n - k)!` is
   coprime to `p` (`semiprime_3p_middle_factorial_coprime`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OeisA278847

/-- OEIS A278847: `a(n)` is the permanent of `[i^2 + j^2]_{1 ≤ i, j ≤ n}`. -/
def a (n : ℕ) : ℤ :=
  (evenPowMatrix 1 1 n).permanent

/-- OEIS A278847 initial values `n = 0..5`. -/
theorem a_initial_terms :
    [a 0, a 1, a 2, a 3, a 4, a 5] = [1, 2, 41, 3176, 620964, 246796680] := by
  decide +kernel

/-- Odd exponent `1`, weight `d = 1` counterexample at `n = 4` (`2n + 1 = 9`):
permanent `12052`. -/
theorem linear_sum_permanent_not_dvd_nine :
    (Matrix.of fun i j : Fin 4 => (i.1 + 1 : ℤ) + (j.1 + 1 : ℤ)).permanent = 12052 ∧
      ¬ ((9 : ℤ) ∣ (Matrix.of fun i j : Fin 4 => (i.1 + 1 : ℤ) + (j.1 + 1 : ℤ)).permanent) := by
  decide +kernel

/-- Zero exponent `r = 0`, weight `d = 1` counterexample at `n = 4` (`2n + 1 = 9`):
permanent `384`. -/
theorem zero_pow_permanent_not_dvd_nine :
    (evenPowMatrix 0 1 4).permanent = 384 ∧ ¬ ((9 : ℤ) ∣ (evenPowMatrix 0 1 4).permanent) := by
  decide +kernel

/-- Failed squared-modulus strengthening `(2n + 1)^2 = 81` at `n = 4`: `¬ ((81 : ℤ) ∣ a 4)`. -/
theorem sq_modulus_not_dvd_four :
    ¬ ((81 : ℤ) ∣ a 4) := by
  decide +kernel

/-- For every prime `p ≥ 5` and middle index `(p + 1) / 2 ≤ k ≤ p - 1` at half-order
`n = (3 * p - 1) / 2` (`2n + 1 = 3p`), `k! * (n - k)!` is coprime to `p`. -/
theorem semiprime_3p_middle_factorial_coprime {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hk_lo : (p + 1) / 2 ≤ k) (hk_hi : k ≤ p - 1) :
    Nat.Coprime (k.factorial * ((3 * p - 1) / 2 - k).factorial) p := by
  have hk_lt : k < p := by omega
  have hnk_lt : (3 * p - 1) / 2 - k < p := by omega
  have hcop1 : Nat.Coprime p k.factorial :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ not_le_of_gt hk_lt (hp.dvd_factorial.mp hd)
  have hcop2 : Nat.Coprime p ((3 * p - 1) / 2 - k).factorial :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ not_le_of_gt hnk_lt (hp.dvd_factorial.mp hd)
  exact (hcop1.mul_right hcop2).symm

end OeisA278847
