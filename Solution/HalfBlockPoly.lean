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

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Solution.AdditivePermanent

/-!
# Half-Block Polynomial Factorization Modulo p When p^a Divides 2n + 1 (`OeisA278847`)

This module proves Lemma 2 (`evenPowGenPolyMod_eq`) and its three integer-coefficient
divisibility corollaries for the half-order even-power generating polynomial
`∏_{j=1}^n (1 + j^(2r) X)`, factoring it modulo an odd prime `p` in `(ZMod p)[X]` when
`p^a` divides `2n + 1 = q * p^a` (with `q` odd). For the prime case `2n + 1 = p` and `r = 1`
(`evenPowGenPolyMod_prime_r1`, `coeff_evenPowGenPolyInt_prime_r1_dvd`), the square-coefficient
congruences modulo `p` are due to Zhi-Wei Sun, arXiv:2108.07723v7, Lemma 2.2, eq. (2.5) (see
also Ma and Zhang, doi:10.5281/zenodo.24484829, Corollary 8).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OeisA278847

open Polynomial

/-- Mod-`p` generating polynomial `∏_{j=0}^{n-1} (1 + (j + 1)^(2r) X)` in `(ZMod p)[X]`. -/
noncomputable def evenPowGenPolyMod (p r n : ℕ) : Polynomial (ZMod p) :=
  ∏ j ∈ Finset.range n,
    (1 + Polynomial.C (((j + 1 : ℕ) : ZMod p) ^ (2 * r)) * Polynomial.X)

/-- Reducing `evenPowGenPolyInt r n` modulo `p` yields `evenPowGenPolyMod p r n`. -/
theorem map_evenPowGenPolyInt (p r n : ℕ) :
    Polynomial.map (Int.castRingHom (ZMod p)) (evenPowGenPolyInt r n) =
      evenPowGenPolyMod p r n := by
  unfold evenPowGenPolyInt evenPowGenPolyMod
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

/-- Coefficient divisibility by `(p : ℤ)` is equivalent to vanishing in `ZMod p`. -/
theorem dvd_coeff_evenPowGenPolyInt_iff (p r n k : ℕ) :
    (p : ℤ) ∣ (evenPowGenPolyInt r n).coeff k ↔
      (evenPowGenPolyMod p r n).coeff k = 0 := by
  rw [← map_evenPowGenPolyInt, Polynomial.coeff_map]
  simpa using
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((evenPowGenPolyInt r n).coeff k) p).symm

/-! ### Half-block periodicity and reflection -/

private noncomputable def linFactor (p r x : ℕ) : Polynomial (ZMod p) :=
  1 + Polynomial.C (((x : ℕ) : ZMod p) ^ (2 * r)) * Polynomial.X

private noncomputable def halfBlockPoly (p r : ℕ) : Polynomial (ZMod p) :=
  ∏ u ∈ Finset.range ((p - 1) / 2), linFactor p r (u + 1)

private lemma evenPowGenPolyMod_eq_prod_linFactor (p r n : ℕ) :
    evenPowGenPolyMod p r n = ∏ j ∈ Finset.range n, linFactor p r (j + 1) :=
  rfl

private lemma linFactor_add_mul_right (p r x k : ℕ) :
    linFactor p r (x + k * p) = linFactor p r x := by
  unfold linFactor
  simp [Nat.cast_add, Nat.cast_mul]

private lemma linFactor_mul_right (p r k : ℕ) (hr : 1 ≤ r) :
    linFactor p r (k * p) = 1 := by
  have h2r : 2 * r ≠ 0 := by omega
  unfold linFactor
  simp [Nat.cast_mul, zero_pow h2r]

private lemma linFactor_sub_self (p r u : ℕ) (hu : u ≤ p) :
    linFactor p r (p - u) = linFactor p r u := by
  unfold linFactor
  have hcast : ((p - u : ℕ) : ZMod p) = -((u : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hu, ZMod.natCast_self, zero_sub]
  have hpow : (-((u : ℕ) : ZMod p)) ^ (2 * r) = ((u : ℕ) : ZMod p) ^ (2 * r) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hcast, hpow]

private lemma prod_linFactor_upper_half (p r : ℕ) (hp_mod : p % 2 = 1) :
    (∏ k ∈ Finset.range ((p - 1) / 2), linFactor p r ((p - 1) / 2 + k + 1)) =
      halfBlockPoly p r := by
  set m := (p - 1) / 2
  rw [← Finset.prod_range_reflect (fun k => linFactor p r (m + k + 1)) m]
  unfold halfBlockPoly
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : m + (m - 1 - k) + 1 = p - (k + 1) := by omega
  have hle : k + 1 ≤ p := by omega
  rw [hsub, linFactor_sub_self p r (k + 1) hle]

private lemma prod_linFactor_range_pred (p r : ℕ) (hp_mod : p % 2 = 1) :
    (∏ k ∈ Finset.range (p - 1), linFactor p r (k + 1)) = (halfBlockPoly p r) ^ 2 := by
  have hrange : Finset.range (p - 1) = Finset.range ((p - 1) / 2 + (p - 1) / 2) := by
    congr 1; omega
  rw [hrange, Finset.prod_range_add, sq]
  congr 1
  exact prod_linFactor_upper_half p r hp_mod

private lemma evenPowGenPolyMod_blocks (p r t : ℕ) (hp_mod : p % 2 = 1) (hr : 1 ≤ r) :
    evenPowGenPolyMod p r (t * p + (p - 1) / 2) = (halfBlockPoly p r) ^ (2 * t + 1) := by
  rw [evenPowGenPolyMod_eq_prod_linFactor]
  set m := (p - 1) / 2
  induction t with
  | zero =>
    simp [m, halfBlockPoly]
  | succ t ih =>
    have hlen : Finset.range ((t + 1) * p + m) = Finset.range ((t * p + m) + p) := by
      congr 1; ring
    rw [hlen, Finset.prod_range_add, ih]
    have hp_range : Finset.range p = Finset.range ((m + 1) + m) := by
      congr 1; omega
    have hperiod : (∏ i ∈ Finset.range p, linFactor p r (t * p + m + i + 1)) =
        (halfBlockPoly p r) ^ 2 := by
      rw [hp_range, Finset.prod_range_add, Finset.prod_range_succ]
      have h1 : (∏ i ∈ Finset.range m, linFactor p r (t * p + m + i + 1)) =
          halfBlockPoly p r := by
        have hcong : (∏ i ∈ Finset.range m, linFactor p r (t * p + m + i + 1)) =
            ∏ i ∈ Finset.range m, linFactor p r (m + i + 1) := by
          apply Finset.prod_congr rfl
          intro i _
          have heq : t * p + m + i + 1 = (m + i + 1) + t * p := by ring
          rw [heq, linFactor_add_mul_right]
        rw [hcong]
        exact prod_linFactor_upper_half p r hp_mod
      have h2 : linFactor p r (t * p + m + m + 1) = 1 := by
        have heq : t * p + m + m + 1 = (t + 1) * p := by
          have hp2 : 2 * m + 1 = p := by omega
          calc
            t * p + m + m + 1 = t * p + (2 * m + 1) := by ring
            _ = t * p + p := by rw [hp2]
            _ = (t + 1) * p := by ring
        rw [heq, linFactor_mul_right p r (t + 1) hr]
      have h3 : (∏ i ∈ Finset.range m, linFactor p r (t * p + m + (m + 1 + i) + 1)) =
          halfBlockPoly p r := by
        unfold halfBlockPoly
        apply Finset.prod_congr rfl
        intro i _
        have heq : t * p + m + (m + 1 + i) + 1 = (i + 1) + (t + 1) * p := by
          have hp2 : 2 * m + 1 = p := by omega
          calc
            t * p + m + (m + 1 + i) + 1 = (i + 1) + t * p + (2 * m + 1) := by ring
            _ = (i + 1) + t * p + p := by rw [hp2]
            _ = (i + 1) + (t + 1) * p := by ring
        rw [heq, linFactor_add_mul_right]
      rw [h1, h2, h3, mul_one, sq]
    rw [hperiod, ← pow_add]
    congr 1

/-! ### Cyclic subgroup product over `(ZMod p)ˣ` -/

private lemma prod_cyclic_subgroup_poly {p : ℕ} [Fact p.Prime] (η : (ZMod p)ˣ)
    (L : ℕ) (hL_pos : 1 ≤ L) (hord : orderOf η = L) :
    (∏ k ∈ Finset.range L, (1 + C ((η ^ k : (ZMod p)ˣ) : ZMod p) * X)) =
      1 - (-X) ^ L := by
  set P : Polynomial (ZMod p) :=
    ∏ k ∈ Finset.range L, (1 + C ((η ^ k : (ZMod p)ˣ) : ZMod p) * X)
  set Q : Polynomial (ZMod p) := 1 - (-X) ^ L
  suffices hsub : P - Q = 0 by exact sub_eq_zero.mp hsub
  have hdegP : P.natDegree ≤ L := by
    have h1 : P.natDegree ≤ ∑ _k ∈ Finset.range L, 1 := by
      refine (Polynomial.natDegree_prod_le (Finset.range L)
        (fun k => 1 + C ((η ^ k : (ZMod p)ˣ) : ZMod p) * X)).trans ?_
      apply Finset.sum_le_sum
      intro k _
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    simpa using h1
  have hdegQ : Q.natDegree ≤ L := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [Polynomial.natDegree_pow]
  have hdeg : (P - Q).natDegree ≤ L :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hdegP hdegQ)
  let f : Fin (L + 1) → ZMod p := fun i =>
    if i = 0 then 0 else -(((η ^ (i.1 - 1))⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · exact hi.trans hj.symm
      · simp only [f, hi, hj, ↓reduceIte] at hij
        exact False.elim ((Units.ne_zero _) (neg_eq_zero.mp hij.symm))
    · by_cases hj : j = 0
      · simp only [f, hi, hj, ↓reduceIte] at hij
        exact False.elim ((Units.ne_zero _) (neg_eq_zero.mp hij))
      · simp only [f, hi, hj, ↓reduceIte, neg_inj] at hij
        have hij' : η ^ (i.1 - 1) = η ^ (j.1 - 1) := inv_inj.mp (Units.ext hij)
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hi_lt : i.1 - 1 < orderOf η := by omega
        have hj_lt : j.1 - 1 < orderOf η := by omega
        have heq_sub : i.1 - 1 = j.1 - 1 :=
          pow_injOn_Iio_orderOf hi_lt hj_lt hij'
        exact Fin.ext (by omega)
  have heval : ∀ i : Fin (L + 1), (P - Q).eval (f i) = 0 := by
    intro i
    rw [Polynomial.eval_sub, sub_eq_zero]
    by_cases hi : i = 0
    · have hfi : f i = 0 := by simp only [f, hi, ↓reduceIte]
      rw [hfi]
      have hL_ne : L ≠ 0 := by omega
      have hP0 : P.eval 0 = 1 := by simp [P, Polynomial.eval_prod]
      have hQ0 : Q.eval 0 = 1 := by simp [Q, zero_pow hL_ne]
      rw [hP0, hQ0]
    · have hfi : f i = -(((η ^ (i.1 - 1))⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        simp only [f, hi, ↓reduceIte]
      rw [hfi]
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      set k := i.1 - 1
      have hk_mem : k ∈ Finset.range L := by
        rw [Finset.mem_range]; omega
      have hP0 : P.eval (-(((η ^ k)⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hk_mem ?_
        simp
      have hηL : η ^ L = 1 := hord ▸ pow_orderOf_eq_one η
      have hQ0 : Q.eval (-(((η ^ k)⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
        have hpow_one : ((((η ^ k)⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ L = 1 := by
          rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, mul_comm k L,
            pow_mul, hηL, one_pow, inv_one, Units.val_one]
        rw [hpow_one, sub_self]
      rw [hP0, hQ0]
  have hlt : (P - Q).natDegree < Fintype.card (Fin (L + 1)) := by
    rw [Fintype.card_fin]
    omega
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hf_inj heval hlt

private lemma prod_units_evenPow (p r : ℕ) [Fact p.Prime] :
    (∏ k ∈ Finset.range (p - 1), linFactor p r (k + 1)) =
      (1 - (-X : Polynomial (ZMod p)) ^ ((p - 1) / Nat.gcd (2 * r) (p - 1))) ^
        Nat.gcd (2 * r) (p - 1) := by
  have hp : p.Prime := Fact.out
  set g := Nat.gcd (2 * r) (p - 1)
  set L := (p - 1) / g
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_right (2 * r) (p - 1)
  have hgL : g * L = p - 1 := Nat.mul_div_cancel' hg_dvd
  have hL_pos : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with hL0 | hpos
    · exfalso
      have h0 : g * 0 = p - 1 := hL0 ▸ hgL
      omega
    · exact hpos
  -- Step 1: Biject range (p - 1) with (ZMod p)ˣ via k ↦ Units.mk0 (k + 1)
  have hbij_units :
      (∏ k ∈ Finset.range (p - 1), linFactor p r (k + 1)) =
        ∏ u : (ZMod p)ˣ,
          (1 + C (((u : ZMod p)) ^ (2 * r)) * X) := by
    refine Finset.prod_bij (fun k hk => Units.mk0 ((k + 1 : ℕ) : ZMod p) ?_) ?_ ?_ ?_ ?_
    · rw [Finset.mem_range] at hk
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p).val) hab
      simp only [Units.val_mk0, ZMod.val_natCast] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · intro u _
      have hv_pos : 0 < (u : ZMod p).val := by
        rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
        exact Units.ne_zero u
      have hv_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
      refine ⟨(u : ZMod p).val - 1, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · ext
        simp only [Units.val_mk0]
        have hsub : (u : ZMod p).val - 1 + 1 = (u : ZMod p).val := by omega
        rw [hsub, ZMod.natCast_zmod_val]
    · intro k _
      simp [linFactor]
  rw [hbij_units]
  -- Step 2: Parameterize (ZMod p)ˣ by a cyclic generator ζ
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord_ζ : orderOf ζ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcard_units]
  have hinj_ζ : Set.InjOn (fun k : ℕ => ζ ^ k) (Finset.range (p - 1) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact pow_injOn_Iio_orderOf (hord_ζ.symm ▸ ha) (hord_ζ.symm ▸ hb) hab
  have himg_ζ : Finset.image (fun k : ℕ => ζ ^ k) (Finset.range (p - 1)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard_units, Finset.card_image_of_injOn hinj_ζ, Finset.card_range]
  rw [← himg_ζ, Finset.prod_image hinj_ζ]
  -- Step 3: Set η = ζ^(2r) of order L and fold g periods of length L
  set η : (ZMod p)ˣ := ζ ^ (2 * r)
  have hrew : (∏ k ∈ Finset.range (p - 1),
        (1 + C (((ζ ^ k : (ZMod p)ˣ) : ZMod p) ^ (2 * r)) * X)) =
      ∏ k ∈ Finset.range (g * L),
        (1 + C (((η ^ k : (ZMod p)ˣ) : ZMod p)) * X) := by
    rw [hgL]
    apply Finset.prod_congr rfl
    intro k _
    have hpow : (((ζ ^ k : (ZMod p)ˣ) : ZMod p) ^ (2 * r)) =
        ((η ^ k : (ZMod p)ˣ) : ZMod p) := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k (2 * r), pow_mul]
    rw [hpow]
  rw [hrew]
  have hord_η : orderOf η = L := by
    rw [orderOf_pow, hord_ζ, Nat.gcd_comm]
  have hηL : η ^ L = 1 := hord_η ▸ pow_orderOf_eq_one η
  have hfold : ∀ m : ℕ,
      (∏ k ∈ Finset.range (m * L), (1 + C (((η ^ k : (ZMod p)ˣ) : ZMod p)) * X)) =
        (∏ k ∈ Finset.range L, (1 + C (((η ^ k : (ZMod p)ˣ) : ZMod p)) * X)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hper : η ^ (m * L + j) = η ^ j := by
        rw [pow_add, mul_comm m L, pow_mul, hηL, one_pow, one_mul]
      rw [hper]
  rw [hfold g, prod_cyclic_subgroup_poly η L hL_pos hord_η]

private lemma halfBlockPoly_eq (p r : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    halfBlockPoly p r =
      (1 - (-X : Polynomial (ZMod p)) ^ ((p - 1) / Nat.gcd (2 * r) (p - 1))) ^
        (Nat.gcd (2 * r) (p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
  set g := Nat.gcd (2 * r) (p - 1)
  set L := (p - 1) / g
  set A : Polynomial (ZMod p) := halfBlockPoly p r
  set B : Polynomial (ZMod p) := (1 - (-X) ^ L) ^ (g / 2)
  have hg_even : 2 ∣ g := by
    refine Nat.dvd_gcd (dvd_mul_right 2 r) ?_
    exact ⟨(p - 1) / 2, by omega⟩
  have hsq : A ^ 2 = B ^ 2 := by
    have hA2 : A ^ 2 = ∏ k ∈ Finset.range (p - 1), linFactor p r (k + 1) :=
      (prod_linFactor_range_pred p r hp_mod).symm
    have hB2 : B ^ 2 = (1 - (-X) ^ L) ^ g := by
      dsimp [B]
      rw [← pow_mul, Nat.div_mul_cancel hg_even]
    rw [hA2, hB2]
    exact prod_units_evenPow p r
  have hmul : (A - B) * (A + B) = 0 := by
    calc
      (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_right (2 * r) (p - 1)
    have hgL : g * L = p - 1 := Nat.mul_div_cancel' hg_dvd
    have hL_ne : L ≠ 0 := by
      intro h0
      have hmul0 : g * 0 = p - 1 := h0 ▸ hgL
      have hp2 := hp.two_le
      omega
    have hevalA : A.eval 0 = 1 := by
      simp [A, halfBlockPoly, linFactor, Polynomial.eval_prod]
    have hevalB : B.eval 0 = 1 := by
      simp [B, zero_pow hL_ne]
    have h0 := congrArg (Polynomial.eval 0) hadd
    rw [Polynomial.eval_add, hevalA, hevalB, Polynomial.eval_zero] at h0
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by norm_num at h0 ⊢; exact h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    have hge2 : 2 ≤ p := hp.two_le
    omega

/-! ### Lemma 2 and Coefficient Divisibility Corollaries -/

/-- **Lemma 2 (`evenPowGenPolyMod_eq`):** For any odd prime `p`, `r ≥ 1`, `a ≥ 1`, odd `q`,
and `2n + 1 = q * p^a`, with `g = gcd(2r, p - 1)` and `L = (p - 1) / g`,
`evenPowGenPolyMod p r n = (1 - (-X)^(L * p^(a - 1)))^(q * (g / 2))` in `(ZMod p)[X]`. -/
theorem evenPowGenPolyMod_eq (p r a q n : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hq_odd : Odd q) (hn : 2 * n + 1 = q * p ^ a) :
    evenPowGenPolyMod p r n =
      (1 - (-Polynomial.X : Polynomial (ZMod p)) ^
        (((p - 1) / Nat.gcd (2 * r) (p - 1)) * p ^ (a - 1))) ^
          (q * (Nat.gcd (2 * r) (p - 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hp_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
  have hp_odd_nat : Odd p := Nat.odd_iff.mpr hp_mod
  have hQ_odd : Odd (q * p ^ (a - 1)) := hq_odd.mul hp_odd_nat.pow
  rcases hQ_odd with ⟨t, ht⟩
  have hpa : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
  have hp2 : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hlin : 2 * (t * p + (p - 1) / 2) + 1 = 2 * n + 1 := by
    calc
      2 * (t * p + (p - 1) / 2) + 1
        = 2 * t * p + (2 * ((p - 1) / 2) + 1) := by ring
      _ = 2 * t * p + p := by rw [hp2]
      _ = (2 * t + 1) * p := by ring
      _ = q * (p ^ (a - 1) * p) := by rw [← ht, mul_assoc]
      _ = q * p ^ a := by rw [← hpa]
      _ = 2 * n + 1 := hn.symm
  have hn_eq : n = t * p + (p - 1) / 2 := by omega
  rw [hn_eq, evenPowGenPolyMod_blocks p r t hp_mod hr, halfBlockPoly_eq p r hp_odd]
  set g := Nat.gcd (2 * r) (p - 1)
  set L := (p - 1) / g
  have hexp : (g / 2) * (2 * t + 1) = p ^ (a - 1) * (q * (g / 2)) := by
    rw [← ht]
    ring
  rw [← pow_mul, hexp, pow_mul]
  congr 1
  rw [sub_pow_char_pow, one_pow, ← pow_mul]

private lemma coeff_eq_zero_of_not_dvd_mul {R : Type*} [Semiring R] {P Q : Polynomial R}
    {M : ℕ} (hP : ∀ i : ℕ, ¬ (M ∣ i) → P.coeff i = 0)
    (hQ : ∀ j : ℕ, ¬ (M ∣ j) → Q.coeff j = 0) :
    ∀ k : ℕ, ¬ (M ∣ k) → (P * Q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases h1 : M ∣ ij.1
  · have h2 : ¬ (M ∣ ij.2) := fun hd2 => hk (hij ▸ Nat.dvd_add h1 hd2)
    rw [hQ ij.2 h2, mul_zero]
  · rw [hP ij.1 h1, zero_mul]

private lemma coeff_one_sub_neg_X_pow_pow_eq_zero {R : Type*} [CommRing R] (M m k : ℕ)
    (hk : ¬ (M ∣ k)) : ((1 - (-Polynomial.X : Polynomial R) ^ M) ^ m).coeff k = 0 := by
  have hbase : ∀ i : ℕ, ¬ (M ∣ i) →
      (1 - (-Polynomial.X : Polynomial R) ^ M).coeff i = 0 := by
    intro i hi
    have hi0 : i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero M)
    have hiM : i ≠ M := fun hM => hi (hM ▸ dvd_rfl)
    have hneg : (-Polynomial.X : Polynomial R) ^ M = C ((-1 : R) ^ M) * X ^ M := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← map_pow]
    rw [hneg, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
    simp [hi0, hiM]
  induction m generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero M)
    simp [Polynomial.coeff_one, hk0]
  | succ m ih =>
    rw [pow_succ]
    exact coeff_eq_zero_of_not_dvd_mul (fun i hi => ih i hi) hbase k hk

/-- **Corollary 1 (`coeff_evenPowGenPolyInt_dvd_of_not_dvd`):** Under Lemma 2's hypotheses,
if `L * p^(a - 1)` does not divide `k`, then `p` divides `[X^k] evenPowGenPolyInt r n`. -/
theorem coeff_evenPowGenPolyInt_dvd_of_not_dvd (p r a q n k : ℕ) [Fact p.Prime]
    (hp_odd : p ≠ 2) (hr : 1 ≤ r) (ha : 1 ≤ a) (hq_odd : Odd q)
    (hn : 2 * n + 1 = q * p ^ a)
    (hk : ¬ (((p - 1) / Nat.gcd (2 * r) (p - 1)) * p ^ (a - 1) ∣ k)) :
    (p : ℤ) ∣ (evenPowGenPolyInt r n).coeff k := by
  rw [dvd_coeff_evenPowGenPolyInt_iff,
    evenPowGenPolyMod_eq p r a q n hp_odd hr ha hq_odd hn]
  exact coeff_one_sub_neg_X_pow_pow_eq_zero _ _ k hk

/-- **Corollary 2 (`coeff_evenPowGenPolyInt_dvd_of_q3_L1`):** When `a = 1`, `q = 3`, `5 ≤ p`,
`2n + 1 = 3p`, and `L = (p - 1) / gcd(2r, p - 1) = 1`, pure degree bounds on
`(1 + X^p) * (1 + X)^((p - 3) / 2)` show `p ∣ [X^k] evenPowGenPolyInt r n` for every
`(p + 1) / 2 ≤ k ≤ p - 1` without Lucas's theorem. -/
theorem coeff_evenPowGenPolyInt_dvd_of_q3_L1 (p r n k : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hn : 2 * n + 1 = 3 * p)
    (hL : (p - 1) / Nat.gcd (2 * r) (p - 1) = 1)
    (hk_lo : (p + 1) / 2 ≤ k) (hk_hi : k ≤ p - 1) :
    (p : ℤ) ∣ (evenPowGenPolyInt r n).coeff k := by
  have hp : p.Prime := Fact.out
  have hp_odd : p ≠ 2 := by omega
  have hq3 : Odd 3 := ⟨1, by ring⟩
  have hn1 : 2 * n + 1 = 3 * p ^ 1 := by simpa using hn
  set g := Nat.gcd (2 * r) (p - 1)
  have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_right (2 * r) (p - 1)
  have hg_eq : g = p - 1 := by
    have hgL : g * ((p - 1) / g) = p - 1 := Nat.mul_div_cancel' hg_dvd
    rw [hL, mul_one] at hgL
    exact hgL
  rw [dvd_coeff_evenPowGenPolyInt_iff,
    evenPowGenPolyMod_eq p r 1 3 n hp_odd hr (le_refl 1) hq3 hn1]
  have hbase : (1 - (-X : Polynomial (ZMod p)) ^ (((p - 1) / g) * p ^ (1 - 1))) = 1 + X := by
    rw [hL]
    simp [sub_neg_eq_add]
  have hexp : 3 * (g / 2) = p + (p - 3) / 2 := by
    have hp_mod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    rw [hg_eq]
    omega
  rw [hbase, hexp, pow_add]
  have hchar : ((1 + X : Polynomial (ZMod p)) ^ p) = 1 + X ^ p := by
    have h1 := add_pow_char_pow (1 : Polynomial (ZMod p)) X p 1
    simpa only [pow_one, one_pow] using h1
  set Q : Polynomial (ZMod p) := (1 + X) ^ ((p - 3) / 2)
  rw [hchar, add_mul, one_mul, Polynomial.coeff_add]
  have hdegQ : Q.natDegree ≤ (p - 3) / 2 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have hdeg1X : (1 + X : Polynomial (ZMod p)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le 1 X).trans ?_
      simp
    exact (Nat.mul_le_mul_left _ hdeg1X).trans (by omega)
  have hQ_zero : Q.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hXpQ_zero : (X ^ p * Q).coeff k = 0 := by
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    have hij1_ne : ij.1 ≠ p := by omega
    rw [Polynomial.coeff_X_pow]
    simp [hij1_ne]
  rw [hQ_zero, hXpQ_zero, add_zero]

/-- **Corollary 3 (`evenPowGenPolyMod_prime_r1`):** When `2n + 1 = p` is an odd prime,
`evenPowGenPolyMod p 1 n = 1 - (-X)^n` in `(ZMod p)[X]` (equivalent to the prime
square-coefficient congruences of Sun, arXiv:2108.07723v7, Lemma 2.2, eq. (2.5), and
Ma-Zhang, doi:10.5281/zenodo.24484829, Corollary 8). -/
theorem evenPowGenPolyMod_prime_r1 (p n : ℕ) [Fact p.Prime] (hp_eq : 2 * n + 1 = p) :
    evenPowGenPolyMod p 1 n = 1 - (-Polynomial.X : Polynomial (ZMod p)) ^ n := by
  have hp_odd : p ≠ 2 := by omega
  have hq1 : Odd 1 := ⟨0, by ring⟩
  have hn_pow : 2 * n + 1 = 1 * p ^ 1 := by simp [hp_eq]
  rw [evenPowGenPolyMod_eq p 1 1 1 n hp_odd (le_refl 1) (le_refl 1) hq1 hn_pow]
  have hgcd : Nat.gcd (2 * 1) (p - 1) = 2 := by
    have hp_sub : p - 1 = 2 * n := by omega
    rw [hp_sub]
    simp
  have hL : (p - 1) / Nat.gcd (2 * 1) (p - 1) = n := by
    rw [hgcd]
    omega
  rw [hL, hgcd]
  simp

/-- Intermediate coefficients `1 ≤ k ≤ n - 1` of `evenPowGenPolyInt 1 n` vanish modulo
any odd prime `p = 2n + 1` (Sun, arXiv:2108.07723v7, Lemma 2.2, eq. (2.5)). -/
theorem coeff_evenPowGenPolyInt_prime_r1_dvd (p n k : ℕ) [Fact p.Prime]
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ n - 1) (hp_eq : 2 * n + 1 = p) :
    (p : ℤ) ∣ (evenPowGenPolyInt 1 n).coeff k := by
  rw [dvd_coeff_evenPowGenPolyInt_iff, evenPowGenPolyMod_prime_r1 p n hp_eq,
    ← pow_one (1 - (-Polynomial.X : Polynomial (ZMod p)) ^ n)]
  have hnot_dvd : ¬ (n ∣ k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact coeff_one_sub_neg_X_pow_pow_eq_zero n 1 k hnot_dvd

end OeisA278847
