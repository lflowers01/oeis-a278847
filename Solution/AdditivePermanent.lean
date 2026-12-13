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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Additive Matrix Permanent Expansion for OEIS A278847

This module proves the commutative-ring permanent expansion for additive matrices
`M_{i,j} = x_i + y_j`, specializes it via homogeneity to the generalized even-power matrix
`evenPowMatrix r d n` (`(i.1 + 1)^(2r) + d * (j.1 + 1)^(2r)`), and evaluates the endpoint
coefficients of the integer generating polynomial `evenPowGenPolyInt r n`.

## Mathematical attribution

* Rank-two permanent expansion for real matrices `[1 + u_i * v_j]` and subset-image
  permutation-counting antecedent: A. W. Marcus, *A Determinantal Identity for the Permanent
  of a Rank 2 Matrix*, arXiv:2108.02528v1 (Aug 5, 2021), Lemma 4.
* Weighted half-order square-sum subset-image expansion with factorial weights
  `k!((p - 1)/2 - k)!` and intermediate symmetric-coefficient products for
  `per [j^2 + d * k^2]_{1 ≤ j,k ≤ (p - 1)/2}`: Z.-W. Sun, *Arithmetic properties of some
  permanents*, arXiv:2108.07723v7 (Jun 6, 2022), proof of Theorem 1.2(ii), eq. (1.9), p. 11.
* Commutative-ring additive permanent formula `per [x_i + y_j] = ∑_{k=0}^n k!(n - k)! e_k(x)
  e_{n-k}(y)`: H. Ma and W. Zhang, doi:10.5281/zenodo.24484829 (concept
  doi:10.5281/zenodo.24484828, v1 Nov 17, 2026; v2 Nov 23, 2026), Lemma 1; specialization to
  `x_i = y_i = i^2` in OEIS A278847 (`FORMULA`) recorded by V. Jovovic (Oct 25, 2026).
* Subset-image permutation counting formalized independently here via direct restriction to
  `Perm {x // x ∈ s} × Perm {x // x ∈ sᶜ}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Equiv

namespace OeisA278847

private theorem coeff_prod_one_add_C_mul_X {α : Type*} [DecidableEq α]
    {R : Type*} [CommRing R] (u : Finset α) (f : α → R) (k : ℕ) :
    (∏ i ∈ u, (1 + Polynomial.C (f i) * Polynomial.X)).coeff k =
      ∑ s ∈ u.powersetCard k, ∏ i ∈ s, f i := by
  have hexp :
      (∏ i ∈ u, (1 + Polynomial.C (f i) * Polynomial.X)) =
        ∑ s ∈ u.powerset, Polynomial.C (∏ i ∈ s, f i) * Polynomial.X ^ s.card := by
    calc
      (∏ i ∈ u, (1 + Polynomial.C (f i) * Polynomial.X))
          = ∏ i ∈ u, (Polynomial.C (f i) * Polynomial.X + 1) := by
            refine Finset.prod_congr rfl fun i _ => add_comm _ _
      _ = ∑ s ∈ u.powerset,
            (∏ i ∈ s, (Polynomial.C (f i) * Polynomial.X)) *
              (∏ _i ∈ u \ s, (1 : Polynomial R)) :=
            Finset.prod_add (fun i => Polynomial.C (f i) * Polynomial.X) (fun _ => 1) u
      _ = ∑ s ∈ u.powerset, Polynomial.C (∏ i ∈ s, f i) * Polynomial.X ^ s.card := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
              ← map_prod Polynomial.C f s, Finset.prod_const]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_ne s.card k with h | h
  · simp [h]
  · have h' : k ≠ s.card := h.symm
    simp [h, h']

private def sumComplFinset {α : Type*} [DecidableEq α] [Fintype α] (s : Finset α) :
    {x : α // x ∈ s} ⊕ {x : α // x ∈ sᶜ} ≃ α where
  toFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  invFun x := if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · have hnx : x ∉ s := Finset.mem_compl.mp hx
      simp [hnx]
  right_inv x := by by_cases hx : x ∈ s <;> simp [hx]

private theorem apply_mem_of_image_eq {n : ℕ} {s t : Finset (Fin n)} {σ : Perm (Fin n)}
    (hσ : s.image σ = t) {x : Fin n} (hx : x ∈ s) : σ x ∈ t := by
  rw [← hσ]
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

private theorem symm_mem_of_image_eq {n : ℕ} {s t : Finset (Fin n)} {σ : Perm (Fin n)}
    (hσ : s.image σ = t) {y : Fin n} (hy : y ∈ t) : σ.symm y ∈ s := by
  rw [← hσ] at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  rwa [σ.symm_apply_apply]

private def restrictImageEquiv {n : ℕ} {s t : Finset (Fin n)} (σ : Perm (Fin n))
    (hσ : s.image σ = t) : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} where
  toFun x := ⟨σ x.1, apply_mem_of_image_eq hσ x.2⟩
  invFun y := ⟨σ.symm y.1, symm_mem_of_image_eq hσ y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)

private def restrictComplEquiv {n : ℕ} {s t : Finset (Fin n)} (σ : Perm (Fin n))
    (hσ : s.image σ = t) : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ} where
  toFun x := ⟨σ x.1, Finset.mem_compl.mpr fun ht =>
    Finset.mem_compl.mp x.2 (by
      have h := symm_mem_of_image_eq hσ ht
      rwa [σ.symm_apply_apply] at h)⟩
  invFun y := ⟨σ.symm y.1, Finset.mem_compl.mpr fun hs =>
    Finset.mem_compl.mp y.2 (by
      have h := apply_mem_of_image_eq hσ hs
      rwa [σ.apply_symm_apply] at h)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)

private def glueSubtypesPerm {n : ℕ} (s t : Finset (Fin n))
    (f₁ : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t})
    (f₂ : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ}) : Perm (Fin n) :=
  ((sumComplFinset s).symm.trans (Equiv.sumCongr f₁ f₂)).trans (sumComplFinset t)

private theorem glueSubtypesPerm_apply_mem {n : ℕ} (s t : Finset (Fin n))
    (f₁ : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t})
    (f₂ : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ})
    {x : Fin n} (hx : x ∈ s) :
    glueSubtypesPerm s t f₁ f₂ x = (f₁ ⟨x, hx⟩).1 := by
  simp [glueSubtypesPerm, sumComplFinset, hx]

private theorem glueSubtypesPerm_apply_not_mem {n : ℕ} (s t : Finset (Fin n))
    (f₁ : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t})
    (f₂ : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ})
    {x : Fin n} (hx : x ∉ s) :
    glueSubtypesPerm s t f₁ f₂ x = (f₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 := by
  simp [glueSubtypesPerm, sumComplFinset, hx]

private theorem image_glueSubtypesPerm {n : ℕ} (s t : Finset (Fin n))
    (f₁ : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t})
    (f₂ : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ}) :
    s.image (glueSubtypesPerm s t f₁ f₂) = t := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [glueSubtypesPerm_apply_mem s t f₁ f₂ hx]
    exact (f₁ ⟨x, hx⟩).2
  · intro hy
    let x := f₁.symm ⟨y, hy⟩
    refine Finset.mem_image.mpr ⟨x.1, x.2, ?_⟩
    rw [glueSubtypesPerm_apply_mem s t f₁ f₂ x.2]
    exact congrArg Subtype.val (f₁.apply_symm_apply ⟨y, hy⟩)

private theorem card_perm_image_eq {n : ℕ} (s t : Finset (Fin n)) (hst : s.card = t.card) :
    (Finset.univ.filter fun σ : Perm (Fin n) => s.image σ = t).card =
      s.card.factorial * (n - s.card).factorial := by
  classical
  have hsc_card : (sᶜ).card = n - s.card := by
    simpa using Finset.card_compl s
  have htc_card : (tᶜ).card = n - s.card := by
    rw [Finset.card_compl, Fintype.card_fin, ← hst]
  let e₁ : {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} := s.equivOfCardEq hst
  let e₂ : {x : Fin n // x ∈ sᶜ} ≃ {y : Fin n // y ∈ tᶜ} :=
    (sᶜ).equivOfCardEq (hsc_card.trans htc_card.symm)
  let splitEquiv : {σ : Perm (Fin n) // s.image σ = t} ≃
      Perm {x : Fin n // x ∈ s} × Perm {x : Fin n // x ∈ sᶜ} :=
    { toFun := fun σ =>
        ((restrictImageEquiv σ.1 σ.2).trans e₁.symm,
         (restrictComplEquiv σ.1 σ.2).trans e₂.symm)
      invFun := fun p =>
        ⟨glueSubtypesPerm s t (p.1.trans e₁) (p.2.trans e₂),
         image_glueSubtypesPerm s t (p.1.trans e₁) (p.2.trans e₂)⟩
      left_inv := fun σ => by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ s
        · rw [glueSubtypesPerm_apply_mem s t _ _ hx,
            Equiv.trans_apply, Equiv.trans_apply, e₁.apply_symm_apply]
          rfl
        · rw [glueSubtypesPerm_apply_not_mem s t _ _ hx,
            Equiv.trans_apply, Equiv.trans_apply, e₂.apply_symm_apply]
          rfl
      right_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (Equiv.ext fun ⟨x, hx⟩ => ?_) (Equiv.ext fun ⟨x, hx⟩ => ?_)
        · apply e₁.injective
          rw [Equiv.trans_apply, e₁.apply_symm_apply]
          apply Subtype.ext
          exact glueSubtypesPerm_apply_mem s t (p₁.trans e₁) (p₂.trans e₂) hx
        · apply e₂.injective
          rw [Equiv.trans_apply, e₂.apply_symm_apply]
          apply Subtype.ext
          have hnx : x ∉ s := Finset.mem_compl.mp hx
          exact glueSubtypesPerm_apply_not_mem s t (p₁.trans e₁) (p₂.trans e₂) hnx }
  calc
    (Finset.univ.filter fun σ : Perm (Fin n) => s.image σ = t).card
        = Fintype.card {σ : Perm (Fin n) // s.image σ = t} := by
            simp [Fintype.card_subtype]
    _ = Fintype.card (Perm {x : Fin n // x ∈ s} × Perm {x : Fin n // x ∈ sᶜ}) :=
          Fintype.card_congr splitEquiv
    _ = s.card.factorial * (n - s.card).factorial := by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
            Fintype.card_coe, Fintype.card_coe, hsc_card]

/-- Universe- and `CommRing`-polymorphic permanent expansion for additive matrices
`M_{i,j} = x_i + y_j` (Ma-Zhang, Lemma 1; antecedents in Marcus, Lemma 4, and Sun,
arXiv:2108.07723v7, proof of Theorem 1.2(ii), p. 11). -/
theorem permanent_add_eq_sum_coeff {R : Type*} [CommRing R] (n : ℕ) (x y : Fin n → R) :
    (Matrix.of fun i j : Fin n => x i + y j).permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial * (n - k).factorial : ℕ) : R) *
          (∏ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X)).coeff k *
          (∏ j : Fin n, (1 + Polynomial.C (y j) * Polynomial.X)).coeff (n - k) := by
  classical
  have hexpand : ∀ σ : Perm (Fin n),
      (∏ i : Fin n, (x (σ i) + y i)) =
        ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ u, x (σ i)) * (∏ i ∈ uᶜ, y i) := by
    intro σ
    simpa [Finset.sdiff_eq_inter_compl] using
      (Finset.prod_add (fun i : Fin n => x (σ i)) y (Finset.univ : Finset (Fin n)))
  have hperm :
      (Matrix.of fun i j : Fin n => x i + y j).permanent =
        ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∑ σ : Perm (Fin n), ∏ i ∈ u, x (σ i)) * (∏ i ∈ uᶜ, y i) := by
    calc
      (Matrix.of fun i j : Fin n => x i + y j).permanent
          = ∑ σ : Perm (Fin n),
              ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
                (∏ i ∈ u, x (σ i)) * (∏ i ∈ uᶜ, y i) := by
              simp [Matrix.permanent, hexpand]
      _ = ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∑ σ : Perm (Fin n), ∏ i ∈ u, x (σ i)) * (∏ i ∈ uᶜ, y i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
  have hinner : ∀ u : Finset (Fin n),
      (∑ σ : Perm (Fin n), ∏ i ∈ u, x (σ i)) =
        ((u.card.factorial * (n - u.card).factorial : ℕ) : R) *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard u.card, ∏ i ∈ s, x i := by
    intro u
    have hpart :
        (∑ σ : Perm (Fin n), ∏ i ∈ u, x (σ i)) =
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard u.card,
            ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => u.image σ = s),
              ∏ i ∈ u, x (σ i) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro σ _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_image_of_injective u σ.injective⟩
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hscard : u.card = s.card := (Finset.mem_powersetCard.mp hs).2.symm
    have hprod_eq : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => u.image σ = s),
        (∏ i ∈ u, x (σ i)) = ∏ j ∈ s, x j := by
      intro σ hσ
      have himg : u.image σ = s := (Finset.mem_filter.mp hσ).2
      rw [← himg, Finset.prod_image σ.injective.injOn]
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, card_perm_image_eq u s hscard,
      nsmul_eq_mul]
  rw [hperm]
  simp_rw [hinner]
  have hmap : ∀ u ∈ (Finset.univ : Finset (Fin n)).powerset, u.card ∈ Finset.range (n + 1) := by
    intro u _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ u))
  have hfib :
      (∑ u ∈ (Finset.univ : Finset (Fin n)).powerset,
        (((u.card.factorial * (n - u.card).factorial : ℕ) : R) *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard u.card, ∏ i ∈ s, x i) *
          (∏ i ∈ uᶜ, y i)) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (((u.card.factorial * (n - u.card).factorial : ℕ) : R) *
            ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard u.card, ∏ i ∈ s, x i) *
            (∏ i ∈ uᶜ, y i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.powersetCard_eq_filter]
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst :
      (∑ u ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (((u.card.factorial * (n - u.card).factorial : ℕ) : R) *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard u.card, ∏ i ∈ s, x i) *
          (∏ i ∈ uᶜ, y i)) =
      (((k.factorial * (n - k).factorial : ℕ) : R) *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i) *
        (∑ u ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ uᶜ, y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huc : u.card = k := (Finset.mem_powersetCard.mp hu).2
    rw [huc]
  have hcompl :
      (∑ u ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ uᶜ, y i) =
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), ∏ j ∈ t, y j := by
    refine Finset.sum_bij (fun u _ => uᶜ) ?_ ?_ ?_ ?_
    · intro u hu
      have huc : u.card = k := (Finset.mem_powersetCard.mp hu).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, huc]
    · intro u₁ _ u₂ _ hEq
      exact compl_inj_iff.mp hEq
    · intro t ht
      have htc : t.card = n - k := (Finset.mem_powersetCard.mp ht).2
      refine ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl t⟩
      rw [Finset.card_compl, Fintype.card_fin, htc, Nat.sub_sub_self hkle]
    · intro _ _
      rfl
  rw [hconst, hcompl,
    coeff_prod_one_add_C_mul_X (Finset.univ : Finset (Fin n)) x k,
    coeff_prod_one_add_C_mul_X (Finset.univ : Finset (Fin n)) y (n - k)]

/-- The `n × n` generalized even-power additive matrix with `(i, j)`-entry
`(i.1 + 1)^(2r) + d * (j.1 + 1)^(2r)`, where zero-based `Fin n` is shifted by `1` to
model `{1, ..., n}`. -/
def evenPowMatrix (r : ℕ) (d : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((i.1 + 1 : ℤ) ^ (2 * r)) + d * ((j.1 + 1 : ℤ) ^ (2 * r))

/-- Integer generating polynomial `∏_{j=0}^{n-1} (1 + (j + 1)^(2r) X)` whose coefficients are
the elementary symmetric polynomials of the indexed list `(1^(2r), 2^(2r), ..., n^(2r))`
(retaining all `n` entries with multiplicity, such as `(1, ..., 1)` when `r = 0`). -/
noncomputable def evenPowGenPolyInt (r n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 + Polynomial.C (((j + 1 : ℕ) : ℤ) ^ (2 * r)) * Polynomial.X)

private theorem prod_univ_evenPow_eq (r : ℕ) (d : ℤ) (n : ℕ) (m : ℕ) :
    (∏ j : Fin n, (1 + Polynomial.C (d * ((j.1 + 1 : ℤ) ^ (2 * r))) * Polynomial.X)).coeff m =
      d ^ m * (evenPowGenPolyInt r n).coeff m := by
  have hfin :
      (∏ j : Fin n, (1 + Polynomial.C (d * ((j.1 + 1 : ℤ) ^ (2 * r))) * Polynomial.X)) =
        ∏ j ∈ Finset.range n,
          (1 + Polynomial.C (d * (((j + 1 : ℕ) : ℤ) ^ (2 * r))) * Polynomial.X) := by
    have hcast : ∀ j : Fin n,
        (1 + Polynomial.C (d * ((j.1 + 1 : ℤ) ^ (2 * r))) * Polynomial.X) =
          (fun t : ℕ =>
            1 + Polynomial.C (d * (((t + 1 : ℕ) : ℤ) ^ (2 * r))) * Polynomial.X) j.1 := by
      intro j
      push_cast
      rfl
    simp_rw [hcast]
    exact Fin.prod_univ_eq_prod_range
      (fun t : ℕ => 1 + Polynomial.C (d * (((t + 1 : ℕ) : ℤ) ^ (2 * r))) * Polynomial.X) n
  rw [hfin, evenPowGenPolyInt,
    coeff_prod_one_add_C_mul_X (Finset.range n)
      (fun j => d * (((j + 1 : ℕ) : ℤ) ^ (2 * r))) m,
    coeff_prod_one_add_C_mul_X (Finset.range n)
      (fun j => (((j + 1 : ℕ) : ℤ) ^ (2 * r))) m,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hsc]

/-- Specialization of `permanent_add_eq_sum_coeff` to `evenPowMatrix r d n`, factoring out
`d ^ (n - k)` homogeneously for all `d : ℤ` (including `d = 0`; for `r = 1`, compare Sun,
arXiv:2108.07723v7, proof of Theorem 1.2(ii), eq. (1.9), p. 11). -/
theorem evenPowMatrix_permanent_eq_sum (r : ℕ) (d : ℤ) (n : ℕ) :
    (evenPowMatrix r d n).permanent =
      ∑ k ∈ Finset.range (n + 1),
        d ^ (n - k) *
          (((k.factorial * (n - k).factorial : ℕ) : ℤ) *
            (evenPowGenPolyInt r n).coeff k *
            (evenPowGenPolyInt r n).coeff (n - k)) := by
  rw [evenPowMatrix, permanent_add_eq_sum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx :
      (∏ i : Fin n, (1 + Polynomial.C ((i.1 + 1 : ℤ) ^ (2 * r)) * Polynomial.X)).coeff k =
        (evenPowGenPolyInt r n).coeff k := by
    simpa only [one_mul, one_pow] using prod_univ_evenPow_eq r 1 n k
  have hy := prod_univ_evenPow_eq r d n (n - k)
  rw [hx, hy]
  ring

/-- Constant term of `evenPowGenPolyInt r n`. -/
theorem coeff_evenPowGenPolyInt_zero (r n : ℕ) :
    (evenPowGenPolyInt r n).coeff 0 = 1 := by
  rw [evenPowGenPolyInt, coeff_prod_one_add_C_mul_X, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.prod_empty]

/-- Top-degree (`n`-th) coefficient of `evenPowGenPolyInt r n`, equal to `(n!)^(2r)`. -/
theorem coeff_evenPowGenPolyInt_self (r n : ℕ) :
    (evenPowGenPolyInt r n).coeff n = ((n.factorial : ℤ) ^ (2 * r)) := by
  have hps : (Finset.range n).powersetCard n = {Finset.range n} := by
    simpa only [Finset.card_range] using Finset.powersetCard_self (Finset.range n)
  rw [evenPowGenPolyInt, coeff_prod_one_add_C_mul_X, hps, Finset.sum_singleton,
    Finset.prod_pow, ← Nat.cast_prod, Nat.factorial_eq_prod_range_add_one]

end OeisA278847
