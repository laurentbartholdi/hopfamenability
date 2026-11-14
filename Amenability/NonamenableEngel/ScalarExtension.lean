/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Construction
import Amenability.EngelCoefficients
import Amenability.LieDerivationLocalNilpotence
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Engel identities after arbitrary scalar extension -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K]

def scalarFreeMap : FreeLie →ₗ⁅ℚ⁆ K ⊗[ℚ] ConstructedLie where
  toLinearMap := (TensorProduct.mk ℚ K ConstructedLie 1).comp
    (LieIdeal.quotientMkLieHom engelIdeal).toLinearMap
  map_lie' := by
    intro x y
    change (1 : K) ⊗ₜ[ℚ] (LieIdeal.quotientMkLieHom engelIdeal) ⁅x, y⁆ =
      ⁅(1 : K) ⊗ₜ[ℚ] (LieIdeal.quotientMkLieHom engelIdeal) x,
        (1 : K) ⊗ₜ[ℚ] (LieIdeal.quotientMkLieHom engelIdeal) y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LieHom.map_lie]

@[simp]
theorem scalarFreeMap_apply (x : FreeLie) :
    scalarFreeMap K x = (1 : K) ⊗ₜ[ℚ] LieIdeal.quotientMkLieHom engelIdeal x := rfl

theorem scalar_coefficient_eq_zero (n : ℕ) (i : Fin 4) (a : StageMultiindex n) :
    adCoefficient (fun j => scalarFreeMap K (stageBasis n j)) (engelExponent n) a.val
      ((1 : K) ⊗ₜ[ℚ] generator i) = 0 := by
  change adCoefficient (fun j => scalarFreeMap K (stageBasis n j)) (engelExponent n) a.val
    (scalarFreeMap K (FreeLieAlgebra.of ℚ i)) = 0
  rw [← map_adCoefficient (scalarFreeMap K)]
  change scalarFreeMap K (engelRelator ⟨n, i, a⟩) = 0
  simp only [scalarFreeMap_apply, engelRelator_eq_zero, TensorProduct.tmul_zero]

theorem stage_ad_kills_generators (n : ℕ) (t : Fin (n + 1) → K) (i : Fin 4) :
    ((fun z => ⁅∑ j, t j • scalarFreeMap K (stageBasis n j), z⁆)^[engelExponent n])
      ((1 : K) ⊗ₜ[ℚ] generator i) = 0 := by
  rw [iterate_ad_sum_eq_coefficients]
  apply Finset.sum_eq_zero
  intro a _
  rw [scalar_coefficient_eq_zero, smul_zero]

omit [Algebra ℚ K] in
private theorem exists_prefix_image {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (b : Module.Basis ℕ K V) (f : V →ₗ[K] W)
    (hf : Function.Surjective f) (w : W) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → K, w = ∑ j, t j • f (b j.val) := by
  classical
  obtain ⟨v, rfl⟩ := hf w
  let c := b.repr v
  let n := c.support.sup id
  have hsum : c.sum (fun j a => a • f (b j)) = f v := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] using
      congrArg f (b.linearCombination_repr v)
  refine ⟨n, fun j => c j.val, ?_⟩
  rw [← hsum]
  change c.sum (fun j a => a • f (b j)) =
    ∑ j : Fin (n + 1), (fun l : ℕ => c l • f (b l)) j.val
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => c l • f (b l)) (n + 1)]
  apply Finsupp.sum_of_support_subset
  · intro j hj
    apply Finset.mem_range.mpr
    have hjn : j ≤ n := Finset.le_sup (f := id) hj
    omega
  · intro j _
    exact zero_smul _ _

theorem scalar_exists_stage (a : K ⊗[ℚ] ConstructedLie) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → K, a = ∑ j, t j • scalarFreeMap K (stageBasis n j) := by
  let q := LieIdeal.quotientMkLieHom engelIdeal
  have hq := LinearMap.baseChange_surjective K (g := q.toLinearMap)
    (LieIdeal.quotientMkLieHom_surjective engelIdeal)
  obtain ⟨n, t, ht⟩ := exists_prefix_image K (freeBasis.baseChange K)
    (q.toLinearMap.baseChange K) hq a
  refine ⟨n, t, ?_⟩
  simpa only [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, one_smul,
    LieHom.coe_toLinearMap, scalarFreeMap_apply, stageBasis, q] using ht

theorem scalar_generator_lieSpan :
    LieSubalgebra.lieSpan K (K ⊗[ℚ] ConstructedLie)
      (Set.range (fun i : Fin 4 => (1 : K) ⊗ₜ[ℚ] generator i)) = ⊤ := by
  let S := LieSubalgebra.lieSpan K (K ⊗[ℚ] ConstructedLie)
    (Set.range (fun i : Fin 4 => (1 : K) ⊗ₜ[ℚ] generator i))
  let T : LieSubalgebra ℚ FreeLie :=
    { toSubmodule := (S.toSubmodule.restrictScalars ℚ).comap (scalarFreeMap K).toLinearMap
      lie_mem' := by
        intro x y hx hy
        change scalarFreeMap K ⁅x, y⁆ ∈ S
        rw [LieHom.map_lie]
        exact S.lie_mem hx hy }
  have hT : (⊤ : LieSubalgebra ℚ FreeLie) ≤ T := by
    rw [← FreeLieAlgebra.lieSpan_generators]
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    change (1 : K) ⊗ₜ[ℚ] generator i ∈ S
    exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  apply top_unique
  intro z hzTop
  clear hzTop
  change z ∈ S
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul a x =>
    obtain ⟨y, rfl⟩ := LieIdeal.quotientMkLieHom_surjective engelIdeal x
    have hy : scalarFreeMap K y ∈ S := hT (LieSubalgebra.mem_top y)
    simpa only [scalarFreeMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      S.smul_mem a hy
  | add z w hz hw => exact S.add_mem hz hw

theorem constructed_ad_locallyNilpotent (a b : K ⊗[ℚ] ConstructedLie) :
    ∃ n : ℕ, ((fun z => ⁅a, z⁆)^[n]) b = 0 := by
  let D := LieDerivation.ad K (K ⊗[ℚ] ConstructedLie) a
  have hD : (D : (K ⊗[ℚ] ConstructedLie) → K ⊗[ℚ] ConstructedLie) = fun z => ⁅a, z⁆ := by
    funext z
    simp [D]
  have hgen : ∀ x ∈ Set.range (fun i : Fin 4 => (1 : K) ⊗ₜ[ℚ] generator i),
      ∃ n : ℕ, D^[n] x = 0 := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, t, ha⟩ := scalar_exists_stage K a
    refine ⟨engelExponent n, ?_⟩
    rw [hD, ha]
    exact stage_ad_kills_generators K n t i
  have h := D.locallyNilpotent_of_generators _ (scalar_generator_lieSpan K) hgen b
  rwa [hD] at h

theorem constructed_no_free_pair
    (f : FreeLieAlgebra K (Fin 2) →ₗ⁅K⁆ K ⊗[ℚ] ConstructedLie) : ¬ Function.Injective f :=
  FreeLieAlgebra.not_injective_of_ad_locallyNilpotent K (constructed_ad_locallyNilpotent K) f

end

end HopfAmenability.NonamenableEngel
