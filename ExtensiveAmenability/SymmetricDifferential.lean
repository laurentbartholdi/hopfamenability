/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricHopfAction
public import ExtensiveAmenability.HopfTensorModuleAlgebra
public import ExtensiveAmenability.FiniteImageDimension
public import Amenability.TensorContraction
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # The universal differential of a symmetric algebra

The construction uses the square-zero extension, so it works over every
field and does not divide by homogeneous degrees.
-/

@[expose] public section

open TensorProduct

namespace HopfAmenability

noncomputable section

universe u v

variable {k : Type u} {M : Type v}
variable [Field k] [AddCommGroup M] [Module k M]

local notation "R" => SymmetricAlgebra k M
local notation "Ω" => R ⊗[k] M

/-- The first-order Taylor homomorphism, defined on generators by
`m ↦ (ι m, 1 ⊗ m)`. -/
def symmetricTaylorHom : R →ₐ[k] TrivSqZeroExt R Ω :=
  SymmetricAlgebra.lift
    ((TrivSqZeroExt.inlAlgHom k R Ω).toLinearMap.comp (SymmetricAlgebra.ι k M) +
      ((TrivSqZeroExt.inrHom R Ω).restrictScalars k).comp (TensorProduct.mk k R M 1))

@[simp]
theorem symmetricTaylorHom_ι (m : M) :
    symmetricTaylorHom (SymmetricAlgebra.ι k M m) =
      TrivSqZeroExt.inl (SymmetricAlgebra.ι k M m) +
        TrivSqZeroExt.inr ((1 : R) ⊗ₜ[k] m) := by
  rw [symmetricTaylorHom, SymmetricAlgebra.lift_ι_apply]
  rfl

theorem symmetricTaylorHom_fst :
    (TrivSqZeroExt.fstHom k R Ω).comp symmetricTaylorHom = AlgHom.id k R := by
  ext m
  simp

@[simp]
theorem symmetricTaylorHom_fst_apply (r : R) : (symmetricTaylorHom r).fst = r :=
  AlgHom.congr_fun symmetricTaylorHom_fst r

/-- The universal differential, valued in `Sym M ⊗ M`. -/
def symmetricDifferential : Derivation k R Ω :=
  Derivation.mk'
    (((TrivSqZeroExt.sndHom R Ω).restrictScalars k).comp
      symmetricTaylorHom.toLinearMap)
    (fun r s => by
      change (symmetricTaylorHom (r * s)).snd =
        r • (symmetricTaylorHom s).snd + s • (symmetricTaylorHom r).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, symmetricTaylorHom_fst_apply,
        symmetricTaylorHom_fst_apply, op_smul_eq_smul])

@[simp]
theorem symmetricDifferential_ι (m : M) :
    symmetricDifferential (SymmetricAlgebra.ι k M m) = (1 : R) ⊗ₜ[k] m := by
  change (symmetricTaylorHom (SymmetricAlgebra.ι k M m)).snd = _
  simp

/-- The identity used to retain dimension in positive characteristic. -/
theorem symmetricDifferential_ι_mul (m : M) (r : R) :
    symmetricDifferential (SymmetricAlgebra.ι k M m * r) =
      SymmetricAlgebra.ι k M m • symmetricDifferential r + r ⊗ₜ[k] m := by
  rw [Derivation.leibniz, symmetricDifferential_ι, smul_tmul']
  simp

/-- The differential of `E + mE` has at least half the dimension of `E`,
even when the characteristic is positive and the differential has a kernel. -/
theorem symmetricDifferential_half_dimension
    {m : M} (hm : m ≠ 0) (E : Submodule k R) [FiniteDimensional k E] :
    sfinrank k E ≤ 2 * sfinrank k
      ((E ⊔ E.map (LinearMap.mulLeft k (SymmetricAlgebra.ι k M m))).map
        symmetricDifferential.toLinearMap) := by
  let τ : R →ₗ[k] Ω := (TensorProduct.mk k R M).flip m
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hm
  let c : Ω →ₗ[k] R :=
    (TensorProduct.leftContract φ).comp (TensorProduct.comm k R M).toLinearMap
  have hc (r : R) : c (τ r) = r := by simp [c, τ, hφ]
  have hτ : Function.Injective τ := fun x y hxy => by
    simpa only [hc] using congrArg c hxy
  apply sfinrank_le_two_mul_image_sup symmetricDifferential.toLinearMap
    (LinearMap.mulLeft k (SymmetricAlgebra.ι k M m)) τ hτ ?_ E
  intro r hr
  change symmetricDifferential (SymmetricAlgebra.ι k M m * r) = r ⊗ₜ[k] m
  rw [symmetricDifferential_ι_mul]
  change symmetricDifferential r = 0 at hr
  rw [hr, smul_zero, zero_add]

section Equivariance

variable {A : Type*} [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [Module A M] [IsScalarTower k A M]

open Coalgebra
open scoped SymmetricHopfAction

/-- The universal differential is equivariant for the diagonal Hopf action. -/
theorem symmetricDifferential_action (a : A) (r : R) :
    symmetricDifferential (symmetricAction a r) =
      diagonalHopfActionBy (k := k) (H := A) a (symmetricDifferential r) := by
  induction r using SymmetricAlgebra.induction generalizing a with
  | algebraMap c => simp
  | ι m => simp [diagonalHopfActionBy_one_tmul]
  | add r s hr hs => simp only [map_add, hr, hs]
  | mul r s hr hs =>
    let d := ℛ k a
    rw [symmetricAction_mul_repr d, map_sum, Derivation.leibniz, map_add,
      diagonalHopfActionBy_coefficient_smul d,
      diagonalHopfActionBy_coefficient_smul (cocommutativeSwapRepr d)]
    simp only [Derivation.leibniz, hr, hs, Finset.sum_add_distrib,
      cocommutativeSwapRepr]
    rfl

end Equivariance

end

end HopfAmenability
