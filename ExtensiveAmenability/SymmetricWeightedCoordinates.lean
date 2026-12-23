/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricFunctor
public import ExtensiveAmenability.WeightedPolynomialMeasuring
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Relative polynomial coordinates for symmetric algebras -/

@[expose] public section

open Coalgebra WithConv MvPolynomial

namespace HopfAmenability

noncomputable section

variable {k P M ι κ : Type*} [Field k]
variable [AddCommGroup P] [Module k P] [AddCommGroup M] [Module k M]

/-- Relative degree: quotient variables have weight zero, submodule variables one. -/
def relativePolynomialWeight : ι ⊕ κ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Polynomial coordinates for the split vector space, without assumptions on its dimension. -/
def symmetricProductCoordinates (bP : Module.Basis ι k P) (bM : Module.Basis κ k M) :
    SymmetricAlgebra k (P × M) ≃ₐ[k] MvPolynomial (ι ⊕ κ) k :=
  SymmetricAlgebra.equivMvPolynomial (bP.prod bM)

theorem symmetricProductCoordinates_ι_inl_mem
    (bP : Module.Basis ι k P) (bM : Module.Basis κ k M) (p : P) :
    symmetricProductCoordinates bP bM (SymmetricAlgebra.ι k (P × M) (p, 0)) ∈
      weightedHomogeneousSubmodule k relativePolynomialWeight 0 := by
  let f : P →ₗ[k] MvPolynomial (ι ⊕ κ) k :=
    (symmetricProductCoordinates bP bM).toLinearMap.comp
      ((SymmetricAlgebra.ι k (P × M)).comp (LinearMap.inl k P M))
  have hle : Submodule.span k (Set.range bP) ≤
      (weightedHomogeneousSubmodule k relativePolynomialWeight 0).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change SymmetricAlgebra.equivMvPolynomial (bP.prod bM)
      (SymmetricAlgebra.ι k (P × M) (bP i, 0)) ∈
        weightedHomogeneousSubmodule k relativePolynomialWeight 0
    rw [show (bP i, (0 : M)) = (bP.prod bM) (Sum.inl i) by simp,
      SymmetricAlgebra.equivMvPolynomial_ι_apply]
    exact isWeightedHomogeneous_X k relativePolynomialWeight (Sum.inl i)
  rw [bP.span_eq] at hle
  exact hle (Submodule.mem_top : p ∈ (⊤ : Submodule k P))

theorem symmetricProductCoordinates_ι_inr_mem
    (bP : Module.Basis ι k P) (bM : Module.Basis κ k M) (m : M) :
    symmetricProductCoordinates bP bM (SymmetricAlgebra.ι k (P × M) (0, m)) ∈
      weightedHomogeneousSubmodule k relativePolynomialWeight 1 := by
  let f : M →ₗ[k] MvPolynomial (ι ⊕ κ) k :=
    (symmetricProductCoordinates bP bM).toLinearMap.comp
      ((SymmetricAlgebra.ι k (P × M)).comp (LinearMap.inr k P M))
  have hle : Submodule.span k (Set.range bM) ≤
      (weightedHomogeneousSubmodule k relativePolynomialWeight 1).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change SymmetricAlgebra.equivMvPolynomial (bP.prod bM)
      (SymmetricAlgebra.ι k (P × M) (0, bM i)) ∈
        weightedHomogeneousSubmodule k relativePolynomialWeight 1
    rw [show ((0 : P), bM i) = (bP.prod bM) (Sum.inr i) by simp,
      SymmetricAlgebra.equivMvPolynomial_ι_apply]
    exact isWeightedHomogeneous_X k relativePolynomialWeight (Sum.inr i)
  rw [bM.span_eq] at hle
  exact hle (Submodule.mem_top : m ∈ (⊤ : Submodule k M))

section Measuring

variable {A σ : Type*} [Ring A] [HopfAlgebra k A] [IsCocomm k A]
variable [Module A M] [IsScalarTower k A M]

/-- The symmetric measuring expressed in actual polynomial coordinates. -/
def symmetricMeasuringCoordinates (e : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k) :
    MvPolynomial σ k →ₐ[k] WithConv (A →ₗ[k] MvPolynomial σ k) :=
  (convolutionPostAlgHom e.toAlgHom).comp
    ((symmetricActionHom (k := k) (A := A) (M := M)).comp e.symm.toAlgHom)

theorem symmetricMeasuringCoordinates_apply
    (e : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k) (p : MvPolynomial σ k) (a : A) :
    symmetricMeasuringCoordinates e p a = e (symmetricAction a (e.symm p)) := rfl

theorem symmetricMeasuringCoordinates_ι
    (e : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k) (m : M) (a : A) :
    symmetricMeasuringCoordinates e (e (SymmetricAlgebra.ι k M m)) a =
      e (SymmetricAlgebra.ι k M (a • m)) := by
  rw [symmetricMeasuringCoordinates_apply, e.symm_apply_apply, symmetricAction_ι]

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

omit [Module A M] [IsScalarTower k A M] in
/-- A ground-field change of basis conjugates the generator action, without
assuming that the change of basis is equivariant. -/
theorem symmetricMeasuringCoordinates_change_basis
    (e : M ≃ₗ[k] N) (c : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k)
    (m : M) (a : A) :
    symmetricMeasuringCoordinates ((symmetricEquiv e).symm.trans c)
        (c (SymmetricAlgebra.ι k M m)) a =
      c (SymmetricAlgebra.ι k M (e.symm (a • e m))) := by
  change c ((symmetricEquiv e).symm
    (symmetricAction a ((symmetricEquiv e) (c.symm (c (SymmetricAlgebra.ι k M m)))))) = _
  rw [c.symm_apply_apply, symmetricEquiv_ι, symmetricAction_ι, symmetricEquiv_symm_ι]

end Measuring

end

end HopfAmenability
