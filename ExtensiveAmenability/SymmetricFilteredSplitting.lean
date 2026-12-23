/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricWeightedCoordinates

/-! # A nonsplit action and its split leading action on symmetric algebras -/

@[expose] public section

open MvPolynomial

namespace HopfAmenability

noncomputable section

variable {k A P M N ι κ : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The defect of a nonequivariant section raises relative degree. On the
submodule generators the two actions agree exactly. -/
theorem symmetricMeasuringCoordinates_split_leading
    (e : (P × M) ≃ₗ[k] N)
    (hfirst : ∀ (a : A) v, (e.symm (a • e v)).1 = a • v.1)
    (hkernel : ∀ (a : A) m, e (0, a • m) = a • e (0, m))
    (bP : Module.Basis ι k P) (bM : Module.Basis κ k M) (x : ι ⊕ κ) :
    MeasuringLeadingAgreement relativePolynomialWeight
      (symmetricMeasuringCoordinates (A := A)
        ((symmetricEquiv e).symm.trans (symmetricProductCoordinates bP bM)))
      (symmetricMeasuringCoordinates (A := A) (symmetricProductCoordinates bP bM))
      (relativePolynomialWeight x) (X x) := by
  intro a
  let c := symmetricProductCoordinates bP bM
  have hX : c (SymmetricAlgebra.ι k (P × M) ((bP.prod bM) x)) = X x :=
    SymmetricAlgebra.equivMvPolynomial_ι_apply (bP.prod bM) x
  rw [← hX, symmetricMeasuringCoordinates_ι, symmetricMeasuringCoordinates_change_basis]
  cases x with
  | inl i =>
    simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Prod.smul_mk, smul_zero]
    let z := e.symm (a • e (bP i, 0))
    have hz : z.1 = a • bP i := hfirst a (bP i, 0)
    change c (SymmetricAlgebra.ι k (P × M) (a • bP i, 0)) ∈
        weightedHomogeneousSubmodule k relativePolynomialWeight 0 ∧
      c (SymmetricAlgebra.ι k (P × M) z) -
          c (SymmetricAlgebra.ι k (P × M) (a • bP i, 0)) ∈
        gradingFiltration (weightedHomogeneousSubmodule k relativePolynomialWeight) 1
    refine ⟨symmetricProductCoordinates_ι_inl_mem bP bM _, ?_⟩
    rw [← map_sub, ← map_sub,
      show z - (a • bP i, 0) = (0, z.2) by ext <;> simp [hz]]
    exact grading_mem_filtration (weightedHomogeneousSubmodule k relativePolynomialWeight) 1
      ⟨_, symmetricProductCoordinates_ι_inr_mem bP bM _⟩
  | inr i =>
    simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply, Prod.smul_mk, smul_zero]
    have hz : e.symm (a • e (0, bM i)) = (0, a • bM i) := by
      rw [← hkernel, e.symm_apply_apply]
    change c (SymmetricAlgebra.ι k (P × M) (0, a • bM i)) ∈
        weightedHomogeneousSubmodule k relativePolynomialWeight 1 ∧
      c (SymmetricAlgebra.ι k (P × M) (e.symm (a • e (0, bM i)))) -
          c (SymmetricAlgebra.ι k (P × M) (0, a • bM i)) ∈
        gradingFiltration (weightedHomogeneousSubmodule k relativePolynomialWeight) 2
    rw [hz, sub_self]
    exact ⟨symmetricProductCoordinates_ι_inr_mem bP bM _, Submodule.zero_mem _⟩

end

end HopfAmenability
