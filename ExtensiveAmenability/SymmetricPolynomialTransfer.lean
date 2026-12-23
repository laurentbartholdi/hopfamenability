/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricWeightedCoordinates
public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.FilteredBasisAmenability
public import ExtensiveAmenability.FiltrationLinearEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Extensive amenability and triangular polynomial actions -/

@[expose] public section

open TensorProduct MvPolynomial

namespace HopfAmenability

noncomputable section

open scoped SymmetricHopfAction SmashProductAction

variable {k A M N σ : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem symmetricMeasuringCoordinates_tmul_smul
    (e : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k)
    (p : MvPolynomial σ k) (a : A) (r : SymmetricAlgebra k M) :
    e (SmashProduct.tmul (k := k) (e.symm p) a • r) =
      p * symmetricMeasuringCoordinates e (e r) a := by
  rw [SmashProduct.tmul_smul, map_mul, e.apply_symm_apply,
    symmetricMeasuringCoordinates_apply, e.symm_apply_apply]
  rfl

/-- Leading-order agreement in polynomial coordinates transfers extensive
amenability between the actual symmetric smash-module actions. -/
theorem isExtensivelyAmenable_of_polynomial_leading
    (source : SymmetricAlgebra k N ≃ₐ[k] MvPolynomial σ k)
    (target : SymmetricAlgebra k M ≃ₐ[k] MvPolynomial σ k) (w : σ → ℕ)
    (hX : ∀ x, MeasuringLeadingAgreement w
      (symmetricMeasuringCoordinates (A := A) source)
      (symmetricMeasuringCoordinates (A := A) target) (w x) (X x))
    (hN : IsExtensivelyAmenableModule (k := k) (A := A) (M := N)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  classical
  let G := weightedHomogeneousSubmodule k w
  let W := filtrationComap (gradingFiltration G) source.toLinearEquiv
  let e := (gradingFiltrationComapEquiv G source.toLinearEquiv).trans target.symm.toLinearEquiv
  let bA := Module.Free.chooseBasis k A
  let coordinates : SymmetricSmashProduct (k := k) (A := A) (M := M) ≃ₗ[k]
      MvPolynomial σ k ⊗[k] A :=
    SmashProduct.tensorEquiv.trans
      (TensorProduct.congr target.toLinearEquiv (LinearEquiv.refl k A))
  let b := ((basisMonomials σ k).tensorProduct bA).map coordinates.symm
  let lift := fun j : (σ →₀ ℕ) × Module.Free.ChooseBasisIndex k A =>
    SmashProduct.tmul (k := k) (source.symm (monomial j.1 1)) (bA j.2)
  let degree := fun j : (σ →₀ ℕ) × Module.Free.ChooseBasisIndex k A => Finsupp.weight w j.1
  have hb (j : (σ →₀ ℕ) × Module.Free.ChooseBasisIndex k A) :
      b j = SmashProduct.tmul (k := k) (target.symm (monomial j.1 1)) (bA j.2) := by
    simp only [b, Module.Basis.map_apply, Module.Basis.tensorProduct_apply',
      coe_basisMonomials]
    rfl
  have hsymbol (n : ℕ) (v : W n) :
      target (filtrationSymbol e n v) = (gradingComponent G n (source v) : MvPolynomial σ k) := by
    change target (target.symm
      (filtrationSymbol (gradingFiltrationComapEquiv G source.toLinearEquiv) n v)) = _
    rw [target.apply_symm_apply, filtrationSymbol_gradingFiltrationComapEquiv]
    rfl
  have hmon (j : (σ →₀ ℕ) × Module.Free.ChooseBasisIndex k A) :
      monomial j.1 (1 : k) ∈ G (degree j) := isWeightedHomogeneous_monomial w j.1 1 rfl
  have hmem : ∀ j n (v : W n), lift j • (v : SymmetricAlgebra k N) ∈ W (degree j + n) := by
    intro j n v
    change source (lift j • (v : SymmetricAlgebra k N)) ∈ gradingFiltration G (degree j + n)
    rw [symmetricMeasuringCoordinates_tmul_smul]
    exact gradingFiltration_mul_mem G
      (grading_mem_filtration G (degree j) ⟨_, hmon j⟩)
      (measuring_mem_gradingFiltration hX v.2 (bA j.2))
  apply isAlgebraicallyAmenableModule_of_filteredBasis W
    (filtrationComap_antitone _ _ (gradingFiltration_antitone G))
    (filtrationComap_zero _ _ (gradingFiltration_zero G))
    (filtrationComap_separated _ _ (gradingFiltration_separated G))
    e b lift degree hmem ?_ hN
  intro j n v
  apply target.injective
  rw [hb, symmetricMeasuringCoordinates_tmul_smul, hsymbol, hsymbol,
    symmetricMeasuringCoordinates_tmul_smul]
  have hα := measuring_mem_gradingFiltration hX v.2 (bA j.2)
  have hmul := gradingComponent_mul_lowest G (degree j) n
    ⟨monomial j.1 1, grading_mem_filtration G (degree j) ⟨_, hmon j⟩⟩
    ⟨symmetricMeasuringCoordinates source (source v) (bA j.2), hα⟩
  rw [show (gradingComponent G (degree j) (monomial j.1 1) : MvPolynomial σ k) =
      monomial j.1 1 from
        congrArg (G (degree j)).subtype (gradingComponent_same G (degree j) ⟨_, hmon j⟩),
    gradingComponent_measuring_lowest hX n ⟨source v, v.2⟩ (bA j.2)] at hmul
  exact hmul.symm

end

end HopfAmenability
