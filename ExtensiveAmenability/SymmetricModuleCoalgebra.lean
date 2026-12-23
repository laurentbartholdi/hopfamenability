/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricHopfAction
public import ExtensiveAmenability.ConvolutionFunctor
public import ExtensiveAmenability.HopfTensorModuleAlgebra

/-! # Coalgebra compatibility of the induced symmetric action -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

local notation "R" => SymmetricAlgebra k M

open scoped SymmetricHopfAction

/-- The diagonal action, encoded as an algebra map into convolution. -/
def symmetricDiagonalActionHom : R ⊗[k] R →ₐ[k] WithConv (A →ₗ[k] R ⊗[k] R) :=
  Algebra.TensorProduct.lift
    ((convolutionPostAlgHom
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)).comp
      (symmetricActionHom (k := k) (A := A) (M := M)))
    ((convolutionPostAlgHom
      (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R)).comp
      (symmetricActionHom (k := k) (A := A) (M := M)))
    (by
      intro x y
      exact @Commute.all (WithConv (A →ₗ[k] R ⊗[k] R)) inferInstance _ _)

theorem symmetricDiagonalActionHom_tmul (r s : R) (a : A) :
    symmetricDiagonalActionHom (r ⊗ₜ[k] s) a =
      diagonalHopfActionBy (k := k) a (r ⊗ₜ[k] s) := by
  rw [symmetricDiagonalActionHom, Algebra.TensorProduct.lift_tmul,
    (ℛ k a).convMul_apply, diagonalHopfActionBy_tmul (ℛ k a)]
  simp only [AlgHom.comp_apply, convolutionPostAlgHom_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rfl

theorem symmetricDiagonalActionHom_apply (z : R ⊗[k] R) (a : A) :
    symmetricDiagonalActionHom z a = diagonalHopfActionBy (k := k) a z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp [hz, hw]
  | tmul r s => exact symmetricDiagonalActionHom_tmul r s a

theorem symmetricAction_comul (a : A) (r : R) :
    (Coalgebra.comul : R →ₗ[k] R ⊗[k] R) (symmetricAction a r) =
      diagonalHopfActionBy (k := k) a (Coalgebra.comul r) := by
  have h :
      (convolutionPostAlgHom (Bialgebra.comulAlgHom k R)).comp
          (symmetricActionHom (k := k) (A := A) (M := M)) =
        (symmetricDiagonalActionHom (k := k) (A := A) (M := M)).comp
          (Bialgebra.comulAlgHom k R) := by
    refine SymmetricAlgebra.algHom_ext (M := M)
      (A := WithConv (A →ₗ[k] R ⊗[k] R)) ?_
    apply LinearMap.ext
    intro m
    apply WithConv.ext
    apply LinearMap.ext
    intro b
    change Coalgebra.comul (symmetricAction b (SymmetricAlgebra.ι k M m)) =
      symmetricDiagonalActionHom (Coalgebra.comul (SymmetricAlgebra.ι k M m)) b
    rw [symmetricDiagonalActionHom_apply, symmetricAction_ι,
      SymmetricAlgebra.comul_ι, SymmetricAlgebra.comul_ι, map_add,
      diagonalHopfActionBy_tmul_one, diagonalHopfActionBy_one_tmul]
    rw [symmetric_smul_ι]
  have he := congrArg (fun f : R →ₐ[k] WithConv (A →ₗ[k] R ⊗[k] R) => f r a) h
  simpa only [AlgHom.comp_apply, convolutionPostAlgHom_apply,
    Bialgebra.comulAlgHom_apply, ← symmetricAction_apply,
    symmetricDiagonalActionHom_apply] using he

theorem symmetricAction_counit (a : A) (r : R) :
    (Coalgebra.counit : R →ₗ[k] k) (symmetricAction a r) =
      (Coalgebra.counit : A →ₗ[k] k) a * Coalgebra.counit r := by
  have h :
      (convolutionPostAlgHom (Bialgebra.counitAlgHom k R)).comp
          (symmetricActionHom (k := k) (A := A) (M := M)) =
        (Algebra.ofId k (WithConv (A →ₗ[k] k))).comp
          (Bialgebra.counitAlgHom k R) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    apply WithConv.ext
    apply LinearMap.ext
    intro b
    simp [← symmetricAction_apply, SymmetricAlgebra.algebraMapInv_ι]
  have he := congrArg (fun f : R →ₐ[k] WithConv (A →ₗ[k] k) => f r a) h
  change SymmetricAlgebra.algebraMapInv (symmetricAction a r) =
    Coalgebra.counit a * SymmetricAlgebra.algebraMapInv r
  simpa [← symmetricAction_apply, mul_comm] using he

instance symmetricModule_isHopfModuleCoalgebra : IsHopfModuleCoalgebra k A R where
  counit_action := by
    ext a r
    change Coalgebra.counit (symmetricAction a r) =
      (Coalgebra.counit : A ⊗[k] R →ₗ[k] k) (a ⊗ₜ[k] r)
    simpa only [LinearMap.comp_apply, hopfModuleAction_tmul,
      TensorProduct.counit_tmul, smul_eq_mul, mul_comm] using symmetricAction_counit a r
  comul_action := by
    ext a r
    change Coalgebra.comul (symmetricAction a r) =
      TensorProduct.map hopfModuleAction hopfModuleAction (Coalgebra.comul (a ⊗ₜ[k] r))
    rw [symmetricAction_comul, diagonalHopfActionBy_apply, TensorProduct.comul_tmul]
    rfl

end

end HopfAmenability
