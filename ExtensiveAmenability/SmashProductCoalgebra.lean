/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProduct
public import ExtensiveAmenability.CoalgebraTensorPermutations

/-! # Coalgebra and bialgebra structures on cocommutative smash products -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w x

section Diagonal

variable {k : Type u} {H : Type v} {M : Type w} {Q : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
variable [Coalgebra k M] [IsHopfModuleCoalgebra k H M]
variable [AddCommGroup Q] [Module k Q] [Module H Q] [IsScalarTower k H Q]
variable [Coalgebra k Q] [IsHopfModuleCoalgebra k H Q]

/-- A cocommutative Hopf algebra acts on tensor coalgebras by coalgebra maps. -/
def diagonalHopfActionCoalgHom : H ⊗[k] (M ⊗[k] Q) →ₗc[k] M ⊗[k] Q :=
  (Coalgebra.TensorProduct.map
    (hopfModuleActionCoalgHom (k := k) (H := H) (M := M))
    (hopfModuleActionCoalgHom (k := k) (H := H) (M := Q))).comp
      ((tensorCoalgebraShuffle k H H M Q).toCoalgHom.comp
        ((Coalgebra.comulCoalgHom k H).rTensor (M ⊗[k] Q)))

@[simp]
theorem diagonalHopfActionCoalgHom_apply (a : H) (z : M ⊗[k] Q) :
    diagonalHopfActionCoalgHom (a ⊗ₜ[k] z) =
      diagonalHopfActionBy (k := k) a z := rfl

end Diagonal

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [Ring R] [HopfAlgebra k R]
variable [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]

/-- Smash multiplication is a composition of structural coalgebra maps. -/
def smashMultiplicationCoalgHom : (R ⊗[k] H) ⊗[k] (R ⊗[k] H) →ₗc[k] R ⊗[k] H :=
  ((Bialgebra.mulCoalgHom k R).rTensor H).comp
    ((Coalgebra.TensorProduct.assoc k k R R H).symm.toCoalgHom.comp
      ((diagonalHopfActionCoalgHom (k := k) (H := H) (M := R) (Q := H)).lTensor R |>.comp
        (Coalgebra.TensorProduct.assoc k k R H (R ⊗[k] H)).toCoalgHom))

omit [IsHopfModuleAlgebra k H R] in
theorem smashMultiplicationCoalgHom_apply (x y : R ⊗[k] H) :
    smashMultiplicationCoalgHom (x ⊗ₜ[k] y) = smashMul x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hz]
  | tmul r a =>
    change (TensorProduct.map (LinearMap.mul' k R) LinearMap.id)
      ((TensorProduct.assoc k R R H).symm
        (r ⊗ₜ[k] diagonalHopfActionBy (k := k) a y)) = _
    rw [diagonalHopfActionBy_apply]
    change _ = smashCoefficientRepresentation r (diagonalHopfRepresentation a y)
    rw [diagonalHopfRepresentation_apply, diagonalHopfActionBy_apply]
    generalize TensorProduct.map hopfModuleAction hopfModuleAction
      (TensorProduct.tensorTensorTensorComm k H H R H
        (Coalgebra.comul (R := k) a ⊗ₜ[k] y)) = z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [tmul_add, map_add, hz, hw]
    | tmul s b => rfl

namespace SmashProduct

instance : Coalgebra k (SmashProduct k R H) :=
  inferInstanceAs (Coalgebra k (R ⊗[k] H))

instance [Coalgebra.IsCocomm k R] : Coalgebra.IsCocomm k (SmashProduct k R H) :=
  inferInstanceAs (Coalgebra.IsCocomm k (R ⊗[k] H))

/-- The normal form also identifies the tensor coalgebra. -/
def tensorCoalgEquiv : SmashProduct k R H ≃ₗc[k] R ⊗[k] H :=
  CoalgEquiv.refl k (R ⊗[k] H)

/-- Multiplication bundled on the smash-product type itself. -/
def mulCoalgHom : SmashProduct k R H ⊗[k] SmashProduct k R H →ₗc[k]
    SmashProduct k R H :=
  tensorCoalgEquiv.symm.toCoalgHom.comp
    (smashMultiplicationCoalgHom.comp
      (Coalgebra.TensorProduct.map tensorCoalgEquiv.toCoalgHom tensorCoalgEquiv.toCoalgHom))

@[simp]
theorem mulCoalgHom_tmul (x y : SmashProduct k R H) :
    mulCoalgHom (x ⊗ₜ[k] y) = x * y := by
  change smashMultiplicationCoalgHom (tensorEquiv x ⊗ₜ[k] tensorEquiv y) = smashMul _ _
  exact smashMultiplicationCoalgHom_apply _ _

theorem counit_mul (x y : SmashProduct k R H) :
    Coalgebra.counit (R := k) (x * y) = Coalgebra.counit x * Coalgebra.counit y := by
  rw [← mulCoalgHom_tmul, CoalgHomClass.counit_comp_apply]
  simp [mul_comm]

theorem comul_mul (x y : SmashProduct k R H) :
    Coalgebra.comul (R := k) (x * y) = Coalgebra.comul x * Coalgebra.comul y := by
  have h := CoalgHomClass.map_comp_comul_apply
    (mulCoalgHom (k := k) (H := H) (R := R)) (x ⊗ₜ[k] y)
  rw [mulCoalgHom_tmul] at h
  rw [← h]
  simp only [TensorProduct.comul_tmul]
  hopf_tensor_induction comul (R := k) x with x₁ x₂
  hopf_tensor_induction comul (R := k) y with y₁ y₂
  simp

instance : Bialgebra k (SmashProduct k R H) :=
  Bialgebra.mk' k (SmashProduct k R H)
    (by
      change (Coalgebra.counit : R ⊗[k] H →ₗ[k] k) ((1 : R) ⊗ₜ[k] (1 : H)) = 1
      simp)
    (fun {_ _} => counit_mul _ _)
    (by
      change (Coalgebra.comul : R ⊗[k] H →ₗ[k] (R ⊗[k] H) ⊗[k] (R ⊗[k] H))
        ((1 : R) ⊗ₜ[k] (1 : H)) = _
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Bialgebra.comul_one]
      rfl)
    (fun {_ _} => comul_mul _ _)

end SmashProduct

end

end HopfAmenability
