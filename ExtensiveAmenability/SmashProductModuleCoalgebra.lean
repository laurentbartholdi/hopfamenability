/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductHopf

/-! # The coefficient Hopf algebra as a module coalgebra over its smash product -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

variable {k H R : Type*} [Field k]
variable [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [Ring R] [HopfAlgebra k R]
variable [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]

/-- The canonical action is a composition of the original action and
multiplication, both coalgebra maps. -/
def actionCoalgHom : SmashProduct k R H ⊗[k] R →ₗc[k] R :=
  ((Bialgebra.mulCoalgHom k R).comp
    ((hopfModuleActionCoalgHom (k := k) (H := H) (M := R)).lTensor R)).comp
      ((Coalgebra.TensorProduct.assoc k k R H R).toCoalgHom.comp
        ((tensorCoalgEquiv (k := k) (R := R) (H := H)).toCoalgHom.rTensor R))

open scoped SmashProductAction

omit [Coalgebra.IsCocomm k H] in
theorem actionCoalgHom_tmul (x : SmashProduct k R H) (r : R) :
    actionCoalgHom (x ⊗ₜ[k] r) = x • r := by
  suffices ∀ z : R ⊗[k] H, actionCoalgHom (tensorEquiv.symm z ⊗ₜ[k] r) =
      tensorEquiv.symm z • r from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, add_tmul, add_smul, hz, hw]
  | tmul s a => rfl

instance isHopfModuleCoalgebra : IsHopfModuleCoalgebra k (SmashProduct k R H) R := by
  have h : (actionCoalgHom (k := k) (R := R) (H := H)).toLinearMap =
      hopfModuleAction (k := k) (H := SmashProduct k R H) (M := R) := by
    ext x r
    exact actionCoalgHom_tmul x r
  constructor
  · rw [← h]
    exact CoalgHomClass.counit_comp (actionCoalgHom (k := k) (R := R) (H := H))
  · rw [← h]
    exact (CoalgHomClass.map_comp_comul (actionCoalgHom (k := k) (R := R) (H := H))).symm

end

end HopfAmenability.SmashProduct
