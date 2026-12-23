/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-! # Tensor permutations as coalgebra equivalences -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

variable (k U V W X : Type*) [Field k]
variable [AddCommGroup U] [Module k U] [Coalgebra k U]
variable [AddCommGroup V] [Module k V] [Coalgebra k V]
variable [AddCommGroup W] [Module k W] [Coalgebra k W]
variable [AddCommGroup X] [Module k X] [Coalgebra k X]

set_option backward.defeqAttrib.useBackward true in
/-- The middle-four tensor permutation preserves tensor coalgebras. -/
def tensorCoalgebraShuffle : (U ⊗[k] V) ⊗[k] (W ⊗[k] X) ≃ₗc[k]
    (U ⊗[k] W) ⊗[k] (V ⊗[k] X) :=
  { TensorProduct.tensorTensorTensorComm k U V W X with
    counit_comp := by ext u v w x; simp [mul_mul_mul_comm]
    map_comp_comul := by
      ext u v w x
      dsimp
      hopf_tensor_induction comul (R := k) u with u₁ u₂
      hopf_tensor_induction comul (R := k) v with v₁ v₂
      hopf_tensor_induction comul (R := k) w with w₁ w₂
      hopf_tensor_induction comul (R := k) x with x₁ x₂
      simp }

@[simp]
theorem tensorCoalgebraShuffle_tmul (u : U) (v : V) (w : W) (x : X) :
    tensorCoalgebraShuffle k U V W X ((u ⊗ₜ[k] v) ⊗ₜ[k] (w ⊗ₜ[k] x)) =
      (u ⊗ₜ[k] w) ⊗ₜ[k] (v ⊗ₜ[k] x) := rfl

end

end HopfAmenability
