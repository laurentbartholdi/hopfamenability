/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductFunctor

/-! # Relative normal forms for smash products

A coefficient-algebra normal form induces the right-subalgebra normal form
of the smash product. Its section need not respect the acting algebra.
-/

@[expose] public section

open TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

variable {k H R S T : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable [Ring R] [Algebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R]
variable [Ring S] [Algebra k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S]
variable [Ring T] [Algebra k T]

theorem includeLeft_mul_tmul (r s : R) (a : H) :
    includeLeft (k := k) r * tmul s a = tmul (r * s) a := by
  rw [← includeLeft_mul_includeRight s a, ← mul_assoc, ← map_mul,
    includeLeft_mul_includeRight]

/-- Tensoring the coefficient normal form by the actor gives the relative
normal form of the smash product. -/
def relativeNormalEquiv (e : T ⊗[k] R ≃ₗ[k] S) :
    T ⊗[k] SmashProduct k R H ≃ₗ[k] SmashProduct k S H :=
  (TensorProduct.congr (LinearEquiv.refl k T) (tensorEquiv (k := k) (R := R) (H := H))).trans
    ((TensorProduct.assoc k T R H).symm.trans
      ((TensorProduct.congr e (LinearEquiv.refl k H)).trans tensorEquiv.symm))

@[simp]
theorem relativeNormalEquiv_tmul_tmul (e : T ⊗[k] R ≃ₗ[k] S)
    (t : T) (r : R) (a : H) :
    relativeNormalEquiv e (t ⊗ₜ[k] tmul (k := k) r a) = tmul (e (t ⊗ₜ[k] r)) a := rfl

theorem relativeNormalEquiv_tmul (e : T ⊗[k] R ≃ₗ[k] S)
    (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (s : T →ₐ[k] S) (he : ∀ t r, e (t ⊗ₜ[k] r) = s t * f r)
    (t : T) (x : SmashProduct k R H) :
    relativeNormalEquiv e (t ⊗ₜ[k] x) = includeLeft (s t) * map f hf x := by
  suffices ∀ z : R ⊗[k] H,
      relativeNormalEquiv e (t ⊗ₜ[k] tensorEquiv.symm z) =
        includeLeft (s t) * map f hf (tensorEquiv.symm z) from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, tmul_add, mul_add, hz, hw]
  | tmul r a =>
    change relativeNormalEquiv e (t ⊗ₜ[k] tmul (k := k) r a) =
      includeLeft (s t) * map f hf (tmul r a)
    rw [relativeNormalEquiv_tmul_tmul, he, map_tmul, includeLeft_mul_tmul]

end

end HopfAmenability.SmashProduct
