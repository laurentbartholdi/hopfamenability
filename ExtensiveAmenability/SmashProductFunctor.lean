/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductUniversal
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Functoriality of smash products for equivariant coefficient maps -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

universe u v w x

variable {k : Type u} {H : Type v} {R : Type w} {S : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [Ring R] [Algebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R]
variable [Ring S] [Algebra k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S]

/-- An equivariant coefficient-algebra map extends to the actual smash products. -/
def map (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r) :
    SmashProduct k R H →ₐ[k] SmashProduct k S H :=
  lift ((includeLeft (k := k) (H := H)).comp f) includeRight (by
    intro a r
    change includeRight (k := k) a * includeLeft (f r) =
      ∑ i ∈ (ℛ k a).index,
        includeLeft (f ((ℛ k a).left i • r)) * includeRight ((ℛ k a).right i)
    rw [includeRight_mul_includeLeft]
    simp only [hf])

@[simp]
theorem map_tmul (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (r : R) (a : H) : map f hf (tmul r a) = tmul (f r) a := by
  change includeLeft (k := k) (H := H) (f r) * includeRight a = tmul (k := k) (f r) a
  exact includeLeft_mul_includeRight (k := k) (f r) a

theorem tensorEquiv_map (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (x : SmashProduct k R H) :
    tensorEquiv (map f hf x) = TensorProduct.map f.toLinearMap LinearMap.id (tensorEquiv x) := by
  suffices ∀ z : R ⊗[k] H, tensorEquiv (map f hf (tensorEquiv.symm z)) =
      TensorProduct.map f.toLinearMap LinearMap.id z from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul r a => exact congrArg tensorEquiv (map_tmul f hf r a)

theorem map_surjective (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (hsurj : Function.Surjective f) : Function.Surjective (map f hf) := by
  intro y
  obtain ⟨x, hx⟩ := TensorProduct.map_surjective
    (g := f.toLinearMap) (g' := (LinearMap.id : H →ₗ[k] H)) hsurj Function.surjective_id
    (tensorEquiv y)
  refine ⟨tensorEquiv.symm x, ?_⟩
  apply (tensorEquiv (k := k) (R := S) (H := H)).injective
  simpa only [tensorEquiv_map, LinearEquiv.apply_symm_apply] using hx

theorem map_injective (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (hinj : Function.Injective f) : Function.Injective (map f hf) := by
  intro x y hxy
  apply (tensorEquiv (k := k) (R := R) (H := H)).injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := H) f.toLinearMap hinj
  have h := congrArg (tensorEquiv (k := k) (R := S) (H := H)) hxy
  rw [tensorEquiv_map, tensorEquiv_map] at h
  exact h

open scoped SmashProductAction

/-- The canonical coefficient-module actions commute with the induced map. -/
theorem map_smul (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (x : SmashProduct k R H) (r : R) :
    f (x • r) = map f hf x • f r := by
  suffices ∀ z : R ⊗[k] H, f (tensorEquiv.symm z • r) =
      map f hf (tensorEquiv.symm z) • f r from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, add_smul, hz, hw]
  | tmul s a =>
    change f (tmul (k := k) s a • r) = map f hf (tmul (k := k) s a) • f r
    rw [tmul_smul, map_mul, hf, map_tmul, tmul_smul]

end

end HopfAmenability.SmashProduct
