/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricHopfAction
public import Amenability.HopfAlgebraHom

/-! # Functoriality of the symmetric Hopf algebra and its induced action -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w x y

variable {k : Type u} [Field k]
variable {M : Type v} {N : Type w} {P : Type x}
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
variable [AddCommGroup P] [Module k P]

/-- The map on symmetric algebras induced by a linear map. -/
def symmetricMap (f : M →ₗ[k] N) : SymmetricAlgebra k M →ₐ[k] SymmetricAlgebra k N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k N).comp f)

@[simp]
theorem symmetricMap_ι (f : M →ₗ[k] N) (m : M) :
    symmetricMap f (SymmetricAlgebra.ι k M m) = SymmetricAlgebra.ι k N (f m) := by
  simp [symmetricMap]

@[simp]
theorem symmetricMap_id : symmetricMap (LinearMap.id : M →ₗ[k] M) =
    AlgHom.id k (SymmetricAlgebra k M) := by ext m; simp

theorem symmetricMap_comp (f : M →ₗ[k] N) (g : N →ₗ[k] P) :
    symmetricMap (g.comp f) = (symmetricMap g).comp (symmetricMap f) := by ext m; simp

/-- The zero linear map induces the counit followed by the scalar inclusion. -/
theorem symmetricMap_zero : symmetricMap (0 : M →ₗ[k] N) =
    (Algebra.ofId k (SymmetricAlgebra k N)).comp
      (Bialgebra.counitAlgHom k (SymmetricAlgebra k M)) := by
  ext m
  simp [SymmetricAlgebra.algebraMapInv_ι]

theorem symmetricMap_injective (f : M →ₗ[k] N) (hf : Function.Injective f) :
    Function.Injective (symmetricMap f) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h : (symmetricMap g).comp (symmetricMap f) = AlgHom.id k (SymmetricAlgebra k M) := by
    rw [← symmetricMap_comp, hg, symmetricMap_id]
  exact Function.LeftInverse.injective (fun r => DFunLike.congr_fun h r)

theorem symmetricMap_surjective (f : M →ₗ[k] N) (hf : Function.Surjective f) :
    Function.Surjective (symmetricMap f) := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have h : (symmetricMap f).comp (symmetricMap g) = AlgHom.id k (SymmetricAlgebra k N) := by
    rw [← symmetricMap_comp, hg, symmetricMap_id]
  exact Function.RightInverse.surjective (fun r => DFunLike.congr_fun h r)

/-- A linear equivalence induces the canonical symmetric algebra equivalence. -/
def symmetricEquiv (e : M ≃ₗ[k] N) : SymmetricAlgebra k M ≃ₐ[k] SymmetricAlgebra k N :=
  AlgEquiv.ofAlgHom (symmetricMap e.toLinearMap) (symmetricMap e.symm.toLinearMap)
    (by rw [← symmetricMap_comp, e.comp_symm, symmetricMap_id])
    (by rw [← symmetricMap_comp, e.symm_comp, symmetricMap_id])

@[simp]
theorem symmetricEquiv_ι (e : M ≃ₗ[k] N) (m : M) :
    symmetricEquiv e (SymmetricAlgebra.ι k M m) = SymmetricAlgebra.ι k N (e m) :=
  symmetricMap_ι e.toLinearMap m

@[simp]
theorem symmetricEquiv_symm_ι (e : M ≃ₗ[k] N) (n : N) :
    (symmetricEquiv e).symm (SymmetricAlgebra.ι k N n) =
      SymmetricAlgebra.ι k M (e.symm n) := symmetricMap_ι e.symm.toLinearMap n

/-- Symmetric functoriality preserves the primitive Hopf structure. -/
def symmetricMapHopfHom (f : M →ₗ[k] N) :
    HopfAlgebraHom (k := k) (H := SymmetricAlgebra k M) (SymmetricAlgebra k N) where
  toAlgHom := symmetricMap f
  map_counit := by
    have h : (Bialgebra.counitAlgHom k (SymmetricAlgebra k N)).comp (symmetricMap f) =
        Bialgebra.counitAlgHom k (SymmetricAlgebra k M) := by
      ext m
      simp [SymmetricAlgebra.algebraMapInv_ι]
    exact congrArg AlgHom.toLinearMap h
  map_comul := by
    have h : (Algebra.TensorProduct.map (symmetricMap f) (symmetricMap f)).comp
        (Bialgebra.comulAlgHom k (SymmetricAlgebra k M)) =
      (Bialgebra.comulAlgHom k (SymmetricAlgebra k N)).comp (symmetricMap f) := by
      ext m
      simp
    exact congrArg AlgHom.toLinearMap h

section Action

variable {A : Type y} [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [Module A M] [IsScalarTower k A M] [Module A N] [IsScalarTower k A N]

theorem symmetricMap_action (f : M →ₗ[k] N)
    (hf : ∀ (a : A) m, f (a • m) = a • f m) (a : A) (r : SymmetricAlgebra k M) :
    symmetricMap f (symmetricAction a r) = symmetricAction a (symmetricMap f r) := by
  induction r using SymmetricAlgebra.induction generalizing a with
  | algebraMap c => simp
  | ι m => simp [hf]
  | add r s hr hs => simp [hr, hs]
  | mul r s hr hs =>
    rw [symmetricAction_mul_repr (ℛ k a), map_sum, map_mul,
      symmetricAction_mul_repr (ℛ k a)]
    simp only [map_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg₂ (· * ·) (hr _) (hs _))

open scoped SymmetricHopfAction

theorem symmetricMap_smul (f : M →ₗ[k] N)
    (hf : ∀ (a : A) m, f (a • m) = a • f m) (a : A) (r : SymmetricAlgebra k M) :
    symmetricMap f (a • r) = a • symmetricMap f r := symmetricMap_action f hf a r

end Action

end

end HopfAmenability
