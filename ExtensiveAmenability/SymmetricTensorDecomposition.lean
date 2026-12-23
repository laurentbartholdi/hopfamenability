/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricFunctor

/-! # Polynomial normal forms for a direct sum of vector spaces -/

@[expose] public section

open TensorProduct

namespace HopfAmenability

noncomputable section

variable {k M N : Type*} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Separate the two sets of primitive generators. -/
def symmetricProdToTensor : SymmetricAlgebra k (M × N) →ₐ[k]
    SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N :=
  SymmetricAlgebra.lift
    (((Algebra.TensorProduct.includeLeft : SymmetricAlgebra k M →ₐ[k]
        SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N).toLinearMap.comp
      (SymmetricAlgebra.ι k M)).comp (LinearMap.fst k M N) +
      ((Algebra.TensorProduct.includeRight : SymmetricAlgebra k N →ₐ[k]
        SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N).toLinearMap.comp
      (SymmetricAlgebra.ι k N)).comp (LinearMap.snd k M N))

@[simp]
theorem symmetricProdToTensor_ι (m : M) (n : N) :
    symmetricProdToTensor (SymmetricAlgebra.ι k (M × N) (m, n)) =
      SymmetricAlgebra.ι k M m ⊗ₜ[k] 1 + 1 ⊗ₜ[k] SymmetricAlgebra.ι k N n := by
  simp [symmetricProdToTensor]

/-- Multiply the images of the two coefficient symmetric algebras. -/
def symmetricTensorToProd : SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N →ₐ[k]
    SymmetricAlgebra k (M × N) :=
  Algebra.TensorProduct.lift
    (symmetricMap (LinearMap.inl k M N)) (symmetricMap (LinearMap.inr k M N))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem symmetricTensorToProd_tmul (r : SymmetricAlgebra k M) (s : SymmetricAlgebra k N) :
    symmetricTensorToProd (r ⊗ₜ[k] s) =
      symmetricMap (LinearMap.inl k M N) r * symmetricMap (LinearMap.inr k M N) s := rfl

theorem symmetricTensorToProd_comp_prodToTensor :
    (symmetricTensorToProd (k := k) (M := M) (N := N)).comp symmetricProdToTensor =
      AlgHom.id k (SymmetricAlgebra k (M × N)) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  rintro ⟨m, n⟩
  change symmetricTensorToProd (symmetricProdToTensor
    (SymmetricAlgebra.ι k (M × N) (m, n))) = SymmetricAlgebra.ι k (M × N) (m, n)
  simp only [symmetricProdToTensor_ι, map_add,
    symmetricTensorToProd_tmul, map_one, mul_one, one_mul, symmetricMap_ι,
    LinearMap.inl_apply, LinearMap.inr_apply]
  rw [← map_add]
  simp

theorem symmetricProdToTensor_comp_tensorToProd :
    (symmetricProdToTensor (k := k) (M := M) (N := N)).comp symmetricTensorToProd =
      AlgHom.id k (SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N) := by
  apply Algebra.TensorProduct.ext
  · ext m
    simp [Algebra.TensorProduct.includeLeft_apply]
  · ext n
    simp [Algebra.TensorProduct.includeRight_apply]

/-- The polynomial normal form is valid without choosing bases and over
every field. It will be applied after a vector-space splitting, not an
equivariant splitting. -/
def symmetricProdEquiv : SymmetricAlgebra k (M × N) ≃ₐ[k]
    SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N :=
  AlgEquiv.ofAlgHom symmetricProdToTensor symmetricTensorToProd
    symmetricProdToTensor_comp_tensorToProd symmetricTensorToProd_comp_prodToTensor

@[simp]
theorem symmetricProdEquiv_ι (m : M) (n : N) :
    symmetricProdEquiv (SymmetricAlgebra.ι k (M × N) (m, n)) =
      SymmetricAlgebra.ι k M m ⊗ₜ[k] 1 + 1 ⊗ₜ[k] SymmetricAlgebra.ι k N n :=
  symmetricProdToTensor_ι m n

@[simp]
theorem symmetricProdEquiv_symm_tmul (r : SymmetricAlgebra k M) (s : SymmetricAlgebra k N) :
    symmetricProdEquiv.symm (r ⊗ₜ[k] s) =
      symmetricMap (LinearMap.inl k M N) r * symmetricMap (LinearMap.inr k M N) s := rfl

variable {P : Type*} [AddCommGroup P] [Module k P]

/-- Polynomial normal form induced by a ground-field splitting. -/
def symmetricSplitEquiv (e : (M × N) ≃ₗ[k] P) :
    SymmetricAlgebra k M ⊗[k] SymmetricAlgebra k N ≃ₐ[k] SymmetricAlgebra k P :=
  symmetricProdEquiv.symm.trans (symmetricEquiv e)

theorem symmetricSplitEquiv_tmul (e : (M × N) ≃ₗ[k] P)
    (s : M →ₗ[k] P) (i : N →ₗ[k] P) (he : ∀ m n, e (m, n) = s m + i n)
    (r : SymmetricAlgebra k M) (t : SymmetricAlgebra k N) :
    symmetricSplitEquiv e (r ⊗ₜ[k] t) = symmetricMap s r * symmetricMap i t := by
  have hs : e.toLinearMap.comp (LinearMap.inl k M N) = s := by
    ext m
    simpa using he m 0
  have hi : e.toLinearMap.comp (LinearMap.inr k M N) = i := by
    ext n
    simpa using he 0 n
  change symmetricMap e.toLinearMap (symmetricTensorToProd (r ⊗ₜ[k] t)) = _
  rw [symmetricTensorToProd_tmul, map_mul]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← symmetricMap_comp,
    ← symmetricMap_comp, hs, hi]

end

end HopfAmenability
