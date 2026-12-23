/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.UniversalEnvelopingExtension

/-! # Coaction control of normal-basis coordinates

The quotient factor is only a coalgebra. In particular these statements
apply to non-normal Hopf subalgebras, where the quotient need not be a Hopf algebra.
-/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

variable {k Q K B : Type*} [Field k]
variable [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
variable [AddCommGroup K] [Module k K] [AddCommGroup B] [Module k B]

/-- Contract the middle coalgebra factor by its counit. -/
def middleCounitTensorContraction : Q ⊗[k] (Q ⊗[k] K) →ₗ[k] Q ⊗[k] K :=
  LinearMap.lTensor Q ((TensorProduct.lid k K).toLinearMap.comp
    (Coalgebra.counit (R := k).rTensor K))

@[simp]
theorem middleCounitTensorContraction_tmul (q r : Q) (x : K) :
    middleCounitTensorContraction (q ⊗ₜ[k] (r ⊗ₜ[k] x)) =
      q ⊗ₜ[k] (Coalgebra.counit (R := k) r • x) := rfl

theorem middleCounitTensorContraction_comul (q : Q) (x : K) :
    middleCounitTensorContraction
      ((TensorProduct.assoc k Q Q K) (Coalgebra.comul (R := k) q ⊗ₜ[k] x)) =
        q ⊗ₜ[k] x := by
  rw [← (ℛ k q).eq]
  simp only [sum_tmul, map_sum, TensorProduct.assoc_tmul,
    middleCounitTensorContraction_tmul]
  have h := congrArg
    (TensorProduct.map (LinearMap.id : Q →ₗ[k] Q) (LinearMap.toSpanSingleton k K x))
    (Coalgebra.sum_tmul_counit_eq (ℛ k q))
  simpa only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply, one_smul] using h

/-- Colinearity identifies the inverse normal-basis map with a contraction
of the quotient coaction. No multiplication on the quotient is needed. -/
theorem normalBasis_coactionRetraction_eq_inverse
    (θ : Q ⊗[k] K ≃ₗ[k] B) (ρ : B →ₗ[k] Q ⊗[k] B)
    (hρ : ∀ q x, ρ (θ (q ⊗ₜ[k] x)) =
      TensorProduct.map LinearMap.id θ.toLinearMap
        ((TensorProduct.assoc k Q Q K) (Coalgebra.comul (R := k) q ⊗ₜ[k] x))) :
    (middleCounitTensorContraction (k := k) (Q := Q) (K := K)).comp
      ((TensorProduct.map LinearMap.id θ.symm.toLinearMap).comp ρ) = θ.symm.toLinearMap := by
  apply LinearMap.ext
  intro b
  obtain ⟨z, rfl⟩ := θ.surjective b
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
  | tmul q x =>
    change middleCounitTensorContraction
      (TensorProduct.map LinearMap.id θ.symm.toLinearMap (ρ (θ (q ⊗ₜ[k] x)))) =
        θ.symm (θ (q ⊗ₜ[k] x))
    rw [hρ, TensorProduct.map_map, LinearMap.comp_id, θ.symm_comp,
      TensorProduct.map_id, LinearMap.id_apply, θ.symm_apply_apply]
    exact middleCounitTensorContraction_comul q x

omit [Coalgebra k Q] in
/-- Changing only the second tensor coordinate preserves first-factor support. -/
theorem tensorProductSubspace_map_right_mem (P : Submodule k Q) (f : B →ₗ[k] K)
    {z : Q ⊗[k] B} (hz : z ∈ tensorProductSubspace P ⊤) :
    TensorProduct.map LinearMap.id f z ∈ tensorProductSubspace P ⊤ := by
  have hle : tensorProductSubspace P ⊤ ≤
      (tensorProductSubspace P ⊤).comap (TensorProduct.map LinearMap.id f) := by
    apply Submodule.map₂_le.mpr
    intro q hq b _
    exact Submodule.mem_map₂ (TensorProduct.mk k Q K) P ⊤ hq (Submodule.mem_top : f b ∈ ⊤)
  exact hle hz

/-- First-factor support of the coaction controls first-factor support in
the normal-basis coordinates. -/
theorem normalBasis_symm_mem_of_coaction_mem
    (θ : Q ⊗[k] K ≃ₗ[k] B) (ρ : B →ₗ[k] Q ⊗[k] B)
    (hρ : ∀ q x, ρ (θ (q ⊗ₜ[k] x)) =
      TensorProduct.map LinearMap.id θ.toLinearMap
        ((TensorProduct.assoc k Q Q K) (Coalgebra.comul (R := k) q ⊗ₜ[k] x)))
    (P : Submodule k Q) (b : B) (hb : ρ b ∈ tensorProductSubspace P ⊤) :
    θ.symm b ∈ tensorProductSubspace P ⊤ := by
  have h := tensorProductSubspace_map_right_mem P θ.symm.toLinearMap hb
  have hc := tensorProductSubspace_map_right_mem P
    ((TensorProduct.lid k K).toLinearMap.comp (Coalgebra.counit (R := k).rTensor K)) h
  have heq := LinearMap.congr_fun (normalBasis_coactionRetraction_eq_inverse θ ρ hρ) b
  change middleCounitTensorContraction
    (TensorProduct.map LinearMap.id θ.symm.toLinearMap (ρ b)) = θ.symm b at heq
  rw [← heq]
  exact hc

end

end HopfAmenability
