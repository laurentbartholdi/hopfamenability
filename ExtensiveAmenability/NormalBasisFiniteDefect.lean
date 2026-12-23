/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.NormalBasisCoaction
public import Amenability.HopfModuleMap
public import Amenability.HopfActionSubspace
public import Amenability.HopfAlgebraHom

/-! # Finite defects in coalgebra normal forms

The quotient is a module coalgebra, not necessarily a Hopf algebra. Thus the
argument does not require the inducing Hopf subalgebra to be normal.
-/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

variable {k B Q K : Type*} [Field k] [Ring B] [HopfAlgebra k B]
variable [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
variable [Module B Q] [IsScalarTower k B Q]
variable [AddCommGroup K] [Module k K]

/-- The left quotient coaction associated with a coalgebra map. -/
def quotientCoalgebraCoaction (π : B →ₗc[k] Q) : B →ₗ[k] Q ⊗[k] B :=
  (TensorProduct.map π.toLinearMap LinearMap.id).comp (Coalgebra.comul (R := k))

/-- Multiplication of two finite subcoalgebras controls the first coordinate
of the quotient coaction using only equivariance of the quotient map. -/
theorem quotientCoalgebraCoaction_mul_section_mem
    (π : B →ₗc[k] Q) (hπ : IsHopfModuleMap (H := B) π.toLinearMap)
    (σ : Q →ₗc[k] B) (hσ : ∀ q, π (σ q) = q)
    (F : FiniteSubcoalgebra k B) (C : FiniteSubcoalgebra k Q)
    (b : B) (hb : b ∈ F.carrier) (c : Q) (hc : c ∈ C.carrier) :
    quotientCoalgebraCoaction π (b * σ c) ∈
      tensorProductSubspace (actionSubspace F.carrier C.carrier) ⊤ := by
  obtain ⟨zb, hzb⟩ := F.isSubcoalgebra hb
  obtain ⟨zc, hzc⟩ := C.isSubcoalgebra hc
  change TensorProduct.map π.toLinearMap LinearMap.id
      (Coalgebra.comul (R := k) (b * σ c)) ∈ _
  rw [Bialgebra.comul_mul,
    show Coalgebra.comul (R := k) (σ c) =
      TensorProduct.map σ.toLinearMap σ.toLinearMap (Coalgebra.comul (R := k) c) from
      (CoalgHomClass.map_comp_comul_apply σ c).symm, ← hzb, ← hzc]
  clear hzb hzc hb hc b c
  induction zb using TensorProduct.inductionOn with
  | add p q hp hq =>
    simp only [map_add, add_mul]
    exact (tensorProductSubspace _ _).add_mem hp hq
  | tmul b₁ b₂ =>
    induction zc using TensorProduct.inductionOn with
    | add p q hp hq =>
      simp only [map_add, mul_add]
      exact (tensorProductSubspace _ _).add_mem hp hq
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.id_apply]
      change π ((b₁ : B) * σ (c₁ : Q)) ⊗ₜ[k] ((b₂ : B) * σ (c₂ : Q)) ∈ _
      rw [show π ((b₁ : B) * σ (c₁ : Q)) = (b₁ : B) • (c₁ : Q) by
        rw [show π ((b₁ : B) * σ (c₁ : Q)) = (b₁ : B) • π (σ (c₁ : Q)) from
          hπ b₁ (σ c₁), hσ]]
      apply Submodule.mem_map₂ (TensorProduct.mk k Q B)
      · rw [actionSubspace_eq_map₂]
        exact Submodule.mem_map₂ (Algebra.lsmul k k Q).toLinearMap
          F.carrier C.carrier b₁.2 c₁.2
      · trivial

/-- A finite test acting on a finite coalgebra section uses only finitely
many kernel coordinates, without enlarging its quotient support. -/
theorem exists_finite_normalBasis_defect
    (π : B →ₗc[k] Q) (hπ : IsHopfModuleMap (H := B) π.toLinearMap)
    (σ : Q →ₗc[k] B) (hσ : ∀ q, π (σ q) = q)
    (θ : Q ⊗[k] K ≃ₗ[k] B)
    (hθ : ∀ q x, quotientCoalgebraCoaction π (θ (q ⊗ₜ[k] x)) =
      TensorProduct.map LinearMap.id θ.toLinearMap
        ((TensorProduct.assoc k Q Q K) (Coalgebra.comul (R := k) q ⊗ₜ[k] x)))
    (F : FiniteSubcoalgebra k B) (C : FiniteSubcoalgebra k Q) :
    ∃ T : Submodule k K, FiniteDimensional k T ∧
      (actionSubspace F.carrier (C.carrier.map σ.toLinearMap)).map θ.symm.toLinearMap ≤
        tensorProductSubspace (actionSubspace F.carrier C.carrier) T := by
  let X := actionSubspace F.carrier (C.carrier.map σ.toLinearMap)
  let X' := X.map θ.symm.toLinearMap
  let D := actionSubspace F.carrier C.carrier
  let : FiniteDimensional k X := finiteDimensional_actionSubspace _ _
  let : FiniteDimensional k X' := by dsimp [X']; infer_instance
  have hX' : X' ≤ tensorProductSubspace D ⊤ := by
    rintro _ ⟨b, hb, rfl⟩
    apply normalBasis_symm_mem_of_coaction_mem θ (quotientCoalgebraCoaction π) hθ D
    change b ∈ actionSubspace F.carrier (C.carrier.map σ.toLinearMap) at hb
    rw [actionSubspace_eq_map₂] at hb
    let Good := (tensorProductSubspace D (⊤ : Submodule k B)).comap
      (quotientCoalgebraCoaction π)
    apply (show Submodule.map₂ (Algebra.lsmul k k B).toLinearMap F.carrier
        (C.carrier.map σ.toLinearMap) ≤ Good from Submodule.map₂_le.mpr ?_) hb
    rintro f hf _ ⟨c, hc, rfl⟩
    exact quotientCoalgebraCoaction_mul_section_mem π hπ σ hσ F C f hf c hc
  exact exists_finite_right_tensor_support D X' hX'

section Colinearity

variable {L : Type*} [Ring L] [HopfAlgebra k L]

omit [Module B Q] [IsScalarTower k B Q] in
/-- The counit formula for the quotient implies colinearity of the normal
form. It is enough that the section and inclusion preserve coproducts. -/
theorem quotientCoalgebraCoaction_normalBasis_tmul
    (π : B →ₗc[k] Q) (σ : Q →ₗc[k] B)
    (i : HopfAlgebraHom (k := k) (H := L) B) (θ : Q ⊗[k] L ≃ₗ[k] B)
    (hθ : ∀ q x, θ (q ⊗ₜ[k] x) = σ q * i x)
    (hπ : ∀ q x, π (σ q * i x) = Coalgebra.counit (R := k) x • q)
    (q : Q) (x : L) :
    quotientCoalgebraCoaction π (θ (q ⊗ₜ[k] x)) =
      TensorProduct.map LinearMap.id θ.toLinearMap
        ((TensorProduct.assoc k Q Q L) (Coalgebra.comul (R := k) q ⊗ₜ[k] x)) := by
  change TensorProduct.map π.toLinearMap LinearMap.id
    (Coalgebra.comul (R := k) (θ (q ⊗ₜ[k] x))) = _
  rw [hθ, Bialgebra.comul_mul,
    show Coalgebra.comul (R := k) (σ q) =
      TensorProduct.map σ.toLinearMap σ.toLinearMap (Coalgebra.comul (R := k) q) from
        (CoalgHomClass.map_comp_comul_apply σ q).symm,
    show Coalgebra.comul (R := k) (i x) =
      TensorProduct.map i.toAlgHom.toLinearMap i.toAlgHom.toLinearMap
        (Coalgebra.comul (R := k) x) from (LinearMap.congr_fun i.map_comul x).symm]
  have hx : (TensorProduct.lid k L)
      (Coalgebra.counit (R := k).rTensor L (Coalgebra.comul (R := k) x)) = x := by simp
  conv_rhs => rw [← hx]
  hopf_tensor_induction Coalgebra.comul (R := k) q with q₁ q₂
  hopf_tensor_induction Coalgebra.comul (R := k) x with x₁ x₂
  simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.id_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.assoc_tmul, LinearEquiv.coe_coe]
  change π (σ q₁ * i x₁) ⊗ₜ[k] (σ q₂ * i x₂) =
    q₁ ⊗ₜ[k] θ (q₂ ⊗ₜ[k] (Coalgebra.counit (R := k) x₁ • x₂))
  rw [hπ, hθ, map_smul, mul_smul_comm, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

end Colinearity

end

end HopfAmenability
