/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductCoalgebra
public import ExtensiveAmenability.ConvolutionUnits

/-! # The antipode of a cocommutative smash product -/

@[expose] public section

open Coalgebra TensorProduct WithConv

namespace HopfAmenability.SmashProduct

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [Ring R] [HopfAlgebra k R]
variable [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]

/-- Apply the counit in the acting factor. This is a coalgebra map, not
in general an algebra map. -/
def coefficientProjectionCoalgHom : SmashProduct k R H →ₗc[k] R :=
  (Coalgebra.TensorProduct.rid k k R).toCoalgHom.comp
    (((Coalgebra.counitCoalgHom k H).lTensor R).comp tensorCoalgEquiv.toCoalgHom)

/-- The canonical projection onto the acting Hopf algebra. -/
def actorProjectionCoalgHom : SmashProduct k R H →ₗc[k] H :=
  (Coalgebra.TensorProduct.lid k H).toCoalgHom.comp
    (((Coalgebra.counitCoalgHom k R).rTensor H).comp tensorCoalgEquiv.toCoalgHom)

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
@[simp]
theorem coefficientProjectionCoalgHom_tmul (r : R) (a : H) :
    coefficientProjectionCoalgHom (tmul (k := k) r a) = Coalgebra.counit (R := k) a • r := rfl

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
@[simp]
theorem actorProjectionCoalgHom_tmul (r : R) (a : H) :
    actorProjectionCoalgHom (tmul (k := k) r a) = Coalgebra.counit (R := k) r • a := rfl

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
theorem comul_tmul_repr {ι κ : Type*} {r : R} {a : H}
    (dr : Coalgebra.Repr k r ι) (da : Coalgebra.Repr k a κ) :
    Coalgebra.comul (R := k) (tmul (k := k) r a) =
      ∑ i ∈ dr.index, ∑ j ∈ da.index,
        tmul (dr.left i) (da.left j) ⊗ₜ[k] tmul (dr.right i) (da.right j) := by
  have h := CoalgHomClass.map_comp_comul_apply
    (tensorCoalgEquiv (k := k) (R := R) (H := H)).symm.toCoalgHom (r ⊗ₜ[k] a)
  change _ = Coalgebra.comul (R := k) (tmul r a) at h
  rw [← h, TensorProduct.comul_tmul, ← dr.eq, ← da.eq]
  simp only [sum_tmul, tmul_sum, map_sum, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul]
  exact Finset.sum_comm

/-- Factor the convolution identity into coefficient and actor units. -/
def identityConvolutionUnit : (WithConv (SmashProduct k R H →ₗ[k] SmashProduct k R H))ˣ :=
  convolutionUnitAlong includeLeft coefficientProjectionCoalgHom *
    convolutionUnitAlong includeRight actorProjectionCoalgHom

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
theorem identityConvolutionUnit_val :
    (identityConvolutionUnit (k := k) (R := R) (H := H)).val = toConv LinearMap.id := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  suffices ∀ z : R ⊗[k] H,
      (identityConvolutionUnit (k := k) (R := R) (H := H)).val (tensorEquiv.symm z) =
        tensorEquiv.symm z from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul r a =>
    change (((convolutionUnitAlong (includeLeft (k := k) (R := R) (H := H))
      (coefficientProjectionCoalgHom (k := k) (R := R) (H := H))).val :
        WithConv (SmashProduct k R H →ₗ[k] SmashProduct k R H)) *
      (convolutionUnitAlong (includeRight (k := k) (R := R) (H := H))
        (actorProjectionCoalgHom (k := k) (R := R) (H := H))).val)
      (tmul (k := k) r a) = tmul r a
    rw [LinearMap.convMul_apply, comul_tmul_repr (ℛ k r) (ℛ k a)]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
      convolutionUnitAlong_apply, coefficientProjectionCoalgHom_tmul,
      actorProjectionCoalgHom_tmul, map_smul, smul_mul_assoc, mul_smul_comm,
      includeLeft_mul_includeRight]
    apply (tensorEquiv (k := k) (R := R) (H := H)).injective
    simp only [map_sum, map_smul, tensorEquiv_tmul]
    have hr := congrArg (TensorProduct.rid k R) (Coalgebra.sum_tmul_counit_eq (ℛ k r))
    have ha := Coalgebra.sum_counit_smul (ℛ k a)
    simp only [map_sum, TensorProduct.rid_tmul, one_smul] at hr
    calc
      _ = (∑ i ∈ (ℛ k r).index, Coalgebra.counit (R := k) ((ℛ k r).right i) • (ℛ k r).left i) ⊗ₜ[k]
          (∑ j ∈ (ℛ k a).index, Coalgebra.counit (R := k) ((ℛ k a).left j) • (ℛ k a).right j) := by
        simp only [sum_tmul, tmul_sum, ← smul_tmul']
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg
          (fun z : R ⊗[k] H => Coalgebra.counit (R := k) ((ℛ k r).right i) • z)
          (TensorProduct.tmul_smul (R := k) (Coalgebra.counit (R := k) ((ℛ k a).left j))
            ((ℛ k r).left i) ((ℛ k a).right j)).symm
      _ = r ⊗ₜ[k] a := by rw [hr, ha]

/-- The inverse of the factored convolution identity is the smash antipode. -/
instance : HopfAlgebra k (SmashProduct k R H) :=
  HopfAlgebra.ofConvInverse (identityConvolutionUnit (k := k) (R := R) (H := H)).inv.ofConv
    (by
      rw [toConv_ofConv, ← identityConvolutionUnit_val]
      exact Units.inv_val _)
    (by
      rw [toConv_ofConv, ← identityConvolutionUnit_val]
      exact Units.val_inv _)

end

end HopfAmenability.SmashProduct
