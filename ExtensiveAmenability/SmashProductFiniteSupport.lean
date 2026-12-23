/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductFunctor
public import Amenability.FiniteTensorEnvelope

/-! # Finite coefficient supports for smash-product tests -/

@[expose] public section

namespace HopfAmenability.SmashProduct

noncomputable section

variable {k H R S : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable [Ring R] [Algebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R]
variable [Ring S] [Algebra k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S]

theorem mem_range_map_iff (f : R →ₐ[k] S) (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (b : SmashProduct k S H) :
    b ∈ LinearMap.range (map f hf).toLinearMap ↔
      tensorEquiv b ∈ LinearMap.range
        (TensorProduct.map f.toLinearMap (LinearMap.id : H →ₗ[k] H)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨tensorEquiv x, (tensorEquiv_map f hf x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨tensorEquiv.symm x, ?_⟩
    apply (tensorEquiv (k := k) (R := S) (H := H)).injective
    change tensorEquiv (map f hf (tensorEquiv.symm x)) = tensorEquiv b
    simpa only [tensorEquiv_map, LinearEquiv.apply_symm_apply] using hx

omit [Ring R] [Algebra k R] [Module H R] [IsScalarTower k H R]
  [IsHopfModuleAlgebra k H R] in
/-- Every finite smash-product test has a finite coefficient support. -/
theorem exists_finite_coefficient_support
    (F : Submodule k (SmashProduct k S H)) [FiniteDimensional k F] :
    ∃ P : Submodule k S, FiniteDimensional k P ∧
      F.map tensorEquiv.toLinearMap ≤
        LinearMap.range (TensorProduct.map P.subtype (LinearMap.id : H →ₗ[k] H)) := by
  obtain ⟨P, Q, hP, _, hPQ⟩ := exists_finite_tensor_envelope
    (F.map (tensorEquiv (k := k) (R := S) (H := H)).toLinearMap)
  refine ⟨P, hP, hPQ.trans ?_⟩
  exact TensorProduct.range_map_mono le_rfl (by simp)

end

end HopfAmenability.SmashProduct
