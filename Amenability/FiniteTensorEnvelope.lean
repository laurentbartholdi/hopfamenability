/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.SubmoduleFinrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Finite-dimensional envelopes in tensor products -/

@[expose] public section

open Module TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w
variable {k : Type u} {M : Type v} {Q : Type w}
variable [Field k] [AddCommGroup M] [Module k M] [AddCommGroup Q] [Module k Q]

/-- A finite-dimensional tensor subspace is supported on finite-dimensional
subspaces of both tensor factors. -/
theorem exists_finite_tensor_envelope
    (X : Submodule k (M ⊗[k] Q)) [FiniteDimensional k X] :
    ∃ (P : Submodule k M) (R : Submodule k Q),
      FiniteDimensional k P ∧ FiniteDimensional k R ∧
        X ≤ LinearMap.range (TensorProduct.mapIncl P R) := by
  let e := Module.finBasis k X
  let s : Set (M ⊗[k] Q) :=
    Set.range fun i : Fin (finrank k X) => (e i : M ⊗[k] Q)
  have hs : s.Finite := Set.finite_range _
  obtain ⟨P, R, hP, hR, hsupp⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite s hs
  let : Module.Finite k P := hP
  let : Module.Finite k R := hR
  let : FiniteDimensional k P := by infer_instance
  let : FiniteDimensional k R := by infer_instance
  refine ⟨P, R, inferInstance, inferInstance, ?_⟩
  intro x hx
  let x' : X := ⟨x, hx⟩
  have hxsum : x = ∑ i, (e.repr x') i • (e i : M ⊗[k] Q) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (e.sum_repr x')).symm
  rw [hxsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hsupp
      (show (e i : M ⊗[k] Q) ∈ s from ⟨i, rfl⟩))

end
end HopfAmenability
