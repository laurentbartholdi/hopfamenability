/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.HopfTensorModule

/-! # Algebra objects in ordinary Hopf modules -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w

/-- The unit and product are equivariant for the counit and diagonal actions.
This is structural module-algebra compatibility, with no amenability fields. -/
class IsHopfModuleAlgebra (k : Type u) (H : Type v) (R : Type w)
    [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
    [Module H R] [IsScalarTower k H R] : Prop where
  smul_one : ∀ h : H, h • (1 : R) = algebraMap k R (Coalgebra.counit h)
  smul_mul : ∀ (h : H) (r s : R), h • (r * s) =
    LinearMap.mul' k R (diagonalHopfActionBy (k := k) (H := H) h (r ⊗ₜ[k] s))

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R]

theorem hopf_smul_mul {ι : Type*} {h : H} (d : Coalgebra.Repr k h ι) (r s : R) :
    h • (r * s) = ∑ i ∈ d.index, (d.left i • r) * (d.right i • s) := by
  rw [IsHopfModuleAlgebra.smul_mul (k := k), diagonalHopfActionBy_tmul d]
  simp only [map_sum, LinearMap.mul'_apply]

end

end HopfAmenability
