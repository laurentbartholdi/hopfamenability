/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.HopfAlgebraHom
public import Amenability.HopfModuleCoalgebra

/-! # Restricting a module coalgebra along a Hopf morphism -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

variable {k B C M : Type*} [Field k]
variable [Ring B] [HopfAlgebra k B] [Ring C] [HopfAlgebra k C]
variable [AddCommGroup M] [Module k M] [Coalgebra k M]
variable [Module B M] [IsScalarTower k B M]
variable [Module C M] [IsScalarTower k C M] [IsHopfModuleCoalgebra k C M]

/-- A compatible restriction of the acting Hopf algebra preserves the
module-coalgebra identities. -/
theorem isHopfModuleCoalgebra_restrict
    (f : HopfAlgebraHom (k := k) (H := B) C)
    (hf : ∀ (b : B) (m : M), b • m = f b • m) : IsHopfModuleCoalgebra k B M := by
  let g : B ⊗[k] M →ₗc[k] M :=
    (hopfModuleActionCoalgHom (k := k) (H := C) (M := M)).comp
      (f.toCoalgHom.rTensor M)
  have hg : g.toLinearMap = hopfModuleAction (k := k) (H := B) (M := M) := by
    ext b m
    change f b • m = b • m
    exact (hf b m).symm
  constructor
  · rw [← hg]
    exact CoalgHomClass.counit_comp g
  · rw [← hg]
    exact (CoalgHomClass.map_comp_comul g).symm

end

end HopfAmenability
