/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductFunctor
public import ExtensiveAmenability.SmashProductHopf
public import Amenability.HopfAlgebraHom

/-! # Hopf functoriality of the smash product -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

variable {k H R S : Type*} [Field k]
variable [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [Ring R] [HopfAlgebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]
variable [Ring S] [HopfAlgebra k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S] [IsHopfModuleCoalgebra k H S]

/-- The tensor-coalgebra map induced by a coefficient Hopf map. -/
def mapCoalgHom (f : HopfAlgebraHom (k := k) (H := R) S) :
    SmashProduct k R H →ₗc[k] SmashProduct k S H :=
  (tensorCoalgEquiv (k := k) (R := S) (H := H)).symm.toCoalgHom.comp
    ((f.toCoalgHom.rTensor H).comp
      (tensorCoalgEquiv (k := k) (R := R) (H := H)).toCoalgHom)

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R]
  [IsHopfModuleCoalgebra k H S] in
theorem map_toLinearMap (f : HopfAlgebraHom (k := k) (H := R) S)
    (hf : ∀ (a : H) r, f (a • r) = a • f r) :
    (map f.toAlgHom hf).toLinearMap = (mapCoalgHom (H := H) f).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (tensorEquiv (k := k) (R := S) (H := H)).injective
  rw [AlgHom.toLinearMap_apply, tensorEquiv_map]
  rfl

/-- The induced smash map respects the actual Hopf structures. -/
def mapHopfHom (f : HopfAlgebraHom (k := k) (H := R) S)
    (hf : ∀ (a : H) r, f (a • r) = a • f r) :
    HopfAlgebraHom (k := k) (H := SmashProduct k R H) (SmashProduct k S H) where
  toAlgHom := map f.toAlgHom hf
  map_counit := by
    rw [map_toLinearMap]
    exact CoalgHomClass.counit_comp (mapCoalgHom (H := H) f)
  map_comul := by
    rw [map_toLinearMap]
    exact CoalgHomClass.map_comp_comul (mapCoalgHom (H := H) f)

end

end HopfAmenability.SmashProduct
