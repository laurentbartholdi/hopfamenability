/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.UniversalEnvelopingPBW

/-! # The structural coalgebra map induced by an ordinary Lie map -/

open Coalgebra Module TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w
variable {k : Type u} {L : Type v}
variable [Field k] [LieRing L] [LieAlgebra k L]

/-- A Lie homomorphism induces a coalgebra morphism between enveloping
coalgebras.  This PBW-independent version is available to the extension
construction before the amenability-specific `ueaMap` abbreviation. -/
noncomputable def UniversalEnvelopingAlgebra.pbwMapCoalgHom
    {Q : Type w} [LieRing Q] [LieAlgebra k Q] (f : L →ₗ⁅k⁆ Q) :
    UniversalEnvelopingAlgebra k L →ₗc[k]
      UniversalEnvelopingAlgebra k Q where
  toLinearMap := (UniversalEnvelopingAlgebra.pbwMap f).toLinearMap
  counit_comp := by
    apply LinearMap.ext
    intro a
    have heq : (Coalgebra.eps (L := Q)).comp
        (UniversalEnvelopingAlgebra.pbwMap f) =
        Coalgebra.eps (L := L) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply DFunLike.ext _ _
      intro x
      change Coalgebra.eps
          (UniversalEnvelopingAlgebra.pbwMap f
            (UniversalEnvelopingAlgebra.ι k x)) =
        Coalgebra.eps (UniversalEnvelopingAlgebra.ι k x)
      rw [UniversalEnvelopingAlgebra.pbwMap_iota,
        Coalgebra.eps_iota, Coalgebra.eps_iota]
    exact DFunLike.congr_fun heq a
  map_comp_comul := by
    apply LinearMap.ext
    intro a
    have heq :
        (Algebra.TensorProduct.map
          (UniversalEnvelopingAlgebra.pbwMap f)
          (UniversalEnvelopingAlgebra.pbwMap f)).comp
            (Coalgebra.delta (L := L)) =
          (Coalgebra.delta (L := Q)).comp
            (UniversalEnvelopingAlgebra.pbwMap f) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply DFunLike.ext _ _
      intro x
      change Algebra.TensorProduct.map
          (UniversalEnvelopingAlgebra.pbwMap f)
          (UniversalEnvelopingAlgebra.pbwMap f)
          (Coalgebra.delta (UniversalEnvelopingAlgebra.ι k x)) =
        Coalgebra.delta
          (UniversalEnvelopingAlgebra.pbwMap f
            (UniversalEnvelopingAlgebra.ι k x))
      rw [Coalgebra.delta_iota]
      simp only [map_add, Algebra.TensorProduct.map_tmul, map_one]
      rw [UniversalEnvelopingAlgebra.pbwMap_iota,
        Coalgebra.delta_iota]
    exact DFunLike.congr_fun heq a

@[simp]
theorem UniversalEnvelopingAlgebra.pbwMapCoalgHom_apply
    {Q : Type w} [LieRing Q] [LieAlgebra k Q] (f : L →ₗ⁅k⁆ Q)
    (a : UniversalEnvelopingAlgebra k L) :
    UniversalEnvelopingAlgebra.pbwMapCoalgHom f a =
      UniversalEnvelopingAlgebra.pbwMap f a :=
  rfl

end

end HopfAmenability
