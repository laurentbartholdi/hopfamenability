/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ConvolutionFunctor
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Convolution units supplied by a Hopf algebra -/

@[expose] public section

open WithConv

namespace HopfAmenability

noncomputable section

variable {k H C R : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup C] [Module k C] [Coalgebra k C] [Ring R] [Algebra k R]

/-- The identity has the antipode as its convolution inverse. -/
def convolutionIdentityUnit : (WithConv (H →ₗ[k] H))ˣ where
  val := toConv LinearMap.id
  inv := toConv (HopfAlgebra.antipode k)
  val_inv := LinearMap.id_mul_antipode
  inv_val := LinearMap.antipode_mul_id

/-- An algebra map after a coalgebra map is convolution-invertible when
the intermediate object is a Hopf algebra. -/
def convolutionUnitAlong (f : H →ₐ[k] R) (p : C →ₗc[k] H) :
    (WithConv (C →ₗ[k] R))ˣ :=
  Units.map ((convolutionPostAlgHom f).comp (convolutionPreAlgHom p)).toMonoidHom
    (convolutionIdentityUnit (k := k) (H := H))

@[simp]
theorem convolutionUnitAlong_apply (f : H →ₐ[k] R) (p : C →ₗc[k] H) (c : C) :
    (convolutionUnitAlong f p).val c = f (p c) := rfl

end

end HopfAmenability
