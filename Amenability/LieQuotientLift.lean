/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.ElementaryLieAlgebra

/-! # The universal property of the quotient by a Lie ideal -/

namespace HopfAmenability.LieIdeal

noncomputable section

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing M] [LieAlgebra k M]

/-- Factor a genuine Lie homomorphism through a Lie-ideal quotient. -/
def quotientLift (I : _root_.LieIdeal k L) (f : L →ₗ⁅k⁆ M) (hf : I ≤ f.ker) :
    L ⧸ I →ₗ⁅k⁆ M where
  __ := I.toSubmodule.liftQ f.toLinearMap (fun _ hx => hf hx)
  map_lie' := by
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => exact f.map_lie x y

@[simp]
theorem quotientLift_mk (I : _root_.LieIdeal k L) (f : L →ₗ⁅k⁆ M) (hf : I ≤ f.ker) (x : L) :
    quotientLift I f hf (quotientMkLieHom I x) = f x := rfl

theorem quotientLift_comp_mk (I : _root_.LieIdeal k L) (f : L →ₗ⁅k⁆ M) (hf : I ≤ f.ker) :
    (quotientLift I f hf).comp (quotientMkLieHom I) = f := by
  ext x
  rfl

theorem quotient_hom_ext (I : _root_.LieIdeal k L) {f g : L ⧸ I →ₗ⁅k⁆ M}
    (h : f.comp (quotientMkLieHom I) = g.comp (quotientMkLieHom I)) : f = g := by
  apply LieHom.ext
  intro q
  obtain ⟨x, rfl⟩ := quotientMkLieHom_surjective I q
  exact LieHom.congr_fun h x

def quotientCongr {I J : _root_.LieIdeal k L} (h : I = J) : (L ⧸ I) ≃ₗ⁅k⁆ (L ⧸ J) := by
  subst J
  exact LieEquiv.refl

@[simp]
theorem quotientCongr_mk {I J : _root_.LieIdeal k L} (h : I = J) (x : L) :
    quotientCongr h (quotientMkLieHom I x) = quotientMkLieHom J x := by
  subst J
  rfl

end

end HopfAmenability.LieIdeal

namespace LieHom

noncomputable section

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing M] [LieAlgebra k M]

def quotKerEquivOfSurjective (f : L →ₗ⁅k⁆ M) (hf : Function.Surjective f) :
    (L ⧸ f.ker) ≃ₗ⁅k⁆ M where
  __ := f.toLinearMap.quotKerEquivOfSurjective hf
  map_lie' := by
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => exact f.map_lie x y

@[simp]
theorem quotKerEquivOfSurjective_mk (f : L →ₗ⁅k⁆ M) (hf : Function.Surjective f) (x : L) :
    f.quotKerEquivOfSurjective hf (HopfAmenability.LieIdeal.quotientMkLieHom f.ker x) = f x := rfl

end

end LieHom
