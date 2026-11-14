/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Algebra.Lie.UniversalEnveloping

/-! # Ordinary UEA equivalences induced by actual Lie equivalences -/

namespace UniversalEnvelopingAlgebra

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing M] [LieAlgebra k M]

def ofLieEquiv (e : L ≃ₗ⁅k⁆ M) :
    UniversalEnvelopingAlgebra k L ≃ₐ[k] UniversalEnvelopingAlgebra k M :=
  AlgEquiv.ofAlgHom (lift k ((ι k).comp e.toLieHom))
    (lift k ((ι k).comp e.symm.toLieHom))
    (by
      apply hom_ext
      apply LieHom.ext
      intro x
      simp [LieHom.comp_apply])
    (by
      apply hom_ext
      apply LieHom.ext
      intro x
      simp [LieHom.comp_apply])

@[simp]
theorem ofLieEquiv_ι (e : L ≃ₗ⁅k⁆ M) (x : L) : ofLieEquiv e (ι k x) = ι k (e x) :=
  lift_ι_apply k _ x

@[simp]
theorem ofLieEquiv_symm_ι (e : L ≃ₗ⁅k⁆ M) (x : M) :
    (ofLieEquiv e).symm (ι k x) = ι k (e.symm x) := lift_ι_apply k _ x

end

end UniversalEnvelopingAlgebra
