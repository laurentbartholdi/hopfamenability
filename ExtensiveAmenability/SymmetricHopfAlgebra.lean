/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # The primitive Hopf algebra on a symmetric algebra -/

@[expose] public section

namespace SymmetricAlgebra

open scoped TensorProduct

variable (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M]

/-- The antipode negates each primitive generator. -/
noncomputable def antipodeAlgHom :
    SymmetricAlgebra k M →ₐ[k] SymmetricAlgebra k M :=
  lift (-ι k M)

@[simp]
theorem antipodeAlgHom_ι (m : M) :
    antipodeAlgHom k M (ι k M m) = -ι k M m := by
  simp [antipodeAlgHom]

noncomputable instance instHopfAlgebra : HopfAlgebra k (SymmetricAlgebra k M) :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom k M)
    (by
      ext m
      simp [Bialgebra.comulAlgHom_apply, algebraMapInv_ι,
        Algebra.TensorProduct.lift])
    (by
      ext m
      simp [Bialgebra.comulAlgHom_apply, algebraMapInv_ι])

@[simp]
theorem antipode_ι (m : M) :
    HopfAlgebra.antipode k (ι k M m) = -ι k M m :=
  antipodeAlgHom_ι k M m

end SymmetricAlgebra
