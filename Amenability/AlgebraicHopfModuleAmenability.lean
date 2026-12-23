/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.AlgebraicModuleAmenability
public import Amenability.HopfModuleCoalgebraAmenability

/-! # Agreement of ordinary algebraic and Hopf-module Følner predicates -/

@[expose] public section

namespace HopfAmenability

universe u v w

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]

theorem algebraModuleExpansion_eq_actionExpansion
    (F : Submodule k H) (E : Submodule k M) :
    algebraModuleExpansion F E = actionExpansion F E := by
  rw [algebraModuleExpansion, actionExpansion, actionSubspace_eq_map₂]

/-- Both predicates describe the same ordinary module; no coalgebra on it is needed. -/
theorem isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := M) ↔
      HasActionFolnerSubspaces (k := k) (H := H) (M := M) := by
  simp only [IsAlgebraicallyAmenableModule, HasActionFolnerSubspaces,
    algebraModuleExpansion_eq_actionExpansion]

end HopfAmenability
