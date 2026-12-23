/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.AlgebraicModuleAmenability
public import ExtensiveAmenability.SymmetricHopfAction
public import ExtensiveAmenability.SmashProduct

/-!
# Symmetric extensive amenability

Definition A of the extensive-amenability manuscript: the symmetric algebra
is an amenable module for its actual smash product with the acting Hopf algebra.
The multiplication and action used here are proved constructions, not fields
encoding amenability.
-/

@[expose] public section

namespace HopfAmenability

open scoped SymmetricHopfAction SmashProductAction

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The symmetric smash algebra, with the action induced from the given module. -/
abbrev SymmetricSmashProduct := SmashProduct k (SymmetricAlgebra k M) A

/-- Symmetric extensive amenability, including the zero module. -/
def IsExtensivelyAmenableModule : Prop :=
  IsAlgebraicallyAmenableModule (k := k)
    (A := SymmetricSmashProduct (k := k) (A := A) (M := M))
    (Q := SymmetricAlgebra k M)

omit [Module A M] [IsScalarTower k A M] in
/-- The symmetric algebra of the zero vector space consists of constants. -/
theorem symmetricAlgebra_algebraMap_surjective_of_subsingleton [Subsingleton M] :
    Function.Surjective (algebraMap k (SymmetricAlgebra k M)) := by
  intro r
  induction r using SymmetricAlgebra.induction with
  | algebraMap c => exact ⟨c, rfl⟩
  | ι m =>
    refine ⟨0, ?_⟩
    rw [Subsingleton.elim m 0, map_zero, map_zero]
  | add r s hr hs =>
    obtain ⟨c, rfl⟩ := hr
    obtain ⟨d, rfl⟩ := hs
    exact ⟨c + d, map_add _ c d⟩
  | mul r s hr hs =>
    obtain ⟨c, rfl⟩ := hr
    obtain ⟨d, rfl⟩ := hs
    exact ⟨c * d, map_mul _ c d⟩

/-- The zero module is extensively amenable, in contrast to ordinary amenability. -/
theorem isExtensivelyAmenableModule_of_subsingleton [Subsingleton M] :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  let : FiniteDimensional k (SymmetricAlgebra k M) :=
    FiniteDimensional.of_surjective (Algebra.linearMap k (SymmetricAlgebra k M))
      symmetricAlgebra_algebraMap_surjective_of_subsingleton
  exact isAlgebraicallyAmenableModule_of_finiteDimensional

end

end HopfAmenability
