/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.SymmetricModuleCoalgebra
public import ExtensiveAmenability.SmashProductExactSequence
public import ExtensiveAmenability.AlgebraGrowthAmenability
public import ExtensiveAmenability.OrdinaryHopfModuleAmenability
public import Amenability.TheoremE

/-! # Every module over an amenable Hopf algebra is extensively amenable

This is Theorem D (`thm:amen=>reg`) of the extensive-amenability article.
Only the proved forward direction of the cleft-extension theorem is used;
the projectivity assumption in the converse is not a dependency.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

open scoped SymmetricHopfAction SmashProductAction

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Every ordinary module over an amenable cocommutative Hopf algebra is
extensively amenable, including the zero module. -/
theorem isExtensivelyAmenable_of_amenableHopfAlgebra
    (hA : IsAmenableHopfAlgebra (k := k) (H := A)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  have hR : IsAmenableHopfAlgebra (k := k) (H := SymmetricAlgebra k M) :=
    isAmenableHopfAlgebra_of_commutative
  have hB : IsAmenableHopfAlgebra (k := k)
      (H := SymmetricSmashProduct (k := k) (A := A) (M := M)) :=
    isAmenableHopfAlgebra_cleftExtension_of_components
      (SmashProduct.cleftExactSequence (k := k) (R := SymmetricAlgebra k M) (H := A)) hR hA
  exact isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra hB

omit [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] in
/-- In particular, the regular module of an amenable cocommutative Hopf
algebra is extensively amenable. -/
theorem isExtensivelyAmenable_regular_of_amenableHopfAlgebra
    (hA : IsAmenableHopfAlgebra (k := k) (H := A)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := A) :=
  isExtensivelyAmenable_of_amenableHopfAlgebra hA

end

end HopfAmenability
