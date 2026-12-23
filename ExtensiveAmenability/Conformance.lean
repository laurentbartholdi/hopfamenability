/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.OrdinaryHopfModuleAmenability
public import ExtensiveAmenability.SymmetricHopfAction
public import ExtensiveAmenability.SymmetricLocalFiniteness
public import ExtensiveAmenability.ExtensiveImpliesAmenable
public import ExtensiveAmenability.ExtensiveAmenableHopfAlgebra
public import ExtensiveAmenability.ExtensiveQuotient
public import ExtensiveAmenability.ExtensiveExtension
public import ExtensiveAmenability.ExtensivePermanence

/-! # Statement checks for the extensive-amenability article

This file records only proved endpoints. The remaining coverage is tracked in
`docs/EXTENSIVE_PROGRESS.md`; importing this file is not a completeness claim.
-/

@[expose] public section

open HopfAmenability
open scoped TensorProduct SymmetricHopfAction

universe u v w x y

section OrdinaryModules

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
variable [Coalgebra.IsCocomm k H]
variable {M : Type w} [AddCommGroup M] [Module k M] [Module H M]
variable [IsScalarTower k H M]
variable {Q : Type x} [AddCommGroup Q] [Module k Q] [Module H Q]
variable [IsScalarTower k H Q]
variable {N : Type y} [AddCommGroup N] [Module k N] [Module H N]
variable [IsScalarTower k H N]

-- No coalgebra structure is present on any of M, Q, N.
example (hN : IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := N))
    (ρ : N →ₗ[k] M ⊗[k] Q) (hρinj : Function.Injective ρ)
    (hρ : ∀ (a : H) (n : N), ρ (a • n) = diagonalHopfActionBy a (ρ n)) :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := Q) :=
  hN.tensorFactor ρ hρinj hρ

example [Nontrivial M] (hH : IsAmenableHopfAlgebra (k := k) (H := H)) :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := M) :=
  isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra hH

example : IsAmenableHopfAlgebra (k := k) (H := H) ↔
    ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module H N]
      [IsScalarTower k H N] [Nontrivial N],
      IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := N) :=
  isAmenableHopfAlgebra_iff_all_nonzero_modules

example (a : H) (m : M) :
    a • SymmetricAlgebra.ι k M m = SymmetricAlgebra.ι k M (a • m) :=
  symmetric_smul_ι a m

example (hM : IsLocallyFiniteModule (k := k) (A := H) (M := M)) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := M) :=
  isExtensivelyAmenable_of_locallyFinite hM

example [FiniteDimensional k M] :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := M) :=
  isExtensivelyAmenable_of_finiteDimensional

example [Subsingleton M] :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := M) :=
  isExtensivelyAmenableModule_of_subsingleton

example [Nontrivial M]
    (hM : IsExtensivelyAmenableModule (k := k) (A := H) (M := M)) :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := M) := hM.isAmenable

-- No nonzero, finiteness, or coalgebra assumption is imposed on M.
example (hH : IsAmenableHopfAlgebra (k := k) (H := H)) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := M) :=
  isExtensivelyAmenable_of_amenableHopfAlgebra hH

example (hH : IsAmenableHopfAlgebra (k := k) (H := H)) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := H) :=
  isExtensivelyAmenable_regular_of_amenableHopfAlgebra hH

example (hM : IsExtensivelyAmenableModule (k := k) (A := H) (M := M))
    (f : M →ₗ[k] Q) (hf : ∀ (a : H) m, f (a • m) = a • f m)
    (hs : Function.Surjective f) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := Q) := hM.of_surjective f hf hs

example (hM : IsExtensivelyAmenableModule (k := k) (A := H) (M := M))
    (V : Submodule H M) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := M ⧸ V) := hM.quotient V

-- The sequence need not split as H-modules. No coalgebra on M, N, Q is assumed.
example (i : M →ₗ[k] N) (p : N →ₗ[k] Q)
    (hiH : ∀ (a : H) m, i (a • m) = a • i m)
    (hpH : ∀ (a : H) n, p (a • n) = a • p n)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    (hM : IsExtensivelyAmenableModule (k := k) (A := H) (M := M))
    (hQ : IsExtensivelyAmenableModule (k := k) (A := H) (M := Q)) :
    IsExtensivelyAmenableModule (k := k) (A := H) (M := N) :=
  isExtensivelyAmenable_of_shortExact i p hiH hpH hi hp hexact hM hQ

end OrdinaryModules

#print axioms HopfAmenability.IsAlgebraicallyAmenableModule.tensorFactor
#print axioms HopfAmenability.isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra
#print axioms HopfAmenability.isAmenableHopfAlgebra_iff_all_nonzero_modules
#print axioms HopfAmenability.symmetricModule
#print axioms SymmetricAlgebra.instHopfAlgebra
#print axioms HopfAmenability.isExtensivelyAmenable_of_locallyFinite
#print axioms HopfAmenability.isExtensivelyAmenable_of_finiteDimensional
#print axioms HopfAmenability.isExtensivelyAmenableModule_of_subsingleton
#print axioms HopfAmenability.IsExtensivelyAmenableModule.isAmenable
#print axioms HopfAmenability.SmashProduct.cleftExactSequence
#print axioms HopfAmenability.isExtensivelyAmenable_of_amenableHopfAlgebra
#print axioms HopfAmenability.isExtensivelyAmenable_regular_of_amenableHopfAlgebra
#print axioms HopfAmenability.IsExtensivelyAmenableModule.of_surjective
#print axioms HopfAmenability.IsExtensivelyAmenableModule.quotient
#print axioms HopfAmenability.NormalBasisModule.isAlgebraicallyAmenableModule
#print axioms HopfAmenability.isExtensivelyAmenable_of_shortExact
#print axioms HopfAmenability.isExtensivelyAmenable_exact_iff
#print axioms HopfAmenability.IsExtensivelyAmenableModule.submodule
#print axioms HopfAmenability.IsExtensivelyAmenableModule.of_injective
#print axioms HopfAmenability.isExtensivelyAmenable_prod_iff
