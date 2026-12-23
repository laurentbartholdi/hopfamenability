/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.SymmetricFunctor
public import ExtensiveAmenability.SymmetricModuleCoalgebra
public import ExtensiveAmenability.SmashProductHopfFunctor
public import ExtensiveAmenability.SmashProductModuleCoalgebra
public import ExtensiveAmenability.HopfModuleCoalgebraRestriction
public import Amenability.AlgebraicHopfModuleAmenability
public import Amenability.TheoremB

/-! # Extensive amenability passes to module quotients -/

@[expose] public section

namespace HopfAmenability

noncomputable section

open scoped SymmetricHopfAction SmashProductAction

universe u v w x

variable {k : Type u} {A : Type v} {M : Type w} {N : Type x}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Extensive amenability descends through an equivariant surjection.
This uses the proved coalgebra quotient theorem, not ordinary-module
quotient permanence (which does not hold in general). -/
theorem IsExtensivelyAmenableModule.of_surjective
    (hM : IsExtensivelyAmenableModule (k := k) (A := A) (M := M))
    (f : M →ₗ[k] N) (hf : ∀ (a : A) m, f (a • m) = a • f m)
    (hsurj : Function.Surjective f) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := N) := by
  let B := SymmetricSmashProduct (k := k) (A := A) (M := M)
  let C := SymmetricSmashProduct (k := k) (A := A) (M := N)
  let q := symmetricMapHopfHom f
  let φ : HopfAlgebraHom (k := k) (H := B) C :=
    SmashProduct.mapHopfHom q (symmetricMap_smul f hf)
  let restrictedModule := Module.compHom (SymmetricAlgebra k N) φ.toAlgHom.toRingHom
  let : SMul B (SymmetricAlgebra k N) := restrictedModule.toSMul
  let : Module B (SymmetricAlgebra k N) := restrictedModule
  let : IsScalarTower k B (SymmetricAlgebra k N) :=
    IsScalarTower.of_algebraMap_smul (fun c r => by
      change φ.toAlgHom (algebraMap k B c) • r = c • r
      rw [AlgHom.commutes, IsScalarTower.algebraMap_smul])
  let : IsHopfModuleCoalgebra k B (SymmetricAlgebra k N) :=
    isHopfModuleCoalgebra_restrict φ (fun _ _ => rfl)
  have hq : IsHopfModuleMap (H := B) q.toCoalgHom.toLinearMap := by
    intro b r
    exact SmashProduct.map_smul q.toAlgHom (symmetricMap_smul f hf) b r
  have hsource : IsAmenableHopfModuleCoalgebra (k := k) (H := B)
      (M := SymmetricAlgebra k M) :=
    HasActionFolnerSubspaces.isAmenableHopfModuleCoalgebra
      (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp hM)
  have htarget := IsAmenableHopfModuleCoalgebra.of_surjective_coalgHom
    q.toCoalgHom hq (symmetricMap_surjective f hsurj) hsource
  have hord : IsAlgebraicallyAmenableModule (k := k) (A := B)
      (Q := SymmetricAlgebra k N) :=
    isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mpr
      htarget.hasActionFolnerSubspaces
  exact hord.descend_algebra φ.toAlgHom (fun _ _ => rfl)
    (SmashProduct.map_surjective q.toAlgHom (symmetricMap_smul f hf)
      (symmetricMap_surjective f hsurj))

/-- Extensive amenability is invariant under equivariant linear equivalence. -/
theorem isExtensivelyAmenableModule_iff_of_equiv
    (e : M ≃ₗ[k] N) (he : ∀ (a : A) m, e (a • m) = a • e m) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) ↔
      IsExtensivelyAmenableModule (k := k) (A := A) (M := N) := by
  constructor
  · intro h
    exact h.of_surjective e.toLinearMap he e.surjective
  · intro h
    apply h.of_surjective e.symm.toLinearMap ?_ e.symm.surjective
    intro a n
    apply e.injective
    simp [he]

omit [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] in
/-- The quotient by any invariant subspace is extensively amenable. -/
theorem IsExtensivelyAmenableModule.quotient
    (hM : IsExtensivelyAmenableModule (k := k) (A := A) (M := M))
    (V : Submodule A M) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M ⧸ V) :=
  hM.of_surjective (V.mkQ.restrictScalars k) (fun a m => V.mkQ.map_smul a m)
    V.mkQ_surjective

end

end HopfAmenability
