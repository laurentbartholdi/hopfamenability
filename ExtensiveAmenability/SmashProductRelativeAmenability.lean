/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductRelativeCoalgebra
public import ExtensiveAmenability.SmashProductModuleCoalgebra
public import ExtensiveAmenability.HopfModuleCoalgebraRestriction
public import ExtensiveAmenability.NormalBasisInduction

/-! # Amenability transfer through relative smash-product normal forms -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

open scoped SmashProductAction

variable {k H R S T : Type*} [Field k]
variable [Ring H] [HopfAlgebra k H] [IsCocomm k H]
variable [Ring R] [HopfAlgebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]
variable [Ring S] [HopfAlgebra k S] [IsCocomm k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S] [IsHopfModuleCoalgebra k H S]
variable [Ring T] [HopfAlgebra k T] [Module H T] [IsScalarTower k H T]
variable [IsHopfModuleAlgebra k H T] [IsHopfModuleCoalgebra k H T]

/-- A coefficient coalgebra decomposition, with a possibly non-equivariant
section, transfers amenability from the two coefficient modules. -/
theorem isAlgebraicallyAmenableModule_of_relativeNormalForm
    (f : HopfAlgebraHom (k := k) (H := R) S)
    (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (p : HopfAlgebraHom (k := k) (H := S) T)
    (hp : ∀ (a : H) r, p (a • r) = a • p r)
    (s : HopfAlgebraHom (k := k) (H := T) S)
    (hpf : ∀ r, p (f r) = algebraMap k T (Coalgebra.counit (R := k) r))
    (hps : ∀ t, p (s t) = t) (e : T ⊗[k] R ≃ₗ[k] S)
    (he : ∀ t r, e (t ⊗ₜ[k] r) = s t * f r)
    (hR : IsAlgebraicallyAmenableModule (k := k) (A := SmashProduct k R H) (Q := R))
    (hT : IsAlgebraicallyAmenableModule (k := k) (A := SmashProduct k T H) (Q := T)) :
    IsAlgebraicallyAmenableModule (k := k) (A := SmashProduct k S H) (Q := S) := by
  let φ := mapHopfHom p hp
  let restrictedModule := Module.compHom T φ.toAlgHom.toRingHom
  let : SMul (SmashProduct k S H) T := restrictedModule.toSMul
  let : Module (SmashProduct k S H) T := restrictedModule
  let : IsScalarTower k (SmashProduct k S H) T :=
    IsScalarTower.of_algebraMap_smul (fun c t => by
      change φ.toAlgHom (algebraMap k (SmashProduct k S H) c) • t = c • t
      rw [AlgHom.commutes, IsScalarTower.algebraMap_smul])
  let : IsHopfModuleCoalgebra k (SmashProduct k S H) T :=
    isHopfModuleCoalgebra_restrict φ (fun _ _ => rfl)
  let n := relativeCoalgebraNormalBasis f hf p hp s hpf hps e he (fun _ _ => rfl)
  let d : NormalBasisModule n R S := {
    generatorMap := f.toAlgHom.toLinearMap
    generatorMap_equivariant := fun x r => map_smul f.toAlgHom hf x r
    equiv := e
    equiv_tmul := by
      intro t r
      change e (t ⊗ₜ[k] r) =
        includeLeftCoalgHom (k := k) (H := H) (s.toCoalgHom t) • f r
      rw [HopfAlgebraHom.toCoalgHom_apply, includeLeftCoalgHom_apply, includeLeft_smul]
      exact he t r }
  exact d.isAlgebraicallyAmenableModule
    (hT.restrict_algebra φ.toAlgHom (fun _ _ => rfl)) hR

end

end HopfAmenability.SmashProduct
