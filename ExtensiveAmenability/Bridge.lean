/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import ExtensiveAmenability.ExtensiveExactSequence
public import ExtensiveAmenability.ExtensiveAmenableHopfAlgebra
public import ExtensiveAmenability.ExtensiveImpliesAmenable
public import ExtensiveAmenability.SymmetricLocalFiniteness
public import Mathlib.Tactic.TFAE

/-! # From the action formulation to the smash product -/

@[expose] public section

open HopfAmenability Module
open scoped SymmetricHopfAction SmashProductAction

namespace ExtensiveAmenability

universe u v w

theorem amenable_iff {k : Type u} {A : Type v} {M : Type w} [Field k]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] :
    Amenable k A M ↔ IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := M) :=
  isAlgebraicallyAmenableModule_iff_strict.symm

section Hopf

variable {k : Type u} {A : Type v} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]


theorem extAmenable_iff {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] :
    ExtAmenable k A M ↔ IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  unfold IsExtensivelyAmenableModule
  rw [isAlgebraicallyAmenableModule_iff_strict]
  rfl

theorem amenable_regular_iff : Amenable k A A ↔ IsAmenableHopfAlgebra (k := k) (H := A) :=
  amenable_iff.trans (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.trans
    isAmenableHopfAlgebra_iff_algebraicallyAmenable.symm)

namespace Bridge

/-- **Proposition B.** Locally finite modules are extensively amenable. -/
theorem propositionB {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M]
    (hM : ∀ V : Submodule k M, FiniteDimensional k V →
      ∃ W : Submodule A M, V ≤ W.restrictScalars k ∧ FiniteDimensional k W) :
    ExtAmenable k A M :=
  by
  apply extAmenable_iff.mpr
  apply isExtensivelyAmenable_of_locallyFinite
  intro V hV
  obtain ⟨W, hVW, hW⟩ := hM V hV
  exact ⟨W.restrictScalars k, hW, hVW, fun a _ hx => W.smul_mem a hx⟩

/-- **Theorem C.** Nonzero extensively amenable modules are amenable. -/
theorem theoremC {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [Nontrivial M] (hM : ExtAmenable k A M) :
    Amenable k A M :=
  amenable_iff.mpr (extAmenable_iff.mp hM).isAmenable

/-- **Theorem D.** For a cocommutative Hopf algebra `A`, the following are
equivalent: `A` is amenable; every `A`-module (in the universe of `A`) is
extensively amenable; the regular module is extensively amenable. -/
theorem theoremD : List.TFAE
    [Amenable k A A,
     ∀ (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M],
       ExtAmenable k A M,
     ExtAmenable k A A] :=
  by
  tfae_have 1 → 2 := by
    intro h M _ _ _ _
    exact extAmenable_iff.mpr
      (isExtensivelyAmenable_of_amenableHopfAlgebra (amenable_regular_iff.mp h))
  tfae_have 2 → 3 := fun h => h A
  tfae_have 3 → 1 := by
    let : Nontrivial A := ⟨⟨0, 1, fun h01 => by
      have := congrArg (Coalgebra.counit (R := k)) h01
      simp at this⟩⟩
    exact fun h => theoremC h
  tfae_finish

/-- **Theorem D**, (1) ⇒ (2) without restriction on the universe of the module. -/
theorem theoremD_module {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (hA : Amenable k A A) : ExtAmenable k A M :=
  extAmenable_iff.mpr
    (isExtensivelyAmenable_of_amenableHopfAlgebra (amenable_regular_iff.mp hA))

/-- **Theorem E.** For an exact sequence `0 → M → N → P → 0`, the module `N` is
extensively amenable if and only if `M` and `P` are. -/
theorem theoremE {M : Type w} {N : Type w} {P : Type w}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    (i : M →ₗ[A] N) (p : N →ₗ[A] P) (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) :
    ExtAmenable k A N ↔ ExtAmenable k A M ∧ ExtAmenable k A P :=
  by
  simp only [extAmenable_iff]
  apply isExtensivelyAmenable_exact_iff (i.restrictScalars k) (p.restrictScalars k)
    (fun a m => map_smul i a m) (fun a n => map_smul p a n) hi hp
  exact (LinearMap.exact_iff.mp (show Function.Exact (i.restrictScalars k)
    (p.restrictScalars k) from hip)).symm

end Bridge

end Hopf

end ExtensiveAmenability
