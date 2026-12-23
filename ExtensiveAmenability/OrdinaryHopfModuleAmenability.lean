/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.TensorFactorAmenability
public import ExtensiveAmenability.HopfTensorTwist
public import Amenability.HopfAlgebraAmenability

/-!
# Amenability of all ordinary modules over an amenable Hopf algebra

This is Corollary `cor:all-modules` of the extensive-amenability manuscript.
Unlike the earlier module-coalgebra theorem, no coalgebra structure on the
module is assumed.
-/

@[expose] public section

open TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]

/-- Every nonzero ordinary module over an amenable cocommutative Hopf
algebra is amenable. -/
theorem isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra [Nontrivial M]
    (hH : IsAmenableHopfAlgebra (k := k) (H := H)) :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := M) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hm
  let t : H →ₗ[k] H ⊗[k] M := (TensorProduct.mk k H M).flip m
  let c : H ⊗[k] M →ₗ[k] H :=
    (TensorProduct.leftContract φ).comp (TensorProduct.comm k H M).toLinearMap
  have hct (h : H) : c (t h) = h := by simp [c, t, hφ]
  have ht : Function.Injective t := fun x y hxy => by
    simpa only [hct] using congrArg c hxy
  let ρ : H →ₗ[k] H ⊗[k] M := diagonalTensorTwist.comp t
  have hρinj : Function.Injective ρ :=
    (diagonalTensorEquiv (k := k) (H := H) (M := M)).injective.comp ht
  have hρ (a b : H) : ρ (a • b) =
      diagonalHopfActionBy (k := k) (H := H) a (ρ b) :=
    diagonalTensorTwist_equivariant a b m
  have hreg : IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := H) :=
    isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mpr
      hH.hasActionFolnerSubspaces
  exact hreg.tensorFactor ρ hρinj hρ

/-- A cocommutative Hopf algebra is amenable exactly when all its nonzero
ordinary modules are amenable. The forward theorem above is universe-polymorphic;
the test family here includes the regular module in its own universe. -/
theorem isAmenableHopfAlgebra_iff_all_nonzero_modules :
    IsAmenableHopfAlgebra (k := k) (H := H) ↔
      ∀ (N : Type v) [AddCommGroup N] [Module k N] [Module H N]
        [IsScalarTower k H N] [Nontrivial N],
        IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := N) := by
  constructor
  · intro hH N _ _ _ _ _
    exact isAlgebraicallyAmenableModule_of_isAmenableHopfAlgebra hH
  · intro h
    let : Nontrivial H := ⟨⟨0, 1, fun h01 => by
      have := congrArg (Coalgebra.counit (R := k)) h01
      simp at this⟩⟩
    exact isAmenableHopfAlgebra_iff_algebraicallyAmenable.mpr
      (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp (h H))

end

end HopfAmenability
