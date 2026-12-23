/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.LocallyFiniteModuleAlgebra
public import Amenability.AlgebraicHopfModuleAmenability
public import Amenability.TheoremA
public import Amenability.HopfAlgebraAmenability

/-! # Algebraic amenability from subexponential algebra growth -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] [Nontrivial R]

/-- Subexponential algebra balls supply Følner subspaces in the regular module. -/
theorem isAlgebraicallyAmenableModule_of_locallySubexponentialAlgebraGrowth
    (h : HasLocallySubexponentialAlgebraGrowth (k := k) (A := R)) :
    IsAlgebraicallyAmenableModule (k := k) (A := R) (Q := R) := by
  intro F hF ε hε
  let : FiniteDimensional k F := hF
  have hfd (n : ℕ) : FiniteDimensional k (associativeGrowthBall k F n) :=
    finiteDimensional_associativeGrowthBall (k := k) F n
  have hpos : 0 < sfinrank k (associativeGrowthBall k F 0) := by
    let : FiniteDimensional k (associativeGrowthBall k F 0) := hfd 0
    let : Nontrivial (associativeGrowthBall k F 0) :=
      Submodule.nontrivial_iff_ne_bot.mpr (associativeGrowthBall_ne_bot F 0)
    exact Module.finrank_pos
  obtain ⟨n, hn⟩ := exists_succ_ratio_le_of_subexponential
    (fun n => sfinrank k (associativeGrowthBall k F n)) hpos (h F hF) ε hε
  refine ⟨associativeGrowthBall k F n, associativeGrowthBall_ne_bot F n, hfd n, ?_⟩
  have heq : algebraModuleExpansion F (associativeGrowthBall k F n) =
      associativeGrowthBall k F (n + 1) := by
    simp only [algebraModuleExpansion, associativeGrowthBall, Submodule.mul_eq_map₂]
    rfl
  rwa [heq]

end

section CommutativeHopf

variable {k R : Type*} [Field k] [CommRing R] [HopfAlgebra k R]
variable [Coalgebra.IsCocomm k R]

/-- A commutative cocommutative Hopf algebra is amenable over any field. -/
theorem isAmenableHopfAlgebra_of_commutative :
    IsAmenableHopfAlgebra (k := k) (H := R) := by
  let : Nontrivial R := Bialgebra.nontrivial (R := k)
  apply HasActionFolnerSubspaces.isAmenableHopfModuleCoalgebra
  apply isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp
  exact isAlgebraicallyAmenableModule_of_locallySubexponentialAlgebraGrowth
    hasLocallySubexponentialAlgebraGrowth_of_commutative

end CommutativeHopf

end HopfAmenability
