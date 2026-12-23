/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.FilteredInitial
public import Amenability.AlgebraicModuleAmenability

/-! # Concrete models for filtered actions

The target algebra and module are genuine algebraic structures. The data
identify their underlying vector spaces with associated graded spaces and
assert the leading-symbol action identity, not an amenability conclusion.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k V V' : Type*} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A homogeneous leading symbol in a concrete model of an associated graded space. -/
def filtrationSymbol {W : ℕ → Submodule k V} (e : FiltrationGraded W ≃ₗ[k] V')
    (n : ℕ) : W n →ₗ[k] V' :=
  e.toLinearMap.comp ((DirectSum.lof k ℕ (fun j => FiltrationPiece W j) n).comp
    ((W (n + 1)).comap (W n).subtype).mkQ)

theorem filtrationSymbol_mem_initial {W : ℕ → Submodule k V}
    (e : FiltrationGraded W ≃ₗ[k] V') (E : Submodule k V) (n : ℕ) (v : W n)
    (hv : (v : V) ∈ E) :
    filtrationSymbol e n v ∈ (initialSubspace W E).map e.toLinearMap := by
  refine Submodule.mem_map_of_mem ?_
  apply le_iSup (fun j => LinearMap.range (inducedFiltrationLayerMap W E j)) n
  exact ⟨Submodule.Quotient.mk (⟨⟨v, hv⟩, v.2⟩ : inducedFiltration W E n), rfl⟩

variable (k R R' V V' : Type*) [Field k]
variable [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
variable [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable [AddCommGroup V'] [Module k V'] [Module R' V'] [IsScalarTower k R' V']

/-- A concrete model of a separated descending filtered action. Only the
module filtration needs separation; coefficient lifts use finite homogeneous
support. Multiplicativity is expressed by the actual target action. -/
structure DescendingActionModel where
  coefficientFiltration : ℕ → Submodule k R
  moduleFiltration : ℕ → Submodule k V
  antitone_module : Antitone moduleFiltration
  module_zero : moduleFiltration 0 = ⊤
  module_separated : ⨅ n, moduleFiltration n = ⊥
  coefficientEquiv : FiltrationGraded coefficientFiltration ≃ₗ[k] R'
  moduleEquiv : FiltrationGraded moduleFiltration ≃ₗ[k] V'
  action_mem : ∀ i j (r : coefficientFiltration i) (v : moduleFiltration j),
    (r : R) • (v : V) ∈ moduleFiltration (i + j)
  leading_action : ∀ i j (r : coefficientFiltration i) (v : moduleFiltration j),
    filtrationSymbol coefficientEquiv i r • filtrationSymbol moduleEquiv j v =
      filtrationSymbol moduleEquiv (i + j) ⟨(r : R) • (v : V), action_mem i j r v⟩

end

end HopfAmenability
