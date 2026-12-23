/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.FilteredModuleAmenability
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Filtered transfer from a basis of homogeneous acting operators

This form is useful for smash products: polynomial monomials tensored with
an actor basis supply finite tests without a separate graded-ring construction.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k R R' V V' ι : Type*} [Field k]
variable [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
variable [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable [AddCommGroup V'] [Module k V'] [Module R' V'] [IsScalarTower k R' V']

/-- A finite-dimensional subspace uses only finitely many coordinates of any basis. -/
theorem exists_finset_basis_span (b : Module.Basis ι k V')
    (F : Submodule k V') [FiniteDimensional k F] :
    ∃ s : Finset ι, F ≤ Submodule.span k (b '' (s : Set ι)) := by
  classical
  let c := Module.finBasis k F
  let s := Finset.univ.biUnion (fun i => (b.repr (c i : V')).support)
  refine ⟨s, ?_⟩
  intro v hv
  have hsum := congrArg F.subtype (c.sum_repr (⟨v, hv⟩ : F))
  simp only [map_sum, map_smul, Submodule.subtype_apply] at hsum
  change (∑ i, (c.repr (⟨v, hv⟩ : F) i) • (c i : V')) = v at hsum
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.span_mono (Set.image_mono (show ↑(b.repr (c i : V')).support ⊆ ↑s from ?_))
    (b.mem_span_repr_support (c i : V'))
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩

/-- A basis of homogeneous operators with actual filtered lifts is enough
to transfer amenability. The only compatibility assumptions are linear and
leading-action identities; amenability is proved from them. -/
theorem isAlgebraicallyAmenableModule_of_filteredBasis
    (W : ℕ → Submodule k V) (hW : Antitone W) (hzero : W 0 = ⊤)
    (hsep : ⨅ n, W n = ⊥) (e : FiltrationGraded W ≃ₗ[k] V')
    (b : Module.Basis ι k R') (lift : ι → R) (degree : ι → ℕ)
    (hmem : ∀ i n (v : W n), lift i • (v : V) ∈ W (degree i + n))
    (hleading : ∀ i n (v : W n),
      b i • filtrationSymbol e n v =
        filtrationSymbol e (degree i + n) ⟨lift i • (v : V), hmem i n v⟩)
    (hV : IsAlgebraicallyAmenableModule (k := k) (A := R) (Q := V)) :
    IsAlgebraicallyAmenableModule (k := k) (A := R') (Q := V') := by
  apply isAlgebraicallyAmenableModule_of_initial_expansion W hW hzero hsep e ?_ hV
  intro F hF
  let : FiniteDimensional k F := hF
  obtain ⟨s, hs⟩ := exists_finset_basis_span b F
  let F₀ := Submodule.span k (lift '' (s : Set ι))
  refine ⟨F₀, FiniteDimensional.span_of_finite k (s.finite_toSet.image lift), ?_⟩
  intro E
  apply sup_le
  · exact Submodule.map_mono (initialSubspace_mono W le_sup_left)
  · apply Submodule.map₂_le.mpr
    rintro f hf _ ⟨v, hv, rfl⟩
    have hfspan := hs hf
    clear hf
    change f • e v ∈ _
    induction hfspan using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, hi, rfl⟩ := hf
      have hlift : lift i ∈ F₀ := Submodule.subset_span ⟨i, hi, rfl⟩
      induction hv using Submodule.iSup_induction' with
      | mem n v hv =>
        obtain ⟨x, rfl⟩ := hv
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          change b i • filtrationSymbol e n (⟨x.1.1, x.2⟩ : W n) ∈ _
          rw [hleading]
          apply filtrationSymbol_mem_initial
          exact Submodule.mem_sup_right
            (Submodule.apply_mem_map₂ (Algebra.lsmul k k V).toLinearMap hlift x.1.2)
      | zero => simp
      | add v w _ _ hv hw =>
        simpa only [map_add, smul_add] using Submodule.add_mem _ hv hw
    | zero => simp
    | add f g _ _ hf hg => simpa only [add_smul] using Submodule.add_mem _ hf hg
    | smul c f _ hf => simpa only [smul_assoc] using Submodule.smul_mem _ c hf

end

end HopfAmenability
