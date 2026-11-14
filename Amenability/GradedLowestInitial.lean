/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingFiniteEnvelope
import Amenability.FilteredInitial

/-! # Lowest-degree initial pieces and dimension preservation

The decreasing filtration by intrinsic high-degree tails is separated. Its
successive induced quotients identify with actual lowest-degree projections.
The existing filtration dimension telescoping theorem therefore applies to
arbitrary finite subspaces, including nonhomogeneous ones.
-/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

theorem mem_degreeGE_iff (n : ℕ) (x : V) :
    x ∈ degreeGE G n ↔ ∀ j, j < n → (DirectSum.decompose G x j : V) = 0 := by
  classical
  constructor
  · intro hx j hj
    exact decompose_eq_zero_of_mem_degreeGE G hj hx
  · intro hx
    rw [← DirectSum.sum_support_decompose G x]
    apply Submodule.sum_mem
    intro j hj
    have hn : n ≤ j := by
      by_contra h
      have hz := hx j (by omega)
      exact (DFinsupp.mem_support_iff.mp hj) (Subtype.ext hz)
    exact mem_degreeGE G hn (DirectSum.decompose G x j).2

theorem degreeGE_antitone : Antitone (degreeGE G) := by
  intro m n hmn x hx
  apply (mem_degreeGE_iff G m x).mpr
  intro j hj
  exact decompose_eq_zero_of_mem_degreeGE G (by omega : j < n) hx

theorem degreeGE_zero : degreeGE G 0 = ⊤ := by
  apply top_unique
  intro x _
  exact (mem_degreeGE_iff G 0 x).mpr (fun j hj => by omega)

theorem iInf_degreeGE : (⨅ n, degreeGE G n) = ⊥ := by
  apply bot_unique
  intro x hx
  apply (Submodule.mem_bot k).mpr
  apply (DirectSum.decompose G).injective
  ext n
  simpa using decompose_eq_zero_of_mem_degreeGE G (by omega : n < n + 1)
    ((Submodule.mem_iInf _).mp hx (n + 1))

def lowestInitialPiece (E : Submodule k V) (n : ℕ) : Submodule k V :=
  (E ⊓ degreeGE G n).map (componentProjection G n)

theorem lowestInitialPiece_le (E : Submodule k V) (n : ℕ) : lowestInitialPiece G E n ≤ G n := by
  rintro _ ⟨x, _, rfl⟩
  exact (DirectSum.decompose G x n).2

instance finiteDimensional_lowestInitialPiece (E : Submodule k V) [FiniteDimensional k E] (n : ℕ) :
    FiniteDimensional k (lowestInitialPiece G E n) := by unfold lowestInitialPiece; infer_instance

def lowestInitialMap (E : Submodule k V) (n : ℕ) :
    HopfAmenability.inducedFiltration (degreeGE G) E n →ₗ[k] V :=
  (componentProjection G n).comp (E.subtype.comp
    (HopfAmenability.inducedFiltration (degreeGE G) E n).subtype)

theorem range_lowestInitialMap (E : Submodule k V) (n : ℕ) :
    (lowestInitialMap G E n).range = lowestInitialPiece G E n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1.1, ⟨x.1.2, x.2⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩

theorem ker_lowestInitialMap (E : Submodule k V) (n : ℕ) :
    (lowestInitialMap G E n).ker =
      (HopfAmenability.inducedFiltration (degreeGE G) E (n + 1)).comap
        (HopfAmenability.inducedFiltration (degreeGE G) E n).subtype := by
  ext x
  change (DirectSum.decompose G x.1.1 n : V) = 0 ↔ x.1.1 ∈ degreeGE G (n + 1)
  constructor
  · intro hx
    apply (mem_degreeGE_iff G (n + 1) x.1.1).mpr
    intro j hj
    by_cases hjn : j < n
    · exact decompose_eq_zero_of_mem_degreeGE G hjn x.2
    · have heq : j = n := by omega
      subst j
      exact hx
  · intro hx
    exact decompose_eq_zero_of_mem_degreeGE G (by omega) hx

theorem finrank_lowestInitialPiece (E : Submodule k V) [FiniteDimensional k E] (n : ℕ) :
    Module.finrank k (lowestInitialPiece G E n) =
      Module.finrank k (HopfAmenability.InducedFiltrationPiece (degreeGE G) E n) := by
  have hmap := (lowestInitialMap G E n).finrank_range_add_finrank_ker
  rw [range_lowestInitialMap, ker_lowestInitialMap] at hmap
  have hquot := Submodule.finrank_quotient_add_finrank
    ((HopfAmenability.inducedFiltration (degreeGE G) E (n + 1)).comap
      (HopfAmenability.inducedFiltration (degreeGE G) E n).subtype)
  change Module.finrank k (lowestInitialPiece G E n) =
    Module.finrank k ((HopfAmenability.inducedFiltration (degreeGE G) E n) ⧸
      (HopfAmenability.inducedFiltration (degreeGE G) E (n + 1)).comap
        (HopfAmenability.inducedFiltration (degreeGE G) E n).subtype)
  omega

theorem sum_finrank_lowestInitialPiece (E : Submodule k V) [FiniteDimensional k E] (N : ℕ) :
    (∑ n ∈ Finset.range N, Module.finrank k (lowestInitialPiece G E n)) +
        Module.finrank k (HopfAmenability.inducedFiltration (degreeGE G) E N) =
      Module.finrank k E := by
  simp_rw [finrank_lowestInitialPiece]
  exact HopfAmenability.sum_finrank_inducedFiltrationPiece_add
    (degreeGE G) (degreeGE_antitone G) (degreeGE_zero G) E N

theorem exists_lowestInitial_cutoff (E : Submodule k V) [FiniteDimensional k E] :
    ∃ N, HopfAmenability.inducedFiltration (degreeGE G) E N = ⊥ :=
  HopfAmenability.exists_inf_filtration_eq_bot
    (degreeGE G) (degreeGE_antitone G) (iInf_degreeGE G) E

omit [DirectSum.Decomposition G] in
theorem map_degreeGE_shift_le {W : Type*} [AddCommGroup W] [Module k W]
    (H : ℕ → Submodule k W) (f : V →ₗ[k] W) {d : ℕ} (hf : RaisesDegree G H d f) (n : ℕ) :
    (degreeGE G n).map f ≤ degreeGE H (n + d) := by
  rw [degreeGE, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, ⟨m, hm, hx⟩, rfl⟩
  exact mem_degreeGE H (by omega : n + d ≤ m + d) (hf m x hx)

theorem map_lowestInitialPiece_le {W : Type*} [AddCommGroup W] [Module k W]
    (H : ℕ → Submodule k W) [DirectSum.Decomposition H] (f : V →ₗ[k] W)
    {d : ℕ} (hf : RaisesDegree G H d f) (E : Submodule k V) (F : Submodule k W)
    (hEF : E.map f ≤ F) (n : ℕ) :
    (lowestInitialPiece G E n).map f ≤ lowestInitialPiece H F (n + d) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨f x, ⟨hEF ⟨x, hx.1, rfl⟩,
    map_degreeGE_shift_le G H f hf n ⟨x, hx.2, rfl⟩⟩, ?_⟩
  exact (raisesDegree_component G H f hf n x).symm

end

end GradedHilbert
