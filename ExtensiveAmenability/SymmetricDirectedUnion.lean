/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricFunctor

/-! # Finite polynomial support in directed unions -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Symmetric-algebra images respect inclusion of generating subspaces. -/
theorem symmetricMap_subtype_range_mono {V W : Submodule k M} (h : V ≤ W) :
    LinearMap.range (symmetricMap V.subtype).toLinearMap ≤
      LinearMap.range (symmetricMap W.subtype).toLinearMap := by
  rintro _ ⟨r, rfl⟩
  refine ⟨symmetricMap (Submodule.inclusion h) r, ?_⟩
  change symmetricMap W.subtype (symmetricMap (Submodule.inclusion h) r) =
    symmetricMap V.subtype r
  rw [← AlgHom.comp_apply, ← symmetricMap_comp]
  rfl

/-- Each polynomial in a directed union uses generators from one term. -/
theorem exists_mem_symmetricMap_subtype_range {ι : Type*} [Nonempty ι]
    (V : ι → Submodule k M) (hdir : Directed (· ≤ ·) V)
    (hcover : ∀ m, ∃ i, m ∈ V i) (r : SymmetricAlgebra k M) :
    ∃ i, r ∈ LinearMap.range (symmetricMap (V i).subtype).toLinearMap := by
  induction r using SymmetricAlgebra.induction with
  | algebraMap c =>
    exact ⟨Classical.arbitrary ι, algebraMap k _ c, AlgHom.commutes _ c⟩
  | ι m =>
    obtain ⟨i, hi⟩ := hcover m
    exact ⟨i, SymmetricAlgebra.ι k (V i) ⟨m, hi⟩, symmetricMap_ι _ _⟩
  | add r s hr hs =>
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, Submodule.add_mem _ (symmetricMap_subtype_range_mono hil hi)
      (symmetricMap_subtype_range_mono hjl hj)⟩
  | mul r s hr hs =>
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    obtain ⟨l, hil, hjl⟩ := hdir i j
    obtain ⟨r₀, rfl⟩ := symmetricMap_subtype_range_mono hil hi
    obtain ⟨s₀, rfl⟩ := symmetricMap_subtype_range_mono hjl hj
    exact ⟨l, r₀ * s₀, (symmetricMap (V l).subtype).map_mul r₀ s₀⟩

end

end HopfAmenability
