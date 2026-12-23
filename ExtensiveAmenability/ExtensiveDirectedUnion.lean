/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensivePermanence
public import ExtensiveAmenability.AlgebraicModuleLocality
public import ExtensiveAmenability.SymmetricDirectedUnion
public import ExtensiveAmenability.SmashProductFiniteSupport

/-! # Extensive amenability is local on directed unions -/

@[expose] public section

namespace HopfAmenability

noncomputable section

open scoped SymmetricHopfAction SmashProductAction

variable {k A M ι : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- A directed union of extensively amenable submodules is extensively amenable. -/
theorem isExtensivelyAmenable_of_directed_union [Nonempty ι]
    (V : ι → Submodule A M) (hdir : Directed (· ≤ ·) V)
    (hcover : ∀ m, ∃ i, m ∈ V i)
    (hV : ∀ i, IsExtensivelyAmenableModule (k := k) (A := A) (M := V i)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) := by
  intro F hF ε hε
  let := hF
  obtain ⟨P, hP, hsupport⟩ := SmashProduct.exists_finite_coefficient_support F
  let := hP
  let f (i : ι) := symmetricMap ((V i).subtype.restrictScalars k)
  have hdir' : Directed (· ≤ ·) (fun i => (V i).restrictScalars k) := hdir
  have hrange : Directed (· ≤ ·) (fun i => LinearMap.range (f i).toLinearMap) := by
    intro i j
    obtain ⟨l, hi, hj⟩ := hdir i j
    exact ⟨l,
      symmetricMap_subtype_range_mono (k := k) (V := (V i).restrictScalars k)
        (W := (V l).restrictScalars k) hi,
      symmetricMap_subtype_range_mono (k := k) (V := (V j).restrictScalars k)
        (W := (V l).restrictScalars k) hj⟩
  have hpoly : ∀ r, ∃ i, r ∈ LinearMap.range (f i).toLinearMap :=
    exists_mem_symmetricMap_subtype_range (fun i => (V i).restrictScalars k) hdir' hcover
  obtain ⟨i, hi⟩ := exists_le_of_directed_submodule_cover (k := k)
    (M := SymmetricAlgebra k M) (fun i => LinearMap.range (f i).toLinearMap) hrange hpoly P
  have hf : ∀ (a : A) r, f i (a • r) = a • f i r :=
    symmetricMap_smul _ (fun a m => (V i).subtype.map_smul a m)
  apply exists_algebraModuleExpansion_ratio_of_embedding
    (SmashProduct.map (f i) hf) (f i).toLinearMap (SmashProduct.map_smul (f i) hf)
    (symmetricMap_injective _ (V i).subtype_injective) (hV i) F ?_ ε hε
  intro b hb
  apply (SmashProduct.mem_range_map_iff (f i) hf b).mpr
  apply TensorProduct.range_map_mono (a := P.subtype) (b := (f i).toLinearMap)
    (by simpa only [Submodule.range_subtype] using hi)
    (le_refl (LinearMap.range (LinearMap.id : A →ₗ[k] A)))
  exact hsupport (Submodule.mem_map_of_mem hb)

/-- Directed-union locality, with the whole union expressed by `iSup = ⊤`. -/
theorem isExtensivelyAmenable_directed_union_iff [Nonempty ι]
    (V : ι → Submodule A M) (hdir : Directed (· ≤ ·) V) (hcover : ⨆ i, V i = ⊤) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) ↔
      ∀ i, IsExtensivelyAmenableModule (k := k) (A := A) (M := V i) := by
  refine ⟨fun h i => h.submodule (V i), fun h =>
    isExtensivelyAmenable_of_directed_union V hdir ?_ h⟩
  intro m
  apply (Submodule.mem_iSup_of_directed V hdir).mp
  rw [hcover]
  trivial

end

end HopfAmenability
