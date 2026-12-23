/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.TheoremG
public import Amenability.TheoremG

/-! # The adjoint criterion via successive centralizers -/

@[expose] public section

open HopfAmenability TensorProduct UniversalEnvelopingAlgebra
namespace ExtensiveAmenability
noncomputable section

variable {k L H M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing H] [LieAlgebra k H]
variable [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

theorem lie_regular : LieAmenable k L ↔ IsAmenableLieAlgebra (k := k) (L := L) :=
  amenable_iff.trans (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.trans
    isAmenableLieAlgebra_iff_regularActionFolner.symm)

theorem LieExtAmenable.restrict (ha : LieExtAmenable k L M) (f : H →ₗ⁅k⁆ L) :
    let _ := LieRingModule.compLieHom M f
    let _ := LieModule.compLieHom M f
    LieExtAmenable k H M := by
  let _ := LieRingModule.compLieHom M f
  let _ := LieModule.compLieHom M f
  obtain ⟨ρ,hι,hm,h⟩ := ha
  refine ⟨ρ.comp (pbwMap f), ?_, ?_, ?_⟩
  · intro x m
    rw [AlgHom.comp_apply, pbwMap_iota]
    exact hι (f x) m
  · intro x s t
    simp only [AlgHom.comp_apply, pbwMap_iota]
    exact hm (f x) s t
  · let g := (pbwMap f).toLinearMap.lTensor (SymmetricAlgebra k M)
    have he : smashAction (ρ.comp (pbwMap f)).toLinearMap =
        (smashAction ρ.toLinearMap).comp g := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul s u => rfl
    rw [he]
    intro F hF ε hε
    obtain ⟨E,hE,he⟩ := h (F.map g) (by infer_instance) ε hε
    rw [Submodule.map₂_map_left] at he
    exact ⟨E,hE,he⟩

theorem centralizers (ha : LieExtAmenable k L L) (s : Finset L)
    (f : H →ₗ⁅k⁆ L) (hc : ∀ x : H, (∀ z ∈ s, ⁅f x, z⁆ = 0) → ∀ y : H, ⁅x, y⁆ = 0) :
    LieAmenable k H := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty =>
    exact lie_regular.mpr (isAmenableLieAlgebra_of_isLieAbelian
      ⟨fun x => hc x (by simp)⟩)
  | @insert z s _ ih =>
    let b : H →ₗ[k] L := {
      toFun := fun x => ⁅f x, z⁆
      map_add' := fun x y => by rw [map_add, add_lie]
      map_smul' := fun r x => by rw [map_smul, smul_lie]; rfl }
    have hb (x y : H) : b ⁅x, y⁆ = ⁅f x, b y⁆ - ⁅f y, b x⁆ := by
      change ⁅f ⁅x,y⁆, z⁆ = ⁅f x, ⁅f y, z⁆⁆ - ⁅f y, ⁅f x, z⁆⁆
      rw [LieHom.map_lie, leibniz_lie (f x) (f y), add_sub_cancel_right]
    let K : LieSubalgebra k H := {
      toSubmodule := b.ker
      lie_mem' := by
        intro x y hx hy
        change b x = 0 at hx
        change b y = 0 at hy
        change b ⁅x,y⁆ = 0
        rw [hb, hx, hy, lie_zero, lie_zero, sub_zero] }
    have hk : LieAmenable k K := by
      apply ih (f.comp K.incl)
      intro x hx y
      apply Subtype.ext
      apply hc x.val
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact x.property
      · exact hx t ht
    let _ := LieRingModule.compLieHom L f
    let _ := LieModule.compLieHom L f
    exact Orbit.cocycle (ha.restrict f) b hb K (fun _ => Iff.rfl) hk

open LieSubalgebra

theorem adjoint_iff : LieAmenable k L ↔ LieExtAmenable k L L := by
  classical
  refine ⟨LieAmenable.extensive, fun h => lie_regular.mpr ?_⟩
  let S := fun s : Finset L => lieSpan k L (s : Set L)
  apply isAmenableLieAlgebra_directedUnion S
  · intro s t
    exact ⟨s ∪ t, lieSpan_mono (Finset.coe_subset.mpr Finset.subset_union_left),
      lieSpan_mono (Finset.coe_subset.mpr Finset.subset_union_right)⟩
  · apply top_unique
    intro x _
    exact (le_iSup S ({x} : Finset L)) (subset_lieSpan (by simp))
  · intro s
    apply lie_regular.mp
    apply centralizers h s (S s).incl
    intro x hx y
    apply Subtype.ext
    change ⁅(x : L), (y : L)⁆ = 0
    have hy := y.property
    change y.val ∈ lieSpan k L (s : Set L) at hy
    generalize y.val = t at hy ⊢
    induction hy using lieSpan_induction with
    | mem a ha => exact hx a ha
    | zero => rw [lie_zero]
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul c a _ ha => rw [lie_smul, ha, smul_zero]
    | lie a b _ _ ha hb => rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero]

end
end ExtensiveAmenability
