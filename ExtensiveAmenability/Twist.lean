/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Cocycles
public import ExtensiveAmenability.SmashProductExactSequence
public import ExtensiveAmenability.SmashProductModuleCoalgebra
public import ExtensiveAmenability.SymmetricModuleCoalgebra
public import ExtensiveAmenability.HopfModuleCoalgebraRestriction

/-! # Coalgebra compatibility of the cocycle twist -/

@[expose] public section

open HopfAmenability HopfAmenability.SmashProduct TensorProduct
open scoped SymmetricHopfAction SmashProductAction

namespace ExtensiveAmenability

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "SymM" => SymmetricAlgebra k M
local notation "B" => SmashProduct k SymM U
local notation "ιL" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "ιM" => SymmetricAlgebra.ι k M

section
local instance : Module U M := ueaModule
attribute [local instance] ueaTower

local notation "λM" => includeLeft (k := k) (H := U) (R := SymM)
local notation "αL" => includeRight (k := k) (H := U) (R := SymM)

variable (b : L →ₗ[k] M) (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)

theorem twist_gen (x : L) :
    cocycleHom b hb (ιL x) = λM (ιM (b x)) + αL (ιL x) := by
  rw [cocycleHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

set_option maxHeartbeats 800000 in
-- The two smash embeddings require reducing several layers of algebra instances.
def twistHopf : HopfAlgebraHom (k := k) (H := U) B where
  toAlgHom := cocycleHom b hb
  map_counit := by
    have h : (Bialgebra.counitAlgHom k B).comp (cocycleHom b hb) =
        Coalgebra.eps (L := L) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply DFunLike.ext _ _
      intro x
      change Coalgebra.counit (R := k) (cocycleHom b hb (ιL x)) = Coalgebra.eps (ιL x)
      rw [twist_gen, map_add, ← includeLeftCoalgHom_apply, ← includeRightCoalgHom_apply,
        CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply
          (includeRightCoalgHom (k := k) (R := SymM) (H := U)),
        SymmetricAlgebra.counit_ι, zero_add]
      rfl
    exact LinearMap.ext (fun a => DFunLike.congr_fun h a)
  map_comul := by
    let f := cocycleHom b hb
    have h : (Algebra.TensorProduct.map f f).comp (Coalgebra.delta (L := L)) =
        (Bialgebra.comulAlgHom k B).comp f := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply DFunLike.ext _ _
      intro x
      change Algebra.TensorProduct.map f f (Coalgebra.delta (ιL x)) =
        Coalgebra.comul (R := k) (f (ιL x))
      have hx : Coalgebra.comul (R := k) (ιL x) =
          ιL x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ιL x := Coalgebra.delta_iota x
      simp only [f, Coalgebra.delta_iota, map_add, Algebra.TensorProduct.map_tmul, map_one,
        twist_gen, add_tmul, tmul_add]
      rw [← includeLeftCoalgHom_apply, ← includeRightCoalgHom_apply,
        ← CoalgHomClass.map_comp_comul_apply, ← CoalgHomClass.map_comp_comul_apply
          (includeRightCoalgHom (k := k) (R := SymM) (H := U)),
        SymmetricAlgebra.comul_ι, hx]
      simp only [map_add, TensorProduct.map_tmul, CoalgHom.coe_linearMapOfClass,
        includeLeftCoalgHom_apply, includeRightCoalgHom_apply, map_one]
      abel
    exact LinearMap.ext (fun a => DFunLike.congr_fun h a)

end

theorem restrictTwist {P : Prop} {A S : Type*} [Ring A] [HopfAlgebra k A]
    [AddCommGroup S] [Module k S] [Coalgebra k S] [Module A S] [IsScalarTower k A S]
    [IsHopfModuleCoalgebra k A S] (f : HopfAlgebraHom (k := k) (H := U) A)
    (step : ∀ [Module U S] [IsScalarTower k U S] [IsHopfModuleCoalgebra k U S],
      (∀ a : U, ∀ s : S, a • s = f a • s) → P) : P := by
  let t := Module.compHom S f.toAlgHom.toRingHom
  let : SMul U S := t.toSMul
  let : Module U S := t
  let : IsScalarTower k U S := IsScalarTower.of_algebraMap_smul fun r s => by
    change f.toAlgHom (algebraMap k U r) • s = r • s
    rw [AlgHom.commutes, algebraMap_smul]
  let : IsHopfModuleCoalgebra k U S :=
    isHopfModuleCoalgebra_restrict f (fun _ _ => rfl)
  exact step (fun _ _ => rfl)

theorem withTwist {P : Prop} (h : LieExtAmenable k L M)
    (b : L →ₗ[k] M) (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)
    (step : ∀ [Module U SymM] [IsScalarTower k U SymM] [IsHopfModuleCoalgebra k U SymM],
      Amenable k U SymM →
      (∀ x : L, ∀ s : SymM, ιL x • s = ιM (b x) * s + lieSymAction (ιL x) s) → P) : P := by
  let : Module U M := ueaModule
  let : IsScalarTower k U M := ueaTower
  let f := twistHopf b hb
  have ha := folner_cocycle b hb h
  have hs := cocycleHom_smul b hb
  refine restrictTwist (S := SymM) f ?_
  intro mod tower coal he
  apply step
  · unfold Amenable
    convert ha using 1
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    exact he a
  · intro x s
    rw [he]
    exact hs x s

end
end ExtensiveAmenability
