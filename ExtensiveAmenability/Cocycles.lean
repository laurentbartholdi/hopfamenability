/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.LieModules

/-! # The smash product representation of a Lie cocycle -/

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

local instance : Module U M := ueaModule
attribute [local instance] ueaTower

local notation "λM" => includeLeft (k := k) (H := U) (R := SymM)
local notation "αL" => includeRight (k := k) (H := U) (R := SymM)

theorem primitive_cross (x : L) (m : M) :
    αL (ιL x) * λM (ιM m) = λM (ιM ⁅x, m⁆) + λM (ιM m) * αL (ιL x) := by
  let d : Coalgebra.Repr k (ιL x) Bool :=
    ⟨Finset.univ, (fun i => if i then ιL x else 1), (fun i => if i then 1 else ιL x), by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      exact (Coalgebra.delta_iota x).symm⟩
  apply (tensorEquiv (k := k) (R := SymM) (H := U)).injective
  rw [map_add, includeLeft_mul_includeRight, includeLeft_apply (ιM ⁅x, m⁆), tensorEquiv_tmul,
    tensorEquiv_tmul]
  change smashMul ((1 : SymM) ⊗ₜ[k] ιL x) (ιM m ⊗ₜ[k] (1 : U)) = _
  rw [smashMul_tmul d]
  simp only [d, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one,
    one_smul, symmetric_smul_ι, iota_smul]

variable (b : L →ₗ[k] M) (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆)

/-- The sum of the multiplication and derivation terms is a Lie morphism. -/
def cocycleLieHom (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆) : L →ₗ⁅k⁆ B where
  toLinearMap := (λM).toLinearMap.comp ((ιM).comp b) + (αL).toLinearMap.comp (ιL).toLinearMap
  map_lie' := by
    intro x y
    change λM (ιM (b ⁅x, y⁆)) + αL (ιL ⁅x, y⁆) =
      ⁅λM (ιM (b x)) + αL (ιL x), λM (ιM (b y)) + αL (ιL y)⁆
    rw [hb, map_sub, map_sub, (ιL).map_lie, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
    simp only [add_mul, mul_add, primitive_cross]
    rw [← map_mul λM (ιM (b x)), ← map_mul λM (ιM (b y)), mul_comm (ιM (b x))]
    abel

/-- Restricting the smash action along this map gives the twisted action. -/
def cocycleHom (hb : ∀ x y : L, b ⁅x, y⁆ = ⁅x, b y⁆ - ⁅y, b x⁆) : U →ₐ[k] B :=
  UniversalEnvelopingAlgebra.lift k (cocycleLieHom b hb)

set_option backward.isDefEq.respectTransparency true in
include hb in
theorem cocycleHom_smul (x : L) (s : SymM) :
    cocycleHom b hb (ιL x) • s = ιM (b x) * s + lieSymAction (ιL x) s := by
  rw [cocycleHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  change (λM (ιM (b x)) + αL (ιL x)) • s = _
  rw [add_smul, includeLeft_smul, includeRight_smul]
  rfl

theorem folner_cocycle (h : LieExtAmenable k L M) :
    Folner ((action (k := k) (R := SymM) (H := U)).comp (cocycleHom b hb)).toLinearMap := by
  have ha := extAmenable_iff.mp (lieExtAmenable_iff.mp h)
  intro F hF ε hε
  obtain ⟨E, hE, he⟩ := isAlgebraicallyAmenableModule_iff_strict.mp ha
    (F.map (cocycleHom b hb).toLinearMap) (by infer_instance) ε hε
  refine ⟨E, hE, ?_⟩
  rw [algebraModuleExpansion, Submodule.map₂_map_left] at he
  exact he

end

end ExtensiveAmenability
