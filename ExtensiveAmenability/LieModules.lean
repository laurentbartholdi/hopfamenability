/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricAction
public import ExtensiveAmenability.Bridge
public import Amenability.LieGeneratorTest

/-! # Extensive amenability for Lie modules -/

@[expose] public section

open HopfAmenability Module TensorProduct
open scoped SymmetricHopfAction

namespace ExtensiveAmenability

noncomputable section

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "SymM" => SymmetricAlgebra k M

local instance : Module U M := ueaModule

theorem ueaTower : IsScalarTower k U M :=
  IsScalarTower.of_algebraMap_smul (fun r m => by
    change ueaRepresentation (M := M) (algebraMap k U r) m = r • m
    rw [(ueaRepresentation (k := k) (L := L) (M := M)).commutes]
    rfl)

attribute [local instance] ueaTower

/-- The canonical action of the enveloping algebra on the symmetric algebra. -/
def lieSymAction : U →ₐ[k] Module.End k SymM := Algebra.lsmul k k SymM

theorem lieSymAction_ι (x : L) (m : M) :
    lieSymAction (UniversalEnvelopingAlgebra.ι k x) (SymmetricAlgebra.ι k M m) =
      SymmetricAlgebra.ι k M ⁅x, m⁆ := by
  change UniversalEnvelopingAlgebra.ι k x • SymmetricAlgebra.ι k M m = _
  rw [symmetric_smul_ι, iota_smul]

theorem lieSymAction_mul (x : L) (s t : SymM) :
    lieSymAction (UniversalEnvelopingAlgebra.ι k x) (s * t) =
      lieSymAction (UniversalEnvelopingAlgebra.ι k x) s * t +
        s * lieSymAction (UniversalEnvelopingAlgebra.ι k x) t := by
  let a := UniversalEnvelopingAlgebra.ι k x
  let act := (Algebra.lsmul k k M : U →ₐ[k] Module.End k M).toLinearMap
  have ha : Coalgebra.comul (R := k) a = a ⊗ₜ[k] (1 : U) + (1 : U) ⊗ₜ[k] a :=
    Coalgebra.delta_iota x
  change symAction act a (s * t) = _
  rw [symAction_mul, ha, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    LinearMap.mul'_apply, LinearMap.mul'_apply]
  change (a • s) * ((1 : U) • t) + ((1 : U) • s) * (a • t) = _
  rw [one_smul, one_smul]
  rfl

theorem lieExtAmenable_iff : LieExtAmenable k L M ↔ ExtAmenable k U M := by
  constructor
  · rintro ⟨ρ, hι, hmul, h⟩
    have e : ρ = lieSymAction := ueaAction_ext ρ lieSymAction
      (fun x m => (hι x m).trans (lieSymAction_ι x m).symm) hmul lieSymAction_mul
    subst ρ
    exact h
  · exact fun h => ⟨lieSymAction, lieSymAction_ι, lieSymAction_mul, h⟩

theorem LieAmenable.extensive (h : LieAmenable k L) : LieExtAmenable k L M :=
  lieExtAmenable_iff.mpr (Bridge.theoremD_module h)

end

end ExtensiveAmenability
