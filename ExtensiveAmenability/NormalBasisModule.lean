/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.NormalBasisFiniteDefect

/-! # Modules in coalgebra normal form

All fields below are structural identities. In particular, no amenability
or Følner conclusion is part of the normal-form data.
-/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

variable (k K B Q : Type*) [Field k]
variable [Ring K] [HopfAlgebra k K] [Ring B] [HopfAlgebra k B]
variable [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
variable [Module B Q] [IsScalarTower k B Q]

/-- A right kernel-linear, left quotient-colinear coalgebra normal basis.
The quotient need not have any algebra structure. -/
structure CoalgebraNormalBasis where
  inclusion : K →ₐ[k] B
  quotient : B →ₗc[k] Q
  quotient_equivariant : IsHopfModuleMap (H := B) quotient.toLinearMap
  sectionMap : Q →ₗc[k] B
  section_rightInverse : ∀ q, quotient (sectionMap q) = q
  equiv : Q ⊗[k] K ≃ₗ[k] B
  equiv_tmul : ∀ q x, equiv (q ⊗ₜ[k] x) = sectionMap q * inclusion x
  coaction_equiv : ∀ q x, quotientCoalgebraCoaction quotient (equiv (q ⊗ₜ[k] x)) =
    TensorProduct.map LinearMap.id equiv.toLinearMap
      ((TensorProduct.assoc k Q Q K) (Coalgebra.comul (R := k) q ⊗ₜ[k] x))

variable {k K B Q}
variable (e : CoalgebraNormalBasis k K B Q)
variable (V U : Type*)
variable [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
variable [AddCommGroup U] [Module k U] [Module B U] [IsScalarTower k B U]

/-- A module with the concrete normal form of an induced module. This
interface also applies directly to polynomial normal forms, without making
a choice of presentation of the noncommutative balanced tensor product. -/
structure NormalBasisModule where
  generatorMap : V →ₗ[k] U
  generatorMap_equivariant : ∀ x v, generatorMap (x • v) = e.inclusion x • generatorMap v
  equiv : Q ⊗[k] V ≃ₗ[k] U
  equiv_tmul : ∀ q v, equiv (q ⊗ₜ[k] v) = e.sectionMap q • generatorMap v

variable {V U}

omit [IsScalarTower k B Q] [IsScalarTower k B U] in
/-- Right kernel coefficients affect only the module factor of the normal form. -/
theorem NormalBasisModule.symm_smul_generator_mem
    (d : NormalBasisModule e V U) (D : Submodule k Q) (T : Submodule k K)
    (E : Submodule k V) (z : Q ⊗[k] K) (hz : z ∈ tensorProductSubspace D T)
    (v : V) (hv : v ∈ E) :
    d.equiv.symm (e.equiv z • d.generatorMap v) ∈
      tensorProductSubspace D (actionSubspace T E) := by
  rw [tensorProductSubspace_eq_range_mapIncl] at hz
  obtain ⟨zDT, rfl⟩ := hz
  induction zDT using TensorProduct.inductionOn with
  | add p q hp hq =>
    simp only [map_add, add_smul]
    exact (tensorProductSubspace D (actionSubspace T E)).add_mem hp hq
  | tmul q x =>
    change d.equiv.symm (e.equiv ((q : Q) ⊗ₜ[k] (x : K)) • d.generatorMap v) ∈ _
    rw [e.equiv_tmul, mul_smul, ← d.generatorMap_equivariant, ← d.equiv_tmul,
      d.equiv.symm_apply_apply]
    exact Submodule.mem_map₂ (TensorProduct.mk k Q V) D (actionSubspace T E) q.2
      (product_mem_actionSubspace x.2 hv)

end

end HopfAmenability
