/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.NormalBasisModule
public import Amenability.AlgebraicHopfModuleAmenability
public import Amenability.TheoremA

/-! # Amenability by coalgebra normal-basis induction

This is the finite-coefficient induction argument of Lemma 1.3. The quotient
is only a module coalgebra; the module being induced is an ordinary module.
-/

@[expose] public section

open Coalgebra Module TensorProduct

namespace HopfAmenability

noncomputable section

variable {k K B Q V U : Type*} [Field k]
variable [Ring K] [HopfAlgebra k K] [Ring B] [HopfAlgebra k B]
variable [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
variable [Module B Q] [IsScalarTower k B Q]
variable [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
variable [AddCommGroup U] [Module k U] [Module B U] [IsScalarTower k B U]

/-- The finite-coefficient estimate proves induction from an amenable ordinary
module whenever the quotient has Følner subcoalgebras. -/
theorem NormalBasisModule.hasActionFolnerSubspaces
    {e : CoalgebraNormalBasis k K B Q} (d : NormalBasisModule e V U)
    (hQ : IsAmenableHopfModuleCoalgebra (k := k) (H := B) (M := Q))
    (hV : HasActionFolnerSubspaces (k := k) (H := K) (M := V)) :
    HasActionFolnerSubspaces (k := k) (H := B) (M := U) := by
  intro F hF ε hε
  classical
  let δ : ℚ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδone : δ ≤ 1 := min_le_right _ _
  have hδε : 3 * δ ≤ ε := by
    have := min_le_left (ε / 3) (1 : ℚ)
    dsimp [δ]
    linarith
  have hsq : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith [sq_nonneg δ]
  let : FiniteDimensional k F := hF
  let F₁ := F ⊔ Submodule.span k {1}
  let : FiniteDimensional k F₁ := by dsimp [F₁]; infer_instance
  obtain ⟨Fcoal, hF₁coal⟩ := Coalgebra.exists_finiteSubcoalgebra_containing_submodule F₁
  have hFFcoal : F ≤ Fcoal.carrier := le_sup_left.trans hF₁coal
  have h1Fcoal : (1 : B) ∈ Fcoal.carrier :=
    hF₁coal ((le_sup_right : Submodule.span k {1} ≤ F₁)
      (Submodule.subset_span (Set.mem_singleton 1)))
  obtain ⟨C, hC, hCratio⟩ := hQ Fcoal.carrier inferInstance δ hδ
  rw [actionExpansion_eq_actionSubspace_of_one_mem h1Fcoal] at hCratio
  obtain ⟨T, hTfd, hdefect⟩ := exists_finite_normalBasis_defect
    e.quotient e.quotient_equivariant e.sectionMap e.section_rightInverse
    e.equiv e.coaction_equiv Fcoal C
  let : FiniteDimensional k T := hTfd
  obtain ⟨E, hE, hEfd, hEratio⟩ := hV T hTfd δ hδ
  let : FiniteDimensional k E := hEfd
  let D := actionSubspace Fcoal.carrier C.carrier
  let Eplus := actionExpansion T E
  let W₀ := tensorProductSubspace C.carrier E
  let W := W₀.map d.equiv.toLinearMap
  let Target₀ := tensorProductSubspace D Eplus
  let Target := Target₀.map d.equiv.toLinearMap
  let : FiniteDimensional k D := finiteDimensional_actionSubspace _ _
  let : FiniteDimensional k Eplus := finiteDimensional_actionExpansion _ _
  let : FiniteDimensional k W₀ := finiteDimensional_tensorProductSubspace _ _
  let : FiniteDimensional k W := by dsimp [W]; infer_instance
  let : FiniteDimensional k Target₀ := finiteDimensional_tensorProductSubspace _ _
  let : FiniteDimensional k Target := by dsimp [Target]; infer_instance
  have hCD : C.carrier ≤ D := by
    intro c hc
    simpa using product_mem_actionSubspace h1Fcoal hc
  have hWTarget : W ≤ Target := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, tensorProductSubspace_mono hCD le_sup_left hz, rfl⟩
  have haction : actionSubspace F W ≤ Target := by
    rw [actionSubspace_eq_map₂]
    apply Submodule.map₂_le.mpr
    rintro f hf _ ⟨z, hz, rfl⟩
    change z ∈ tensorProductSubspace C.carrier E at hz
    rw [tensorProductSubspace_eq_range_mapIncl] at hz
    obtain ⟨zCE, rfl⟩ := hz
    induction zCE using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      simp only [map_add]
      exact Target.add_mem hz hz'
    | tmul c v =>
      have hprod : f * e.sectionMap c ∈
          actionSubspace Fcoal.carrier (C.carrier.map e.sectionMap.toLinearMap) :=
        product_mem_actionSubspace (hFFcoal hf) ⟨c, c.2, rfl⟩
      have hzT := hdefect (Submodule.mem_map_of_mem hprod)
      have hmul := NormalBasisModule.symm_smul_generator_mem e d D T E
        (e.equiv.symm (f * e.sectionMap c)) hzT v v.2
      rw [e.equiv.apply_symm_apply] at hmul
      have hmul' : d.equiv.symm (f • d.equiv ((c : Q) ⊗ₜ[k] (v : V))) ∈ Target₀ := by
        rw [d.equiv_tmul, ← mul_smul]
        exact tensorProductSubspace_mono le_rfl le_sup_right hmul
      exact ⟨_, hmul', d.equiv.apply_symm_apply _⟩
  have hexpansion : actionExpansion F W ≤ Target := sup_le hWTarget haction
  have hdimW : sfinrank k W = sfinrank k C.carrier * sfinrank k E := by
    rw [show sfinrank k W = sfinrank k W₀ from d.equiv.finrank_map_eq W₀]
    exact sfinrank_tensorProductSubspace C.carrier E
  have hdimTarget : sfinrank k Target = sfinrank k D * sfinrank k Eplus := by
    rw [show sfinrank k Target = sfinrank k Target₀ from d.equiv.finrank_map_eq Target₀]
    exact sfinrank_tensorProductSubspace D Eplus
  have hnonzero : W ≠ ⊥ := by
    intro hbot
    have hzero : sfinrank k W = 0 := by simp [hbot, sfinrank]
    rw [hdimW] at hzero
    have hCpos : 0 < sfinrank k C.carrier := by
      let : Nontrivial C.carrier := Submodule.nontrivial_iff_ne_bot.mpr hC
      exact Module.finrank_pos
    have hEpos : 0 < sfinrank k E := by
      let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
      exact Module.finrank_pos
    exact (Nat.mul_ne_zero (Nat.ne_of_gt hCpos) (Nat.ne_of_gt hEpos)) hzero
  refine ⟨W, hnonzero, inferInstance, ?_⟩
  calc
    (sfinrank k (actionExpansion F W) : ℚ) ≤ sfinrank k Target := by
      exact_mod_cast Submodule.finrank_mono hexpansion
    _ = (sfinrank k D : ℚ) * sfinrank k Eplus := by rw [hdimTarget]; norm_num
    _ ≤ ((1 + δ) * sfinrank k C.carrier) * ((1 + δ) * sfinrank k E) := by
      apply mul_le_mul hCratio hEratio <;> positivity
    _ = (1 + δ) ^ 2 * ((sfinrank k C.carrier : ℚ) * sfinrank k E) := by ring
    _ ≤ (1 + ε) * ((sfinrank k C.carrier : ℚ) * sfinrank k E) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (1 + ε) * sfinrank k W := by rw [hdimW]; norm_num

/-- Normal-basis induction for ordinary algebraically amenable modules,
using the repository's rounding theorem on the quotient module coalgebra. -/
theorem NormalBasisModule.isAlgebraicallyAmenableModule
    [IsCocomm k B] [IsHopfModuleCoalgebra k B Q]
    {e : CoalgebraNormalBasis k K B Q} (d : NormalBasisModule e V U)
    (hQ : IsAlgebraicallyAmenableModule (k := k) (A := B) (Q := Q))
    (hV : IsAlgebraicallyAmenableModule (k := k) (A := K) (Q := V)) :
    IsAlgebraicallyAmenableModule (k := k) (A := B) (Q := U) :=
  isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mpr
    (d.hasActionFolnerSubspaces
      (HasActionFolnerSubspaces.isAmenableHopfModuleCoalgebra
        (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp hQ))
      (isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces.mp hV))

end

end HopfAmenability
