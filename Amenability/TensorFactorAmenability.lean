/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.TheoremB
import Amenability.AlgebraicHopfModuleAmenability

/-! # Tensor-factor extraction for ordinary Hopf modules -/

open Coalgebra Module TensorProduct
open scoped HopfModuleBaseChange

namespace HopfAmenability

noncomputable section

universe u v w x

variable {k : Type u} {H : Type v} {M : Type w} {Q : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
variable [AddCommGroup Q] [Module k Q] [Module H Q] [IsScalarTower k H Q]

section BaseChange

variable (K : Type*) [Field K] [Algebra k K]

/-- Extension of scalars commutes with the tensor product of ordinary modules. -/
def baseChangeTensorEquiv :
    K ⊗[k] (M ⊗[k] Q) ≃ₗ[K] (K ⊗[k] M) ⊗[K] (K ⊗[k] Q) :=
  (AlgebraTensorModule.assoc k k K K M Q).symm.trans
    (AlgebraTensorModule.cancelBaseChange k K K (K ⊗[k] M) Q).symm

@[simp]
theorem baseChangeTensorEquiv_tmul (a : K) (m : M) (q : Q) :
    baseChangeTensorEquiv K (a ⊗ₜ[k] (m ⊗ₜ[k] q)) =
      (a ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] q) := rfl

/-- The tensor base-change equivalence respects the diagonal action. -/
theorem baseChangeTensorEquiv_diagonal (a b : K) (h : H) (z : M ⊗[k] Q) :
    baseChangeTensorEquiv K
        ((a * b) ⊗ₜ[k] diagonalHopfActionBy (k := k) (H := H) h z) =
      diagonalHopfActionBy (k := K) (H := K ⊗[k] H)
        (a ⊗ₜ[k] h) (baseChangeTensorEquiv K (b ⊗ₜ[k] z)) := by
  rw [diagonalHopfActionBy_apply, diagonalHopfActionBy_apply,
    TensorProduct.comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) h = d
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add d e hd he =>
    simp only [add_tmul, tmul_add, map_add, hd, he]
  | tmul h₁ h₂ =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [tmul_add, map_add, hz, hw]
    | tmul m q =>
      simp only [tensorTensorTensorComm_tmul,
        AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        hopfModuleAction_tmul, baseChangeTensorEquiv_tmul, baseChange_smul_tmul,
        one_mul, mul_one]
      rw [show a ⊗ₜ[k] (h₂ • q) = a • ((1 : K) ⊗ₜ[k] (h₂ • q)) by
        simp [smul_tmul']]
      rw [TensorProduct.tmul_smul (R := K) a]
      simp only [smul_tmul', smul_eq_mul]

variable {N : Type*} [AddCommGroup N] [Module k N] [Module H N]
variable [IsScalarTower k H N]

/-- Scalar extension of a map into a diagonal tensor product. -/
def baseChangeDiagonalMap (ρ : N →ₗ[k] M ⊗[k] Q) :
    K ⊗[k] N →ₗ[K] (K ⊗[k] M) ⊗[K] (K ⊗[k] Q) :=
  (baseChangeTensorEquiv K).toLinearMap.comp (ρ.baseChange K)

theorem baseChangeDiagonalMap_injective (ρ : N →ₗ[k] M ⊗[k] Q)
    (hρ : Function.Injective ρ) : Function.Injective (baseChangeDiagonalMap K ρ) :=
  (baseChangeTensorEquiv K).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := K) ρ hρ)

theorem baseChangeDiagonalMap_equivariant (ρ : N →ₗ[k] M ⊗[k] Q)
    (hρ : ∀ (a : H) (n : N), ρ (a • n) =
      diagonalHopfActionBy (k := k) (H := H) a (ρ n))
    (a : K ⊗[k] H) (n : K ⊗[k] N) :
    baseChangeDiagonalMap K ρ (a • n) =
      diagonalHopfActionBy (k := K) (H := K ⊗[k] H) a
        (baseChangeDiagonalMap K ρ n) := by
  induction a using TensorProduct.induction_on with
  | zero => simp [diagonalHopfActionBy]
  | add a b ha hb => simp [add_smul, ha, hb, diagonalHopfActionBy]
  | tmul a h =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | add n p hn hp => simp only [smul_add, map_add, hn, hp]
    | tmul b n =>
      simp only [baseChange_smul_tmul, baseChangeDiagonalMap, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.baseChange_tmul, hρ]
      exact baseChangeTensorEquiv_diagonal K a b h (ρ n)

end BaseChange

set_option maxHeartbeats 800000 in
-- Finite scalar extension transports both action ratios and the tensor injection.
/-- Tensor-factor extraction over an arbitrary field, for ordinary modules. -/
theorem exists_action_ratio_le_of_injective_diagonalMap
    [Coalgebra.IsCocomm k H]
    (A : FiniteSubcoalgebra k H)
    {N : Type*} [AddCommGroup N] [Module k N] [Module H N]
    [IsScalarTower k H N]
    (ρ : N →ₗ[k] M ⊗[k] Q) (hρinj : Function.Injective ρ)
    (hρ : ∀ (a : H) (n : N), ρ (a • n) =
      diagonalHopfActionBy (k := k) (H := H) a (ρ n))
    (E : Submodule k N) [FiniteDimensional k E]
    (hE : E ≠ ⊥) :
    ∃ V : Submodule k Q,
      V ≠ ⊥ ∧ FiniteDimensional k V ∧
        (sfinrank k (actionSubspace A.carrier V) : ℚ) /
            sfinrank k V ≤
          (sfinrank k (actionSubspace A.carrier E) : ℚ) /
            sfinrank k E := by
  let K := CoalgebraSplittingField (k := k) (C := A.carrier)
  obtain ⟨AK, hAK, hflag⟩ := exists_baseChange_completeSubcoalgebraFlag A
  let ρK := baseChangeDiagonalMap K ρ
  have hρKinj : Function.Injective ρK := baseChangeDiagonalMap_injective K ρ hρinj
  have hρK := baseChangeDiagonalMap_equivariant K ρ hρ
  let EK : Submodule K (K ⊗[k] N) := baseChangeSubspace (k := k) K E
  let : FiniteDimensional K EK := by
    let g := E.subtype.baseChange K
    exact FiniteDimensional.of_surjective g.rangeRestrict (by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩)
  have hEKne : EK ≠ ⊥ := by
    intro hbot
    let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
    have hEpos : 0 < finrank k E := Module.finrank_pos
    have hdim : sfinrank K EK = sfinrank k E :=
      sfinrank_baseChangeSubspace (k := k) (K := K) E
    rw [hbot] at hdim
    have hzero : finrank k E = 0 := by simpa [sfinrank] using hdim.symm
    exact (Nat.ne_of_gt hEpos) hzero
  obtain ⟨VK, hVK, hVKfd, hsplit⟩ :=
    exists_action_ratio_le_of_injective_diagonalMap_of_completeFlag
      (k := K) (H := K ⊗[k] H) (M := K ⊗[k] M) (Q := K ⊗[k] Q)
      AK hflag ρK hρKinj hρK EK hEKne
  let : FiniteDimensional K VK := hVKfd
  have hsplit' :
      (sfinrank K
          (actionSubspace (baseChangeSubspace (k := k) K A.carrier) VK) : ℚ) /
          sfinrank K VK ≤
        (sfinrank k (actionSubspace A.carrier E) : ℚ) / sfinrank k E := by
    have hrightAction := actionSubspace_baseChange
      (k := k) (K := K) A.carrier E
    have hrightDim := sfinrank_baseChangeSubspace (k := k) (K := K)
      (actionSubspace A.carrier E)
    have hEDim := sfinrank_baseChangeSubspace (k := k) (K := K) E
    rw [hAK] at hsplit
    rw [hrightAction, hrightDim, hEDim] at hsplit
    exact hsplit
  obtain ⟨V, hV, hVfd, hdescent⟩ :=
    exists_action_ratio_le_of_finite_extension
      (k := k) (H := H) (Q := Q) A.carrier VK hVK
  exact ⟨V, hV, hVfd, hdescent.trans hsplit'⟩

/-- An amenable module injecting equivariantly into a diagonal tensor product
forces the second tensor factor to be amenable. No coalgebra is required on
any of the three modules. -/
theorem IsAlgebraicallyAmenableModule.tensorFactor
    [Coalgebra.IsCocomm k H]
    {N : Type*} [AddCommGroup N] [Module k N] [Module H N]
    [IsScalarTower k H N]
    (hN : IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := N))
    (ρ : N →ₗ[k] M ⊗[k] Q) (hρinj : Function.Injective ρ)
    (hρ : ∀ (a : H) (n : N), ρ (a • n) =
      diagonalHopfActionBy (k := k) (H := H) a (ρ n)) :
    IsAlgebraicallyAmenableModule (k := k) (A := H) (Q := Q) := by
  rw [isAlgebraicallyAmenableModule_iff_hasActionFolnerSubspaces] at hN ⊢
  intro F hF ε hε
  let : FiniteDimensional k F := hF
  let F1 : Submodule k H := F ⊔ Submodule.span k {1}
  let : FiniteDimensional k F1 := by dsimp [F1]; infer_instance
  obtain ⟨A, hF1A⟩ := Coalgebra.exists_finiteSubcoalgebra_containing_submodule F1
  have hFA : F ≤ A.carrier := le_sup_left.trans hF1A
  have h1A : (1 : H) ∈ A.carrier :=
    hF1A ((le_sup_right : Submodule.span k {1} ≤ F1)
      (Submodule.subset_span (Set.mem_singleton 1)))
  obtain ⟨E, hE, hEfd, hEfolner⟩ := hN A.carrier inferInstance ε hε
  let : FiniteDimensional k E := hEfd
  rw [actionExpansion_eq_actionSubspace_of_one_mem h1A] at hEfolner
  obtain ⟨V, hV, hVfd, hratio⟩ :=
    exists_action_ratio_le_of_injective_diagonalMap A ρ hρinj hρ E hE
  let : FiniteDimensional k V := hVfd
  let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  have hEpos : (0 : ℚ) < sfinrank k E := by
    exact_mod_cast Module.finrank_pos (R := k) (M := E)
  have hVpos : (0 : ℚ) < sfinrank k V := by
    exact_mod_cast Module.finrank_pos (R := k) (M := V)
  have htarget : (sfinrank k (actionSubspace A.carrier V) : ℚ) ≤
      (1 + ε) * sfinrank k V :=
    (div_le_iff₀ hVpos).mp (hratio.trans ((div_le_iff₀ hEpos).mpr hEfolner))
  have hmono : actionExpansion F V ≤ actionSubspace A.carrier V := by
    rw [← actionExpansion_eq_actionSubspace_of_one_mem h1A]
    exact actionExpansion_mono_left hFA V
  refine ⟨V, hV, inferInstance, le_trans ?_ htarget⟩
  exact_mod_cast Submodule.finrank_mono hmono

end

end HopfAmenability
