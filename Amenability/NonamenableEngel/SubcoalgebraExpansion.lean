/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.RelationKernel

/-! # The actual weighted relation-kernel bound and subcoalgebra expansion -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

open scoped ENNReal

theorem relationKernel_mass_le_half (C : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ C] (hC : IsSubcoalgebra C) (hChom : C.IsHomogeneous envelopingGrading) :
    GradedVector.mass envelopingGrading (relationKernel C) ≤
      (2 : ℝ≥0∞)⁻¹ * GradedHilbert.componentMass envelopingGrading C := by
  obtain ⟨m, hCm⟩ := GradedHilbert.exists_le_degreeLE envelopingGrading C
  let N := m + 1
  have hinj : Set.InjOn (envelopingTruncationMap N) C :=
    (envelopingTruncationMap_injOn_degreeLE (by omega : m < N)).mono hCm
  let CB := C.map (envelopingTruncationMap N).toLinearMap
  have hCB : IsSubcoalgebra CB :=
    IsSubcoalgebra.map_coalgHom (envelopingTruncationCoalgHom N) C hC
  have hCBhom : CB.IsHomogeneous (truncatedEnvelopingGrading N) :=
    GradedHilbert.map_isHomogeneous _ _ _ (envelopingTruncationMap_preservesComponents N) hChom
  have hb : ∀ i, UniversalEnvelopingAlgebra.ι ℚ (truncatedBasis N i) ∈
      truncatedEnvelopingGrading N (truncatedBasisDegree N i) :=
    fun i => iota_mem_truncatedEnvelopingGrading N (GradedHilbert.finiteHomogeneousBasis_mem _ i)
  have hCBpbw := UniversalEnvelopingAlgebra.pbwComponentsClosed_of_intrinsic_homogeneous
    (truncatedEnvelopingGrading N) (truncatedBasis N) (truncatedBasisDegree N) hb CB hCBhom
  let _ : GradedAlgebra (UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule
      (truncatedBasis N) (truncatedBasisDegree N)) :=
    (truncated_pbwGrading_eq N).symm ▸ truncatedEnvelopingGradedAlgebra N
  have hπ : ∀ j x, x ∈ FreeAlgebra.wordGrading ℚ (Fin 4) j →
      ((envelopingTruncationMap N).comp freeAssociativeQuotientMap) x ∈
        UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule
          (truncatedBasis N) (truncatedBasisDegree N) j := by
    intro j x hx
    rw [truncated_pbwGrading_eq N]
    exact GradedHilbert.preservesComponents_mem _ _ _
      (envelopingTruncationMap_preservesComponents N) j (freeAssociativeQuotientMap_mem_degree j hx)
  let e : associativeRelatorSet → ℕ := fun r => associativeRelatorDegree r - 1
  have hR : ∀ r : associativeRelatorSet,
      r.val ∈ FreeAlgebra.wordGrading ℚ (Fin 4) (e r + 1) := by
    intro r
    have hd := associativeRelatorDegree_ge_two r
    have heq : e r + 1 = associativeRelatorDegree r := by dsimp [e]; omega
    rw [heq]
    exact associativeRelator_mem r
  have : FiniteDimensional ℚ (truncatedRelationKernel N C) := by
    unfold truncatedRelationKernel
    infer_instance
  obtain ⟨s, hs⟩ := FreeAlgebra.exists_finite_derivative_mass_bound
    (truncatedBasis N) (truncatedBasisDegree N) (truncatedBasisDegree_pos N)
    ((envelopingTruncationMap N).comp freeAssociativeQuotientMap) hπ
    associativeRelatorSet e hR CB hCB hCBpbw (truncatedRelationKernel N C)
    (truncatedRelationKernel_le_derivativeRightModule N C) (truncatedRelationKernel_le_power N C)
  have hbound := hs.trans (mul_le_mul (associative_finite_degree_budget s) le_rfl bot_le bot_le)
  have hbound' : GradedVector.mass (truncatedEnvelopingGrading N) (truncatedRelationKernel N C) ≤
      (2 : ℝ≥0∞)⁻¹ * GradedHilbert.componentMass (truncatedEnvelopingGrading N) CB := by
    simpa only [UniversalEnvelopingAlgebra.pbwHilbertMass, truncated_pbwGrading_eq N] using hbound
  rw [truncatedRelationKernel_mass N C hChom hinj,
    truncatedSubcoalgebra_mass N C hChom hinj] at hbound'
  exact hbound'

theorem subcoalgebra_product_expansion (C : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ C] (hC : IsSubcoalgebra C) (hChom : C.IsHomogeneous envelopingGrading) :
    (7 / 4 : ℝ) * GradedHilbert.realMass envelopingGrading C ≤
      GradedHilbert.realMass envelopingGrading
        ((GradedVector.power C 4).map (GradedVector.leftProductMap envelopingGenerator)) :=
  GradedVector.four_generator_expansion_of_kernel_bound envelopingGrading envelopingGenerator
    envelopingGenerator_mem C hChom (relationKernel_mass_le_half C hC hChom)

theorem productMap_image_le_primitiveHull (C : Submodule ℚ ConstructedEnveloping) :
    (GradedVector.power C 4).map (GradedVector.leftProductMap envelopingGenerator) ≤
      primitiveHull envelopingGenerators C := by
  rintro _ ⟨c, hc, rfl⟩
  rw [GradedVector.leftProductMap_apply]
  apply _root_.Submodule.sum_mem
  intro i _
  exact map_mulLeft_le_primitiveHull envelopingGenerators (envelopingGenerator i)
    (List.mem_ofFn.mpr ⟨i, rfl⟩) C ⟨c i, (GradedVector.mem_power _ _).mp hc i, rfl⟩

theorem subcoalgebra_hull_expansion (C : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ C] (hC : IsSubcoalgebra C) (hChom : C.IsHomogeneous envelopingGrading) :
    (7 / 4 : ℝ) * GradedHilbert.realMass envelopingGrading C ≤
      GradedHilbert.realMass envelopingGrading (primitiveHull envelopingGenerators C) :=
  (subcoalgebra_product_expansion C hC hChom).trans
    (GradedHilbert.realMass_mono envelopingGrading (productMap_image_le_primitiveHull C))

end

end HopfAmenability.NonamenableEngel
