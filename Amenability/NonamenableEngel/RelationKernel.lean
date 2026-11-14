/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Truncation
import Amenability.NonamenableEngel.EnvelopingEnvelopes
import Amenability.NonamenableEngel.AssociativePresentation
import Amenability.GradedFirstLetterRelations
import Amenability.GradingPiMap
import Amenability.GradedMatrixExpansion
import Amenability.CompleteSubcoalgebraFlag

/-! # The actual relation kernel before passing to a finite truncation -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

open scoped ENNReal

def relationKernel (C : Submodule ℚ ConstructedEnveloping) :
    Submodule ℚ (Fin 4 → ConstructedEnveloping) :=
  GradedVector.power C 4 ⊓ (GradedVector.leftProductMap envelopingGenerator).ker

instance finiteDimensional_relationKernel (C : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ C] : FiniteDimensional ℚ (relationKernel C) := by
  unfold relationKernel
  infer_instance

theorem relationKernel_isHomogeneous (C : Submodule ℚ ConstructedEnveloping)
    (hC : C.IsHomogeneous envelopingGrading) :
    letI := GradedVector.powerDecomposition envelopingGrading 4
    (relationKernel C).IsHomogeneous (GradedVector.powerGrading envelopingGrading 4) := by
  let _ := GradedVector.powerDecomposition envelopingGrading 4
  exact GradedHilbert.raisesDegree_inf_ker_isHomogeneous _ _ _
    (GradedVector.leftProductMap_raisesDegree envelopingGrading envelopingGenerator
      envelopingGenerator_mem) (GradedVector.power_isHomogeneous envelopingGrading 4 C hC)

def truncatedRelationKernel (N : ℕ) (C : Submodule ℚ ConstructedEnveloping) :
    Submodule ℚ (Fin 4 → TruncatedEnveloping N) :=
  (relationKernel C).map (GradedVector.mapLinear 4 (envelopingTruncationMap N).toLinearMap)

theorem truncatedRelationKernel_le_derivativeRightModule (N : ℕ)
    (C : Submodule ℚ ConstructedEnveloping) :
    truncatedRelationKernel N C ≤ (FreeAlgebra.derivativeRightModule
      ((envelopingTruncationMap N).comp freeAssociativeQuotientMap)
      associativeRelatorSet).restrictScalars ℚ := by
  rintro _ ⟨c, hc, rfl⟩
  apply FreeAlgebra.relationVector_mem_derivativeRightModule freeAssociativeQuotientMap
    freeAssociativeQuotientMap_surjective (envelopingTruncationMap N)
    associativeRelatorSet associativeRelator_constantTerm freeAssociativeQuotientMap_ker c
  have hzero : GradedVector.leftProductMap envelopingGenerator c = 0 := hc.2
  simpa only [freeAssociativeQuotientMap_generator, GradedVector.leftProductMap_apply,
    envelopingGenerator] using hzero

theorem truncatedRelationKernel_le_power (N : ℕ) (C : Submodule ℚ ConstructedEnveloping) :
    truncatedRelationKernel N C ≤
      GradedVector.power (C.map (envelopingTruncationMap N).toLinearMap) 4 := by
  calc
    _ ≤ (GradedVector.power C 4).map
        (GradedVector.mapLinear 4 (envelopingTruncationMap N).toLinearMap) :=
      _root_.Submodule.map_mono inf_le_left
    _ = _ := GradedVector.map_power _ _ _

theorem truncatedRelationKernel_mass (N : ℕ) (C : Submodule ℚ ConstructedEnveloping)
    (hC : C.IsHomogeneous envelopingGrading) (hinj : Set.InjOn (envelopingTruncationMap N) C) :
    GradedVector.mass (truncatedEnvelopingGrading N) (truncatedRelationKernel N C) =
      GradedVector.mass envelopingGrading (relationKernel C) :=
  GradedVector.mass_map_of_injOn envelopingGrading (truncatedEnvelopingGrading N) 4
    (envelopingTruncationMap N).toLinearMap (envelopingTruncationMap_preservesComponents N)
    C hinj (relationKernel C) inf_le_left (relationKernel_isHomogeneous C hC)

theorem truncatedSubcoalgebra_mass (N : ℕ) (C : Submodule ℚ ConstructedEnveloping)
    (hC : C.IsHomogeneous envelopingGrading) (hinj : Set.InjOn (envelopingTruncationMap N) C) :
    GradedHilbert.componentMass (truncatedEnvelopingGrading N)
        (C.map (envelopingTruncationMap N).toLinearMap) =
      GradedHilbert.componentMass envelopingGrading C :=
  GradedHilbert.componentMass_map_of_injOn _ _ _
    (envelopingTruncationMap_preservesComponents N) hC hinj

end

end HopfAmenability.NonamenableEngel
