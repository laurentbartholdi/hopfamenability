/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.SubcoalgebraExpansion
import Amenability.WeightedPrimitiveExpansion
import Amenability.GradedExpansion

/-! # Weighted expansion on actual homogeneous subspaces -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

theorem constructed_weighted_expansion (E : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ E] (hE : E.IsHomogeneous envelopingGrading) :
    (7 / 4 : ℝ) * GradedHilbert.realMass envelopingGrading E ≤
      GradedHilbert.realMass envelopingGrading (primitiveHull envelopingGenerators E) := by
  obtain ⟨A, hAfin, hAcoal, hAhom, hEA⟩ := exists_finite_graded_subcoalgebra_envelope E
  have := hAfin
  let B := primitiveHull envelopingGenerators A
  have hBcoal : IsSubcoalgebra B :=
    primitiveHull_isSubcoalgebra envelopingGenerators envelopingGenerators_isPrimitive A hAcoal
  have hBhom : B.IsHomogeneous envelopingGrading :=
    primitiveHull_isHomogeneous envelopingGrading envelopingGenerators
      envelopingGenerators_raiseDegree A hAhom
  apply weighted_graded_subspace_expansion_of_subcoalgebras envelopingGrading
    envelopingGenerators envelopingGenerators_isPrimitive envelopingGenerators_raiseDegree
    A B hAhom hBhom le_rfl E hEA hE hAcoal hBcoal (7 / 4)
  intro C _ _ hC hChom
  exact subcoalgebra_hull_expansion C hC hChom

theorem constructed_single_degree_expansion (E : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ E] {m : ℕ} (hE : E ≤ envelopingGrading m) :
    3 * Module.finrank ℚ E ≤ 2 * Module.finrank ℚ (primitiveProducts envelopingGenerators E) :=
  homogeneous_expansion_of_weighted envelopingGrading envelopingGenerators
    envelopingGenerators_raiseDegree E hE
    (constructed_weighted_expansion E (GradedHilbert.homogeneous_of_le envelopingGrading hE))

end

end HopfAmenability.NonamenableEngel
