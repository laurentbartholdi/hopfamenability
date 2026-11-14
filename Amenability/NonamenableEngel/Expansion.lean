/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.HomogeneousExpansion
import Amenability.GradedInitialExpansion
import Amenability.HopfActionSubspace

/-! # Ordinary expansion for every finite-dimensional subspace -/

open scoped TensorProduct

namespace HopfAmenability.NonamenableEngel

noncomputable section

/-- The rational span of the four canonical generator images in the ordinary UEA. -/
def generatorSpace : Submodule ℚ ConstructedEnveloping :=
  Submodule.span ℚ (Set.range envelopingGenerator)

instance finiteDimensional_generatorSpace : FiniteDimensional ℚ generatorSpace :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_range envelopingGenerator)

theorem constructed_expansion_products (W : Submodule ℚ ConstructedEnveloping)
    [FiniteDimensional ℚ W] :
    3 * Module.finrank ℚ W ≤ 2 * Module.finrank ℚ (primitiveProducts envelopingGenerators W) :=
  expansion_of_single_degree_expansion envelopingGrading envelopingGenerators
    envelopingGenerators_raiseDegree (fun _ E _ hE => constructed_single_degree_expansion E hE) W

theorem primitiveProducts_le_actionSubspace (W : Submodule ℚ ConstructedEnveloping) :
    primitiveProducts envelopingGenerators W ≤ actionSubspace generatorSpace W := by
  apply primitiveProducts_le
  intro x hx
  have hxX : x ∈ generatorSpace := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Submodule.subset_span ⟨i, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(⟨x, hxX⟩ : generatorSpace) ⊗ₜ[ℚ] (⟨w, hw⟩ : W), rfl⟩

/-- The main ordinary expansion inequality. No homogeneity or coalgebra
condition is imposed on `W`. -/
theorem constructed_expansion (W : Submodule ℚ ConstructedEnveloping) [FiniteDimensional ℚ W] :
    3 * Module.finrank ℚ W ≤ 2 * sfinrank ℚ (actionSubspace generatorSpace W) :=
  (constructed_expansion_products W).trans
    (Nat.mul_le_mul_left 2 (Submodule.finrank_mono (primitiveProducts_le_actionSubspace W)))

end

end HopfAmenability.NonamenableEngel
