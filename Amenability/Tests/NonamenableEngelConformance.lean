/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Main

/-! # Statement checks for the completed construction endpoints

Expansion and nonamenability remain open and are intentionally absent here.
-/

namespace HopfAmenability.NonamenableEngel.Tests

open scoped TensorProduct

example : LinearIndependent ℚ generator := generator_linearIndependent

example : LieSubalgebra.lieSpan ℚ ConstructedLie (Set.range generator) = ⊤ := generator_lieSpan

example : constructedGrading 0 = ⊥ := constructedGrading_zero

example (i : Fin 4) : generator i ∈ constructedGrading 1 := generator_mem_degree_one i

example (n : ℕ) : FiniteDimensional ℚ (constructedGrading n) := inferInstance

noncomputable example : GradedLieAlgebra constructedGrading := inferInstance

noncomputable example : GradedAlgebra envelopingGrading := inferInstance

example (n : ℕ) : FiniteDimensional ℚ (envelopingGrading n) := inferInstance

example : ConstructedEnveloping = UniversalEnvelopingAlgebra ℚ ConstructedLie := rfl

example (K : Type*) [Field K] [Algebra ℚ K] (a b : K ⊗[ℚ] ConstructedLie) :
    ∃ n : ℕ, ((fun z => ⁅a, z⁆)^[n]) b = 0 :=
  constructed_ad_locallyNilpotent K a b

example (K : Type*) [Field K] [Algebra ℚ K]
    (f : FreeLieAlgebra K (Fin 2) →ₗ⁅K⁆ K ⊗[ℚ] ConstructedLie) : ¬ Function.Injective f :=
  constructed_no_free_pair K f

end HopfAmenability.NonamenableEngel.Tests
