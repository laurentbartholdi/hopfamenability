/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Main

/-! # Statement checks for all main manuscript endpoints -/

open scoped TensorProduct

namespace HopfAmenability.NonamenableEngel.Tests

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

example (E : Submodule ℚ ConstructedEnveloping) [FiniteDimensional ℚ E] :
    ∃ A : Submodule ℚ ConstructedEnveloping,
      FiniteDimensional ℚ A ∧ IsSubcoalgebra A ∧ A.IsHomogeneous envelopingGrading ∧ E ≤ A :=
  exists_finite_graded_subcoalgebra_envelope E

example (N : ℕ) : FiniteDimensional ℚ (TruncatedLie N) := inferInstance

noncomputable example (N : ℕ) : GradedAlgebra (truncatedEnvelopingGrading N) := inferInstance

example (N : ℕ) :
    UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule (truncatedBasis N) (truncatedBasisDegree N) =
      truncatedEnvelopingGrading N := truncated_pbwGrading_eq N

example (m : ℕ) : Set.InjOn (envelopingTruncationMap (m + 1))
    (GradedHilbert.degreeLE envelopingGrading m) :=
  envelopingTruncationMap_injOn_degreeLE (by omega)

-- The test space is arbitrary: no homogeneity or coalgebra hypothesis.
example (W : Submodule ℚ (UniversalEnvelopingAlgebra ℚ ConstructedLie)) [FiniteDimensional ℚ W] :
    3 * Module.finrank ℚ W ≤ 2 * sfinrank ℚ
      (actionSubspace
        (Submodule.span ℚ (Set.range (fun i : Fin 4 =>
          UniversalEnvelopingAlgebra.ι ℚ (generator i)))) W) :=
  constructed_expansion W

example : ¬ HasActionFolnerSubspaces
    (k := ℚ) (H := UniversalEnvelopingAlgebra ℚ ConstructedLie)
    (M := UniversalEnvelopingAlgebra ℚ ConstructedLie) :=
  constructed_uea_not_algebraicallyAmenable

example : ¬ IsAlgebraicallyAmenableLieAlgebra (k := ℚ) (L := ConstructedLie) :=
  constructed_not_algebraicallyAmenable

example : ¬ IsAmenableLieAlgebra (k := ℚ) (L := ConstructedLie) := constructed_not_amenable

-- A test line containing two different intrinsic degrees is covered too.
example :
    3 * Module.finrank ℚ (ℚ ∙ (1 + envelopingGenerator 0)) ≤
      2 * sfinrank ℚ (actionSubspace generatorSpace (ℚ ∙ (1 + envelopingGenerator 0))) :=
  constructed_expansion _

end HopfAmenability.NonamenableEngel.Tests
