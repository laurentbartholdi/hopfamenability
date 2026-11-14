/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Relators
import Amenability.PresentedEnvelopingGrading

/-! # The rational homogeneous Engel presentation and its ordinary UEA -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

theorem engelRelatorSet_homogeneous :
    ∀ r ∈ engelRelatorSet, ∃ n, r ∈ freeGrading n := by
  rintro _ ⟨r, rfl⟩
  exact ⟨relatorDegree r, engelRelator_mem r⟩

def constructedGrading : ℕ → Submodule ℚ ConstructedLie :=
  FreeLieAlgebra.quotientWordGrading engelRelatorSet

instance constructedGradedLieAlgebra : GradedLieAlgebra constructedGrading :=
  FreeLieAlgebra.quotientWordGradedLieAlgebra _ engelRelatorSet_homogeneous

instance finiteDimensional_constructedGrading (n : ℕ) :
    FiniteDimensional ℚ (constructedGrading n) :=
  FreeLieAlgebra.finiteDimensional_quotientWordGrading _ n

theorem constructedGrading_zero : constructedGrading 0 = ⊥ :=
  FreeLieAlgebra.quotientWordGrading_zero _

theorem generator_mem_degree_one (i : Fin 4) : generator i ∈ constructedGrading 1 :=
  ⟨FreeLieAlgebra.of ℚ i, FreeLieAlgebra.of_mem_wordGrading i, rfl⟩

theorem generator_lieSpan : LieSubalgebra.lieSpan ℚ ConstructedLie (Set.range generator) = ⊤ :=
  FreeLieAlgebra.quotient_generators_lieSpan _

abbrev ConstructedEnveloping := UniversalEnvelopingAlgebra ℚ ConstructedLie

def envelopingGrading : ℕ → Submodule ℚ ConstructedEnveloping :=
  FreeLieAlgebra.envelopingWordGrading engelRelatorSet

instance envelopingGradedAlgebra : GradedAlgebra envelopingGrading :=
  FreeLieAlgebra.envelopingWordGradedAlgebra _ engelRelatorSet_homogeneous

instance finiteDimensional_envelopingGrading (n : ℕ) :
    FiniteDimensional ℚ (envelopingGrading n) :=
  FreeLieAlgebra.finiteDimensional_envelopingWordGrading _ n

theorem iota_mem_envelopingGrading {x : ConstructedLie} {n : ℕ}
    (hx : x ∈ constructedGrading n) :
    UniversalEnvelopingAlgebra.ι ℚ x ∈ envelopingGrading n :=
  FreeLieAlgebra.ι_mem_envelopingWordGrading _ hx

theorem engelRelator_eq_zero (r : RelatorLabel) :
    LieIdeal.quotientMkLieHom engelIdeal (engelRelator r) = 0 := by
  apply LieSubmodule.Quotient.mk_eq_zero'.mpr
  exact LieSubmodule.subset_lieSpan ⟨r, rfl⟩

end

end HopfAmenability.NonamenableEngel
