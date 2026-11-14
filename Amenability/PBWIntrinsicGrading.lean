/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PBWSubcoalgebraDensity
import Amenability.GradingBasis

/-! # Identification of the PBW vector grading with intrinsic algebra degree

The algebra grading here is actual data with a direct-sum decomposition.
Homogeneity of the canonical Lie generators implies exact homogeneity of PBW
monomials. Uniqueness from a common homogeneous basis identifies the gradings.
-/

open Module

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
variable (G : ℕ → Submodule k (UniversalEnvelopingAlgebra k L)) [GradedAlgebra G]

theorem pbwMonomial_mem_intrinsic (b : Basis ι k L) (d : ι → ℕ)
    (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) (w : List ι) :
    pbwMonomial b w ∈ G (pbwListWeight d w) := by
  induction w with
  | nil => exact SetLike.one_mem_graded G
  | cons i w hw =>
    simpa only [pbwMonomial, List.map_cons, List.prod_cons, pbwListWeight_cons] using
      SetLike.mul_mem_graded (hb i) hw

theorem exponentMonomial_mem_intrinsic (b : Basis ι k L) (d : ι → ℕ)
    (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) (a : ι →₀ ℕ) :
    exponentMonomialBasis b a ∈ G (exponentWeight d a) := by
  rw [← Equiv.apply_symm_apply pbwWordEquivExponent a, exponentWeight_word]
  rw [Equiv.apply_symm_apply, exponentMonomialBasis_apply]
  exact pbwMonomial_mem_intrinsic G b d hb _

theorem pbwHomogeneousSubmodule_eq_intrinsic {n : ℕ} (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) :
    pbwHomogeneousSubmodule b d = G := by
  let _ := pbwDecomposition b d
  apply GradedHilbert.grading_eq_of_basis _ (exponentMonomialBasis b) (exponentWeight d) G
  · intro a
    change pbwSymbol b (exponentMonomialBasis b a) ∈
      MvPolynomial.weightedHomogeneousSubmodule k d (exponentWeight d a)
    rw [pbwSymbol_basis]
    exact MvPolynomial.isWeightedHomogeneous_monomial d a 1 rfl
  · exact exponentMonomial_mem_intrinsic G b d hb

theorem pbwComponentsClosed_of_intrinsic_homogeneous {n : ℕ} (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : C.IsHomogeneous G) :
    PBWComponentsClosed b d C := by
  have hG := pbwHomogeneousSubmodule_eq_intrinsic G b d hb
  subst G
  rw [pbwComponentsClosed_iff]
  intro j x hx
  rw [← componentProjection_pbw b d j]
  exact hC j hx

end

end UniversalEnvelopingAlgebra
