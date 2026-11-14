/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.FreeLieQuotientGrading

/-! # The intrinsic grading on the ordinary enveloping presentation

This grading is transported through the proved ordinary UEA presentation
equivalence. It is an algebra grading, rather than the PBW length filtration.
-/

namespace FreeLieAlgebra

noncomputable section

variable {k X : Type*} [Field k]

def associativeQuotientMap (R : Set (FreeLieAlgebra k X)) :
    FreeAlgebra k X →ₐ[k] PresentedAssociative R :=
  RingCon.mkₐ k (associativeRelatorIdeal R).ringCon

theorem associativeQuotientMap_ker (R : Set (FreeLieAlgebra k X)) :
    (associativeQuotientMap R).toLinearMap.ker =
      (associativeRelatorIdeal R).asIdeal.restrictScalars k := by
  ext x
  change associativeQuotientMap R x = 0 ↔ x ∈ associativeRelatorIdeal R
  constructor
  · intro hx
    exact Quotient.exact hx
  · intro hx
    exact Quotient.sound hx

def presentedWordGrading (R : Set (FreeLieAlgebra k X)) :
    ℕ → Submodule k (PresentedAssociative R) :=
  GradedHilbert.rangeGrading (FreeAlgebra.wordGrading k X) (associativeQuotientMap R).toLinearMap

@[instance_reducible]
def presentedWordGradedAlgebra (R : Set (FreeLieAlgebra k X))
    (hR : ∀ r ∈ R, ∃ n, r ∈ wordGrading k X n) :
    GradedAlgebra (presentedWordGrading R) := by
  apply GradedAlgebra.range _ (associativeQuotientMap R)
    (RingCon.mkₐ_surjective _)
  rw [associativeQuotientMap_ker]
  apply TwoSidedIdeal.span_isHomogeneous
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨n, hn⟩ := hR r hr
  exact ⟨n, hn⟩

instance finiteDimensional_presentedWordGrading [Finite X]
    (R : Set (FreeLieAlgebra k X)) (n : ℕ) :
    FiniteDimensional k (presentedWordGrading R n) := by
  unfold presentedWordGrading GradedHilbert.rangeGrading
  infer_instance

def envelopingWordGrading (R : Set (FreeLieAlgebra k X)) (n : ℕ) :
    Submodule k (UniversalEnvelopingAlgebra k (FreeLieAlgebra k X ⧸ relatorIdeal R)) :=
  (presentedWordGrading R n).comap (presentationEquiv R).toLinearMap

@[instance_reducible]
def envelopingWordGradedAlgebra (R : Set (FreeLieAlgebra k X))
    (hR : ∀ r ∈ R, ∃ n, r ∈ wordGrading k X n) :
    GradedAlgebra (envelopingWordGrading R) := by
  letI := presentedWordGradedAlgebra R hR
  exact GradedAlgebra.comapEquiv (presentationEquiv R) (presentedWordGrading R)

instance finiteDimensional_envelopingWordGrading [Finite X]
    (R : Set (FreeLieAlgebra k X)) (n : ℕ) :
    FiniteDimensional k (envelopingWordGrading R n) :=
  FiniteDimensional.of_injective
    (LinearEquiv.ofSubmodule' (presentationEquiv R).toLinearEquiv
      (presentedWordGrading R n)).toLinearMap
    (LinearEquiv.ofSubmodule' (presentationEquiv R).toLinearEquiv
      (presentedWordGrading R n)).injective

theorem presentationEquiv_ι_mk (R : Set (FreeLieAlgebra k X)) (x : FreeLieAlgebra k X) :
    presentationEquiv R (UniversalEnvelopingAlgebra.ι k
      (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R) x)) =
        associativeQuotientMap R (associativeImage x) := by
  change RingCon.congrₐ k (universalEnvelopingEquivFreeAlgebra k X) (relator_ringCon R)
    (UniversalEnvelopingAlgebra.envelopingToQuotient (relatorIdeal R)
      (UniversalEnvelopingAlgebra.ι k
        (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R) x))) = _
  rw [UniversalEnvelopingAlgebra.envelopingToQuotient_ι_mk]
  rfl

theorem ι_mem_envelopingWordGrading (R : Set (FreeLieAlgebra k X)) {n : ℕ}
    {x : FreeLieAlgebra k X ⧸ relatorIdeal R} (hx : x ∈ quotientWordGrading R n) :
    UniversalEnvelopingAlgebra.ι k x ∈ envelopingWordGrading R n := by
  obtain ⟨y, hy, rfl⟩ := hx
  change presentationEquiv R (UniversalEnvelopingAlgebra.ι k
    (HopfAmenability.LieIdeal.quotientMkLieHom (relatorIdeal R) y)) ∈ presentedWordGrading R n
  rw [presentationEquiv_ι_mk]
  exact ⟨associativeImage y, hy, rfl⟩

end

end FreeLieAlgebra
