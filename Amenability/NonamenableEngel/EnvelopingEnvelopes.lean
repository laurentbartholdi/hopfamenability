/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Construction
import Amenability.GradedEnvelopingEnvelope
import Amenability.PrimitiveTransferFiltration
import Mathlib.RingTheory.Bialgebra.Primitive

/-! # Actual finite homogeneous coalgebra envelopes for the construction -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

def envelopingGenerator (i : Fin 4) : ConstructedEnveloping :=
  UniversalEnvelopingAlgebra.ι ℚ (generator i)

def envelopingGenerators : List ConstructedEnveloping := List.ofFn envelopingGenerator

theorem envelopingGenerator_mem (i : Fin 4) : envelopingGenerator i ∈ envelopingGrading 1 :=
  iota_mem_envelopingGrading (generator_mem_degree_one i)

theorem envelopingGenerator_isPrimitive (i : Fin 4) :
    Bialgebra.IsPrimitiveElem ℚ (envelopingGenerator i) := by
  apply (Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul).mpr
  change Coalgebra.delta (UniversalEnvelopingAlgebra.ι ℚ (generator i)) = _
  rw [Coalgebra.delta_iota, add_comm]
  rfl

theorem envelopingGenerators_isPrimitive :
    ∀ x ∈ envelopingGenerators, Bialgebra.IsPrimitiveElem ℚ x := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact envelopingGenerator_isPrimitive i

theorem envelopingGenerator_raisesDegree (i : Fin 4) :
    GradedHilbert.RaisesDegree envelopingGrading envelopingGrading 1
      (LinearMap.mulLeft ℚ (envelopingGenerator i)) := by
  intro n x hx
  change envelopingGenerator i * x ∈ envelopingGrading (n + 1)
  simpa only [Nat.add_comm] using SetLike.mul_mem_graded (envelopingGenerator_mem i) hx

theorem envelopingGenerators_raiseDegree :
    ∀ x ∈ envelopingGenerators, GradedHilbert.RaisesDegree envelopingGrading envelopingGrading 1
      (LinearMap.mulLeft ℚ x) := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact envelopingGenerator_raisesDegree i

theorem enveloping_degreeLE_isSubcoalgebra (m : ℕ) :
    IsSubcoalgebra (GradedHilbert.degreeLE envelopingGrading m) := by
  let b := GradedHilbert.homogeneousBasis constructedGrading
  let I := GradedHilbert.homogeneousBasisIndex constructedGrading
  let _ : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  exact UniversalEnvelopingAlgebra.degreeLE_isSubcoalgebra envelopingGrading b Sigma.fst
    (fun i => iota_mem_envelopingGrading (GradedHilbert.homogeneousBasis_mem _ i)) m

theorem exists_finite_graded_subcoalgebra_envelope
    (E : Submodule ℚ ConstructedEnveloping) [FiniteDimensional ℚ E] :
    ∃ A : Submodule ℚ ConstructedEnveloping,
      FiniteDimensional ℚ A ∧ IsSubcoalgebra A ∧ A.IsHomogeneous envelopingGrading ∧ E ≤ A := by
  obtain ⟨m, hm⟩ := GradedHilbert.exists_le_degreeLE envelopingGrading E
  exact ⟨GradedHilbert.degreeLE envelopingGrading m, inferInstance,
    enveloping_degreeLE_isSubcoalgebra m, GradedHilbert.degreeLE_isHomogeneous _ m, hm⟩

end

end HopfAmenability.NonamenableEngel
