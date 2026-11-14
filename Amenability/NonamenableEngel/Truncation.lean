/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Construction
import Amenability.GeneratedEnvelopingGrading
import Amenability.GradedEnvelopingTruncation
import Amenability.PBWIntrinsicGrading
import Amenability.UniversalEnvelopingCoalgMap
import Amenability.GradingFiniteEnvelope

/-! # Actual finite Lie truncations and their ordinary graded enveloping algebras -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

abbrev TruncatedLie (N : ℕ) := ConstructedLie ⧸ _root_.LieIdeal.degreeGE constructedGrading N

def truncatedGrading (N : ℕ) : ℕ → Submodule ℚ (TruncatedLie N) :=
  _root_.LieIdeal.quotientGrading constructedGrading (_root_.LieIdeal.degreeGE constructedGrading N)

instance truncatedGradedLieAlgebra (N : ℕ) : GradedLieAlgebra (truncatedGrading N) :=
  _root_.LieIdeal.quotientGradedLieAlgebra _ _ (_root_.LieIdeal.degreeGE_isHomogeneous _ N)

instance finiteDimensional_truncatedLie (N : ℕ) : FiniteDimensional ℚ (TruncatedLie N) :=
  GradedHilbert.finiteDimensional_quotient_of_degreeGE_le constructedGrading _ N le_rfl

instance finiteDimensional_truncatedGrading (N n : ℕ) :
    FiniteDimensional ℚ (truncatedGrading N n) :=
  _root_.LieIdeal.finiteDimensional_quotientGrading _ _ _

theorem truncatedGrading_zero (N : ℕ) : truncatedGrading N 0 = ⊥ :=
  _root_.LieIdeal.quotientGrading_zero _ constructedGrading_zero _

def freeToTruncated (N : ℕ) : FreeLie →ₗ⁅ℚ⁆ TruncatedLie N :=
  (LieIdeal.quotientMkLieHom (_root_.LieIdeal.degreeGE constructedGrading N)).comp
    (LieIdeal.quotientMkLieHom engelIdeal)

theorem freeToTruncated_surjective (N : ℕ) : Function.Surjective (freeToTruncated N) :=
  (LieIdeal.quotientMkLieHom_surjective _).comp (LieIdeal.quotientMkLieHom_surjective _)

theorem freeToTruncated_rangeGrading (N : ℕ) :
    GradedHilbert.rangeGrading freeGrading (freeToTruncated N).toLinearMap =
      truncatedGrading N := by
  funext n
  change (freeGrading n).map ((LieIdeal.quotientMkLieHom
    (_root_.LieIdeal.degreeGE constructedGrading N)).toLinearMap.comp
      (LieIdeal.quotientMkLieHom engelIdeal).toLinearMap) =
    ((freeGrading n).map (LieIdeal.quotientMkLieHom engelIdeal).toLinearMap).map
      (LieIdeal.quotientMkLieHom (_root_.LieIdeal.degreeGE constructedGrading N)).toLinearMap
  exact _root_.Submodule.map_comp _ _ _

theorem freeToTruncated_ker_isHomogeneous (N : ℕ) :
    (freeToTruncated N).ker.toSubmodule.IsHomogeneous freeGrading := by
  have hf : GradedHilbert.RaisesDegree freeGrading (truncatedGrading N) 0
      (freeToTruncated N).toLinearMap := by
    intro n x hx
    rw [Nat.add_zero, ← freeToTruncated_rangeGrading]
    exact ⟨x, hx, rfl⟩
  intro n x hx
  change freeToTruncated N (DirectSum.decompose freeGrading x n) = 0
  change (freeToTruncated N).toLinearMap (DirectSum.decompose freeGrading x n) = 0
  rw [GradedHilbert.raisesDegree_component freeGrading (truncatedGrading N)
    (freeToTruncated N).toLinearMap hf,
    (show (freeToTruncated N).toLinearMap x = 0 from hx)]
  simp

abbrev TruncatedEnveloping (N : ℕ) := UniversalEnvelopingAlgebra ℚ (TruncatedLie N)

def truncatedEnvelopingGrading (N : ℕ) : ℕ → Submodule ℚ (TruncatedEnveloping N) :=
  FreeLieAlgebra.generatedEnvelopingGrading (freeToTruncated N) (freeToTruncated_surjective N)
    (freeToTruncated_ker_isHomogeneous N)

instance truncatedEnvelopingGradedAlgebra (N : ℕ) : GradedAlgebra (truncatedEnvelopingGrading N) :=
  FreeLieAlgebra.generatedEnvelopingGradedAlgebra _ _ _

instance finiteDimensional_truncatedEnvelopingGrading (N n : ℕ) :
    FiniteDimensional ℚ (truncatedEnvelopingGrading N n) :=
  FreeLieAlgebra.finiteDimensional_generatedEnvelopingGrading _ _ _ _

theorem iota_mem_truncatedEnvelopingGrading (N : ℕ) {n : ℕ} {x : TruncatedLie N}
    (hx : x ∈ truncatedGrading N n) :
    UniversalEnvelopingAlgebra.ι ℚ x ∈ truncatedEnvelopingGrading N n := by
  apply FreeLieAlgebra.ι_mem_generatedEnvelopingGrading
  rw [freeToTruncated_rangeGrading]
  exact hx

def truncatedBasis (N : ℕ) :
    Module.Basis (Fin (Module.finrank ℚ (TruncatedLie N))) ℚ (TruncatedLie N) :=
  GradedHilbert.finiteHomogeneousBasis (truncatedGrading N)

def truncatedBasisDegree (N : ℕ) : Fin (Module.finrank ℚ (TruncatedLie N)) → ℕ :=
  GradedHilbert.finiteHomogeneousBasisDegree (truncatedGrading N)

theorem truncatedBasisDegree_pos (N : ℕ) (i : Fin (Module.finrank ℚ (TruncatedLie N))) :
    0 < truncatedBasisDegree N i :=
  GradedHilbert.finiteHomogeneousBasisDegree_pos _ (truncatedGrading_zero N) i

theorem truncated_pbwGrading_eq (N : ℕ) :
    UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule (truncatedBasis N) (truncatedBasisDegree N) =
      truncatedEnvelopingGrading N :=
  UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule_eq_intrinsic _ _ _
    (fun i => iota_mem_truncatedEnvelopingGrading N (GradedHilbert.finiteHomogeneousBasis_mem _ i))

def envelopingTruncationMap (N : ℕ) : ConstructedEnveloping →ₐ[ℚ] TruncatedEnveloping N :=
  UniversalEnvelopingAlgebra.quotientMap (_root_.LieIdeal.degreeGE constructedGrading N)

theorem envelopingTruncationMap_injOn_piece {N n : ℕ} (hn : n < N) :
    Set.InjOn (envelopingTruncationMap N) (envelopingGrading n) :=
  UniversalEnvelopingAlgebra.truncationMap_injOn_piece envelopingGrading constructedGrading
    (fun _ _ hx => iota_mem_envelopingGrading hx) hn

theorem envelopingTruncationMap_preservesComponents (N : ℕ) :
    GradedHilbert.PreservesComponents envelopingGrading (truncatedEnvelopingGrading N)
      (envelopingTruncationMap N).toLinearMap := by
  let b := GradedHilbert.homogeneousBasis constructedGrading
  let I := GradedHilbert.homogeneousBasisIndex constructedGrading
  let _ : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  apply GradedHilbert.preservesComponents_of_basis envelopingGrading
    (truncatedEnvelopingGrading N) (UniversalEnvelopingAlgebra.orderedMonomialBasis b)
    (fun w => UniversalEnvelopingAlgebra.pbwListWeight Sigma.fst w.1)
  · intro w
    rw [UniversalEnvelopingAlgebra.orderedMonomialBasis_apply]
    change UniversalEnvelopingAlgebra.pbwMonomial b w.1 ∈
      envelopingGrading (UniversalEnvelopingAlgebra.pbwListWeight Sigma.fst w.1)
    exact UniversalEnvelopingAlgebra.pbwMonomial_mem_intrinsic envelopingGrading b Sigma.fst
      (fun i => iota_mem_envelopingGrading (GradedHilbert.homogeneousBasis_mem _ i)) w.1
  · intro w
    rw [UniversalEnvelopingAlgebra.orderedMonomialBasis_apply]
    change envelopingTruncationMap N (UniversalEnvelopingAlgebra.pbwMonomial b w.1) ∈ _
    unfold UniversalEnvelopingAlgebra.pbwMonomial UniversalEnvelopingAlgebra.pbwListWeight
    rw [map_list_prod, List.map_map]
    apply SetLike.list_prod_map_mem_graded
    intro i _
    change UniversalEnvelopingAlgebra.quotientMap
      (_root_.LieIdeal.degreeGE constructedGrading N) (UniversalEnvelopingAlgebra.ι ℚ (b i)) ∈ _
    rw [UniversalEnvelopingAlgebra.quotientMap_ι]
    apply iota_mem_truncatedEnvelopingGrading
    exact ⟨b i, GradedHilbert.homogeneousBasis_mem _ i, rfl⟩

def envelopingTruncationCoalgHom (N : ℕ) : ConstructedEnveloping →ₗc[ℚ] TruncatedEnveloping N :=
  UniversalEnvelopingAlgebra.pbwMapCoalgHom
    (LieIdeal.quotientMkLieHom (_root_.LieIdeal.degreeGE constructedGrading N))

@[simp]
theorem envelopingTruncationCoalgHom_apply (N : ℕ) (x : ConstructedEnveloping) :
    envelopingTruncationCoalgHom N x = envelopingTruncationMap N x := rfl

theorem envelopingTruncationMap_ker_le_degreeGE (N : ℕ) :
    (envelopingTruncationMap N).toLinearMap.ker ≤ GradedHilbert.degreeGE envelopingGrading N := by
  apply UniversalEnvelopingAlgebra.quotientMap_ker_le_degreeGE
  intro x hx
  exact GradedHilbert.map_degreeGE_le constructedGrading envelopingGrading
    (UniversalEnvelopingAlgebra.ι ℚ).toLinearMap
    (fun _ _ hx => iota_mem_envelopingGrading hx) N ⟨x, hx, rfl⟩

theorem envelopingTruncationMap_injOn_degreeLE {N m : ℕ} (hm : m < N) :
    Set.InjOn (envelopingTruncationMap N) (GradedHilbert.degreeLE envelopingGrading m) :=
  GradedHilbert.injOn_degreeLE_of_ker_le_degreeGE envelopingGrading
    (envelopingTruncationMap N).toLinearMap (envelopingTruncationMap_ker_le_degreeGE N) hm

end

end HopfAmenability.NonamenableEngel
