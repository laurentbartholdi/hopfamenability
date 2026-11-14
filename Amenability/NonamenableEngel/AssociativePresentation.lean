/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Construction

/-! # The actual associative presentation and finite relator budgets -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

open scoped ENNReal

def associativeRelator (r : RelatorLabel) : FreeAlgebra ℚ (Fin 4) :=
  FreeLieAlgebra.associativeImage (engelRelator r)

def associativeRelatorSet : Set (FreeAlgebra ℚ (Fin 4)) :=
  FreeLieAlgebra.associativeImage '' engelRelatorSet

theorem exists_relatorIndex (r : associativeRelatorSet) :
    ∃ l, associativeRelator l = r.val := by
  obtain ⟨x, ⟨l, rfl⟩, hx⟩ := r.2
  exact ⟨l, hx⟩

def relatorIndex (r : associativeRelatorSet) : RelatorLabel :=
  Classical.choose (exists_relatorIndex r)

theorem associativeRelator_relatorIndex (r : associativeRelatorSet) :
    associativeRelator (relatorIndex r) = r.val := Classical.choose_spec (exists_relatorIndex r)

theorem relatorIndex_injective : Function.Injective relatorIndex := by
  intro r s hrs
  apply Subtype.ext
  rw [← associativeRelator_relatorIndex r, ← associativeRelator_relatorIndex s, hrs]

def associativeRelatorDegree (r : associativeRelatorSet) : ℕ := relatorDegree (relatorIndex r)

theorem associativeRelator_mem (r : associativeRelatorSet) :
    r.val ∈ FreeAlgebra.wordGrading ℚ (Fin 4) (associativeRelatorDegree r) := by
  rw [← associativeRelator_relatorIndex r]
  exact engelRelator_mem (relatorIndex r)

theorem associativeRelatorDegree_ge_two (r : associativeRelatorSet) :
    2 ≤ associativeRelatorDegree r := relatorDegree_ge_two (relatorIndex r)

theorem associative_finite_degree_budget (s : Finset associativeRelatorSet) :
    ∑ r ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (associativeRelatorDegree r - 1) ≤ (2 : ℝ≥0∞)⁻¹ := by
  classical
  have h := actual_finite_degree_budget (s.image relatorIndex)
  rw [Finset.sum_image (fun _ _ _ _ h => relatorIndex_injective h)] at h
  have hterm (r : associativeRelatorSet) :
      (2 : ℝ≥0∞)⁻¹ ^ (associativeRelatorDegree r - 1) ≠ ⊤ := by finiteness
  apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun r _ => hterm r))
    (by finiteness)).mp
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness)]
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    associativeRelatorDegree, one_div] using h

def freeAssociativeQuotientMap : FreeAlgebra ℚ (Fin 4) →ₐ[ℚ] ConstructedEnveloping :=
  (FreeLieAlgebra.presentationEquiv engelRelatorSet).symm.toAlgHom.comp
    (FreeLieAlgebra.associativeQuotientMap engelRelatorSet)

theorem freeAssociativeQuotientMap_surjective : Function.Surjective freeAssociativeQuotientMap :=
  (FreeLieAlgebra.presentationEquiv engelRelatorSet).symm.surjective.comp
    (RingCon.mkₐ_surjective (α := ℚ) _)

theorem freeAssociativeQuotientMap_ker :
    TwoSidedIdeal.ker freeAssociativeQuotientMap = TwoSidedIdeal.span associativeRelatorSet := by
  ext f
  rw [TwoSidedIdeal.mem_ker]
  constructor
  · intro hf
    have hq : FreeLieAlgebra.associativeQuotientMap engelRelatorSet f = 0 := by
      apply (FreeLieAlgebra.presentationEquiv engelRelatorSet).symm.injective
      rw [map_zero]
      exact hf
    exact Quotient.exact hq
  · intro hf
    have hq : FreeLieAlgebra.associativeQuotientMap engelRelatorSet f = 0 := Quotient.sound hf
    change (FreeLieAlgebra.presentationEquiv engelRelatorSet).symm
      (FreeLieAlgebra.associativeQuotientMap engelRelatorSet f) = 0
    rw [hq, map_zero]

theorem freeAssociativeQuotientMap_generator (i : Fin 4) :
    freeAssociativeQuotientMap (FreeAlgebra.ι ℚ i) =
      UniversalEnvelopingAlgebra.ι ℚ (generator i) := by
  apply (FreeLieAlgebra.presentationEquiv engelRelatorSet).injective
  change (FreeLieAlgebra.presentationEquiv engelRelatorSet)
    ((FreeLieAlgebra.presentationEquiv engelRelatorSet).symm
      (FreeLieAlgebra.associativeQuotientMap engelRelatorSet (FreeAlgebra.ι ℚ i))) = _
  rw [AlgEquiv.apply_symm_apply]
  change FreeLieAlgebra.associativeQuotientMap engelRelatorSet (FreeAlgebra.ι ℚ i) =
    FreeLieAlgebra.presentationEquiv engelRelatorSet (UniversalEnvelopingAlgebra.ι ℚ
      (LieIdeal.quotientMkLieHom (FreeLieAlgebra.relatorIdeal engelRelatorSet)
        (FreeLieAlgebra.of ℚ i)))
  rw [FreeLieAlgebra.presentationEquiv_ι_mk]
  congr 1
  exact (FreeLieAlgebra.associativeLieHom_of i).symm

theorem freeAssociativeQuotientMap_mem_degree (n : ℕ) {f : FreeAlgebra ℚ (Fin 4)}
    (hf : f ∈ FreeAlgebra.wordGrading ℚ (Fin 4) n) :
    freeAssociativeQuotientMap f ∈ envelopingGrading n := by
  change (FreeLieAlgebra.presentationEquiv engelRelatorSet)
    ((FreeLieAlgebra.presentationEquiv engelRelatorSet).symm
      (FreeLieAlgebra.associativeQuotientMap engelRelatorSet f)) ∈
        FreeLieAlgebra.presentedWordGrading engelRelatorSet n
  rw [AlgEquiv.apply_symm_apply]
  exact ⟨f, hf, rfl⟩

theorem associativeRelator_constantTerm (r : FreeAlgebra ℚ (Fin 4))
    (hr : r ∈ associativeRelatorSet) : FreeAlgebra.constantTerm r = 0 := by
  let r' : associativeRelatorSet := ⟨r, hr⟩
  have hd := associativeRelatorDegree_ge_two r'
  have hm := associativeRelator_mem r'
  have heq : associativeRelatorDegree r' = (associativeRelatorDegree r' - 1) + 1 := by omega
  rw [heq] at hm
  exact FreeAlgebra.constantTerm_eq_zero_of_mem_wordGrading_succ hm

end

end HopfAmenability.NonamenableEngel
