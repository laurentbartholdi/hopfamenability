/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.FilteredActionModel
public import Mathlib.Algebra.DirectSum.Decomposition

/-! # The descending filtration associated with a nonnegative grading -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

/-- The homogeneous component, with codomain its graded piece. -/
def gradingComponent (n : ℕ) : V →ₗ[k] G n :=
  (DirectSum.component k ℕ (fun j => G j) n).comp (DirectSum.decomposeLinearEquiv G).toLinearMap

@[simp]
theorem gradingComponent_same (n : ℕ) (v : G n) : gradingComponent G n v = v := by
  simp [gradingComponent]

theorem gradingComponent_ne {i j : ℕ} (hij : i ≠ j) (v : G i) :
    gradingComponent G j v = 0 := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne G v.2 hij

/-- Terms of degree at least `n`, expressed as vanishing of lower components. -/
def gradingFiltration (n : ℕ) : Submodule k V :=
  ⨅ i : Fin n, LinearMap.ker (gradingComponent G i)

theorem mem_gradingFiltration (n : ℕ) (v : V) :
    v ∈ gradingFiltration G n ↔ ∀ i < n, gradingComponent G i v = 0 := by
  simp only [gradingFiltration, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

theorem gradingFiltration_antitone : Antitone (gradingFiltration G) := by
  intro i j hij v hv
  rw [mem_gradingFiltration] at hv ⊢
  exact fun l hl => hv l (hl.trans_le hij)

@[simp]
theorem gradingFiltration_zero : gradingFiltration G 0 = ⊤ := by
  ext v
  simp [mem_gradingFiltration]

theorem gradingFiltration_separated : ⨅ n, gradingFiltration G n = ⊥ := by
  apply bot_unique
  intro v hv
  apply (DirectSum.decomposeLinearEquiv G).injective
  apply DirectSum.ext_component k
  intro n
  have h := (mem_gradingFiltration G (n + 1) v).mp ((Submodule.mem_iInf _).mp hv (n + 1))
  simpa [gradingComponent] using h n (Nat.lt_succ_self n)

theorem grading_mem_filtration (n : ℕ) (v : G n) : (v : V) ∈ gradingFiltration G n := by
  rw [mem_gradingFiltration]
  intro i hi
  exact gradingComponent_ne G (Nat.ne_of_gt hi) v

/-- A filtered vector is a sum of homogeneous vectors of at least its degree. -/
theorem gradingFiltration_eq_iSup (n : ℕ) :
    gradingFiltration G n = ⨆ j : {j : ℕ // n ≤ j}, G j := by
  classical
  apply le_antisymm
  · intro v hv
    rw [← DirectSum.sum_support_decompose G v]
    apply Submodule.sum_mem
    intro j _
    by_cases hnj : n ≤ j
    · exact Submodule.mem_iSup_of_mem ⟨j, hnj⟩ (DirectSum.decompose G v j).2
    · have hz := (mem_gradingFiltration G n v).mp hv j (Nat.lt_of_not_ge hnj)
      change gradingComponent G j v = 0 at hz
      change (gradingComponent G j v : V) ∈ _
      rw [hz, Submodule.coe_zero]
      exact Submodule.zero_mem _
  · apply iSup_le
    intro j v hv
    exact gradingFiltration_antitone G j.2 (grading_mem_filtration G j ⟨v, hv⟩)

/-- A homogeneous vector viewed as a filtered vector. -/
def gradingFiltrationSection (n : ℕ) : G n →ₗ[k] gradingFiltration G n :=
  (G n).subtype.codRestrict _ (grading_mem_filtration G n)

/-- A filtered vector minus its lowest component belongs to the next term. -/
theorem sub_gradingComponent_mem (n : ℕ) (v : gradingFiltration G n) :
    (v : V) - gradingComponent G n v ∈ gradingFiltration G (n + 1) := by
  rw [mem_gradingFiltration]
  intro i hi
  rw [map_sub]
  by_cases h : i = n
  · subst i
    rw [gradingComponent_same, sub_self]
  · have hin : i < n := by omega
    rw [(mem_gradingFiltration G n v).mp v.2 i hin,
      gradingComponent_ne G (Ne.symm h), sub_self]

/-- The `n`th quotient of the descending filtration maps to the degree-`n` piece. -/
def gradingFiltrationPieceMap (n : ℕ) : FiltrationPiece (gradingFiltration G) n →ₗ[k] G n :=
  ((gradingFiltration G (n + 1)).comap (gradingFiltration G n).subtype).liftQ
    ((gradingComponent G n).comp (gradingFiltration G n).subtype) (by
      intro v hv
      exact (mem_gradingFiltration G (n + 1) v).mp hv n (Nat.lt_succ_self n))

@[simp]
theorem gradingFiltrationPieceMap_mk (n : ℕ) (v : gradingFiltration G n) :
    gradingFiltrationPieceMap G n (Submodule.Quotient.mk v) = gradingComponent G n v := rfl

/-- Each associated graded piece is canonically the original homogeneous piece. -/
def gradingFiltrationPieceEquiv (n : ℕ) : FiltrationPiece (gradingFiltration G) n ≃ₗ[k] G n :=
  LinearEquiv.ofLinearMap (gradingFiltrationPieceMap G n)
    (((gradingFiltration G (n + 1)).comap (gradingFiltration G n).subtype).mkQ.comp
      (gradingFiltrationSection G n))
    (by
      apply LinearMap.ext
      intro v
      exact gradingComponent_same G n v)
    (by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        rw [LinearMap.comp_apply, gradingFiltrationPieceMap_mk]
        change Submodule.Quotient.mk (gradingFiltrationSection G n (gradingComponent G n v)) =
          Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq]
        change (gradingComponent G n v : V) - v ∈ gradingFiltration G (n + 1)
        simpa only [neg_sub] using (gradingFiltration G (n + 1)).neg_mem
          (sub_gradingComponent_mem G n v))

/-- The associated graded of a grading's descending filtration recovers the
original vector space by summing its homogeneous components. -/
def gradingFiltrationEquiv : FiltrationGraded (gradingFiltration G) ≃ₗ[k] V :=
  (DirectSum.congrLinearEquiv (gradingFiltrationPieceEquiv G)).trans
    (DirectSum.decomposeLinearEquiv G).symm

@[simp]
theorem gradingFiltrationEquiv_lof (n : ℕ) (v : gradingFiltration G n) :
    gradingFiltrationEquiv G (DirectSum.lof k ℕ _ n (Submodule.Quotient.mk v)) =
      (gradingComponent G n v : V) := by
  change (DirectSum.decomposeLinearEquiv G).symm
    ((DirectSum.congrLinearEquiv (gradingFiltrationPieceEquiv G))
      (DirectSum.lof k ℕ _ n (Submodule.Quotient.mk v))) = _
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    DirectSum.decomposeLinearEquiv_symm_lof]
  rfl

@[simp]
theorem filtrationSymbol_gradingFiltrationEquiv (n : ℕ) (v : gradingFiltration G n) :
    filtrationSymbol (gradingFiltrationEquiv G) n v = (gradingComponent G n v : V) :=
  gradingFiltrationEquiv_lof G n v

end

end HopfAmenability
