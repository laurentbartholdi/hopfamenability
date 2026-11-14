/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingTransport
import Amenability.FreeAlgebraFirstLetter
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The genuine word-length grading of a free associative algebra -/

namespace FreeAlgebra

noncomputable section

variable (k : Type*) [Field k] (X : Type*)

/-- Word length is an additive degree on the additive form of the free monoid. -/
def wordLength : Additive (FreeMonoid X) →+ ℕ where
  toFun w := (FreeMonoid.toList w.toMul).length
  map_zero' := rfl
  map_add' _ _ := List.length_append

/-- The existing word coordinates, with the additive-monoid convention used
by Mathlib's genuine monoid-algebra grading. -/
def wordCoordinates : FreeAlgebra k X ≃ₐ[k] AddMonoidAlgebra k (Additive (FreeMonoid X)) :=
  equivMonoidAlgebraFreeMonoid.trans (MonoidAlgebra.toAdditiveAlgEquiv k k (FreeMonoid X))

def wordGrading (n : ℕ) : Submodule k (FreeAlgebra k X) :=
  (AddMonoidAlgebra.gradeBy k (wordLength X) n).comap (wordCoordinates k X).toLinearMap

instance wordGradedAlgebra : GradedAlgebra (wordGrading k X) :=
  GradedAlgebra.comapEquiv (wordCoordinates k X) (AddMonoidAlgebra.gradeBy k (wordLength X))

variable {k X}

theorem wordCoordinates_wordBasis (w : FreeMonoid X) :
    wordCoordinates k X (basisFreeMonoid k X w) = AddMonoidAlgebra.single (Additive.ofMul w) 1 := by
  rw [wordCoordinates, AlgEquiv.trans_apply, equiv_wordBasis,
    MonoidAlgebra.toAdditiveAlgEquiv_single]

theorem wordCoordinates_coeff_repr (f : FreeAlgebra k X) (w : FreeMonoid X) :
    (wordCoordinates k X f).coeff (Additive.ofMul w) = (basisFreeMonoid k X).repr f w := by
  classical
  let C : FreeAlgebra k X →ₗ[k] k := (Finsupp.lapply (Additive.ofMul w)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp (wordCoordinates k X).toLinearMap)
  let R : FreeAlgebra k X →ₗ[k] k :=
    (Finsupp.lapply w).comp (basisFreeMonoid k X).repr.toLinearMap
  have h : C = R := by
    apply (basisFreeMonoid k X).ext
    intro v
    change (wordCoordinates k X (basisFreeMonoid k X v)).coeff (Additive.ofMul w) =
      (basisFreeMonoid k X).repr (basisFreeMonoid k X v) w
    simp only [wordCoordinates_wordBasis, AddMonoidAlgebra.coeff_single, Module.Basis.repr_self]
    by_cases hv : v = w
    · subst v; simp
    · have ha : Additive.ofMul v ≠ Additive.ofMul w :=
        fun h => hv (congrArg Additive.toMul h)
      simp [hv, ha]
  exact LinearMap.congr_fun h f

/-- The homogeneous pieces are exactly spans of words of the stated length. -/
theorem wordGrading_eq_span (n : ℕ) :
    wordGrading k X n = Submodule.span k ((basisFreeMonoid k X) ''
      {w : FreeMonoid X | (FreeMonoid.toList w).length = n}) := by
  classical
  ext f
  rw [(basisFreeMonoid k X).mem_span_image]
  constructor
  · intro hf w hw
    change (FreeMonoid.toList w).length = n
    apply hf (Additive.ofMul w)
    apply Finsupp.mem_support_iff.mpr
    change (wordCoordinates k X f).coeff (Additive.ofMul w) ≠ 0
    rw [wordCoordinates_coeff_repr]
    exact Finsupp.mem_support_iff.mp hw
  · intro hf a ha
    change (FreeMonoid.toList a.toMul).length = n
    apply @hf a.toMul
    apply Finsupp.mem_support_iff.mpr
    change (basisFreeMonoid k X).repr f a.toMul ≠ 0
    rw [← wordCoordinates_coeff_repr]
    exact Finsupp.mem_support_iff.mp ha

theorem wordBasis_mem_wordGrading (w : FreeMonoid X) :
    basisFreeMonoid k X w ∈ wordGrading k X (FreeMonoid.toList w).length := by
  change wordCoordinates k X (basisFreeMonoid k X w) ∈
    AddMonoidAlgebra.gradeBy k (wordLength X) (FreeMonoid.toList w).length
  rw [wordCoordinates_wordBasis]
  exact AddMonoidAlgebra.single_mem_gradeBy (wordLength X) (Additive.ofMul w) 1

theorem ι_mem_wordGrading (i : X) : ι k i ∈ wordGrading k X 1 := by
  rw [← wordBasis_of]
  exact wordBasis_mem_wordGrading (FreeMonoid.of i)

theorem wordGrading_zero : wordGrading k X 0 = k ∙ (1 : FreeAlgebra k X) := by
  have hwords : {w : FreeMonoid X | (FreeMonoid.toList w).length = 0} = {1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
    exact ⟨fun h => FreeMonoid.toList.injective h, fun h => by rw [h]; rfl⟩
  rw [wordGrading_eq_span, hwords, Set.image_singleton, wordBasis_one]

/-- Removing a first letter lowers the actual intrinsic word degree by one. -/
theorem firstLetter_map_wordGrading [DecidableEq X] (i : X) (n : ℕ) :
    (wordGrading k X (n + 1)).map (firstLetter i) ≤ wordGrading k X n := by
  rw [wordGrading_eq_span, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
  cases w with
  | nil => simp only [FreeMonoid.toList_ofList, List.length_nil, Set.mem_ofPred_eq] at hw; omega
  | cons j w =>
      have hlen : w.length = n := by
        change w.length + 1 = n + 1 at hw
        omega
      rw [firstLetter_wordBasis]
      simp only [FreeMonoid.toList_ofList]
      split_ifs
      · have hm := wordBasis_mem_wordGrading (k := k) (FreeMonoid.ofList w)
        change basisFreeMonoid k X (FreeMonoid.ofList w) ∈ wordGrading k X n
        rwa [FreeMonoid.toList_ofList, hlen] at hm
      · exact Submodule.zero_mem _

theorem constantTerm_eq_zero_of_mem_wordGrading_succ {n : ℕ} {f : FreeAlgebra k X}
    (hf : f ∈ wordGrading k X (n + 1)) : constantTerm f = 0 := by
  have hle : wordGrading k X (n + 1) ≤
      LinearMap.ker (constantTerm (k := k) (X := X)).toLinearMap := by
    rw [wordGrading_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change constantTerm (basisFreeMonoid k X w) = 0
    obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
    cases w with
    | nil => simp only [FreeMonoid.toList_ofList, List.length_nil, Set.mem_ofPred_eq] at hw; omega
    | cons i w => simp only [constantTerm_wordBasis, List.cons_ne_nil, ite_false]
  exact hle hf

theorem wordLength_fiber_finite [Finite X] (n : ℕ) :
    {w : Additive (FreeMonoid X) | wordLength X w = n}.Finite := by
  change Set.Finite {w : List X | w.length = n}
  exact List.finite_length_eq X n

/-- Every homogeneous component is an actual finite-dimensional subspace
when the alphabet is finite. -/
instance finiteDimensional_wordGrading [Finite X] (n : ℕ) :
    FiniteDimensional k (wordGrading k X n) := by
  let S := {w : Additive (FreeMonoid X) | wordLength X w = n}
  have hS : S.Finite := wordLength_fiber_finite n
  have : FiniteDimensional k (Finsupp.supported k k S) := by
    rw [Finsupp.supported_eq_span_single]
    exact FiniteDimensional.span_of_finite k (hS.image (fun a => Finsupp.single a (1 : k)))
  let e := (wordCoordinates k X).toLinearEquiv.trans (AddMonoidAlgebra.coeffLinearEquiv k)
  let f : wordGrading k X n →ₗ[k] Finsupp.supported k k S :=
    (e.toLinearMap.comp (wordGrading k X n).subtype).codRestrict _ (by
      intro x
      change (↑(e x.1).support : Set (Additive (FreeMonoid X))) ⊆ S
      intro a ha
      exact x.2 a ha)
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext (e.injective (congrArg
      (fun z : Finsupp.supported k k S => (z : Additive (FreeMonoid X) →₀ k)) h))
  exact FiniteDimensional.of_injective f hinj

end

end FreeAlgebra
