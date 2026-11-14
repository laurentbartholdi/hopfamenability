/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Basis.Defs

/-! # First-letter operators on the actual free associative algebra -/

namespace FreeAlgebra

noncomputable section

variable {k X : Type*} [Field k]

theorem equiv_wordBasis (w : FreeMonoid X) :
    equivMonoidAlgebraFreeMonoid (basisFreeMonoid k X w) = MonoidAlgebra.single w 1 := by
  simp only [basisFreeMonoid, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  change equivMonoidAlgebraFreeMonoid (equivMonoidAlgebraFreeMonoid.symm
    ((MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single w 1))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem wordBasis_one : basisFreeMonoid k X (1 : FreeMonoid X) = 1 := by
  apply equivMonoidAlgebraFreeMonoid.injective
  rw [equiv_wordBasis, map_one]
  rfl

theorem wordBasis_mul (u v : FreeMonoid X) :
    basisFreeMonoid k X (u * v) = basisFreeMonoid k X u * basisFreeMonoid k X v := by
  apply equivMonoidAlgebraFreeMonoid.injective
  rw [equiv_wordBasis, map_mul, equiv_wordBasis, equiv_wordBasis]
  simp only [MonoidAlgebra.single_mul_single, one_mul]

theorem wordBasis_of (i : X) : basisFreeMonoid k X (FreeMonoid.of i) = ι k i := by
  apply equivMonoidAlgebraFreeMonoid.injective
  rw [equiv_wordBasis]
  simp only [equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply, lift_ι_apply]
  rfl

theorem wordBasis_cons (i : X) (w : List X) :
    basisFreeMonoid k X (FreeMonoid.ofList (i :: w)) =
      ι k i * basisFreeMonoid k X (FreeMonoid.ofList w) := by
  change basisFreeMonoid k X (FreeMonoid.of i * FreeMonoid.ofList w) = _
  rw [wordBasis_mul, wordBasis_of]

/-- The constant coefficient, obtained by setting every generator to zero. -/
def constantTerm : FreeAlgebra k X →ₐ[k] k := lift k (fun _ => 0)

@[simp]
theorem constantTerm_wordBasis (w : List X) :
    constantTerm (basisFreeMonoid k X (FreeMonoid.ofList w)) = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp only [FreeMonoid.ofList_nil, wordBasis_one, map_one, ite_true]
  | cons i w =>
      rw [wordBasis_cons, map_mul]
      simp only [constantTerm, lift_ι_apply, zero_mul, List.cons_ne_nil, ite_false]

variable [DecidableEq X]

/-- Delete the first letter when it is `i`; otherwise return zero.
The definition is linear on the existing free-word basis. -/
def firstLetter (i : X) : FreeAlgebra k X →ₗ[k] FreeAlgebra k X :=
  (basisFreeMonoid k X).constr k (fun w => match FreeMonoid.toList w with
    | [] => 0
    | j :: tail => if j = i then basisFreeMonoid k X (FreeMonoid.ofList tail) else 0)

@[simp]
theorem firstLetter_wordBasis (i : X) (w : FreeMonoid X) :
    firstLetter i (basisFreeMonoid k X w) = match FreeMonoid.toList w with
      | [] => 0
      | j :: tail => if j = i then basisFreeMonoid k X (FreeMonoid.ofList tail) else 0 := by
  exact (basisFreeMonoid k X).constr_basis k _ w

@[simp]
theorem firstLetter_one (i : X) : firstLetter i (1 : FreeAlgebra k X) = 0 := by
  rw [← wordBasis_one, firstLetter_wordBasis]
  rfl

theorem firstLetter_ι_mul (i j : X) (g : FreeAlgebra k X) :
    firstLetter i (ι k j * g) = if j = i then g else 0 := by
  have h : (firstLetter (k := k) i).comp (LinearMap.mulLeft k (ι k j)) =
      if j = i then LinearMap.id else 0 := by
    apply (basisFreeMonoid k X).ext
    intro w
    change firstLetter i (ι k j * basisFreeMonoid k X w) = _
    rw [← FreeMonoid.ofList_toList w, ← wordBasis_cons, firstLetter_wordBasis]
    simp only [FreeMonoid.toList_ofList]
    by_cases hj : j = i <;> simp only [hj, ite_true, ite_false, LinearMap.id_apply,
      LinearMap.zero_apply, FreeMonoid.ofList_toList]
  by_cases hj : j = i <;>
    simpa only [hj, ite_true, ite_false, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.id_apply, LinearMap.zero_apply] using LinearMap.congr_fun h g

/-- The first-letter rule has a constant-term error, not an algebra
derivation error of the form `f * firstLetter i g`. -/
theorem firstLetter_mul (i : X) (f g : FreeAlgebra k X) :
    firstLetter i (f * g) = firstLetter i f * g + constantTerm f • firstLetter i g := by
  have h : (firstLetter i).comp (LinearMap.mulRight k g) =
      (LinearMap.mulRight k g).comp (firstLetter i) +
        (LinearMap.toSpanSingleton k _ (firstLetter i g)).comp constantTerm.toLinearMap := by
    apply (basisFreeMonoid k X).ext
    intro w
    obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
    change firstLetter i (basisFreeMonoid k X (FreeMonoid.ofList w) * g) =
      firstLetter i (basisFreeMonoid k X (FreeMonoid.ofList w)) * g +
        constantTerm (basisFreeMonoid k X (FreeMonoid.ofList w)) • firstLetter i g
    cases w with
    | nil => simp only [FreeMonoid.ofList_nil, wordBasis_one, one_mul, firstLetter_one,
        zero_mul, map_one, one_smul, zero_add]
    | cons j w =>
        rw [wordBasis_cons, mul_assoc, firstLetter_ι_mul, firstLetter_ι_mul]
        have hconstant : constantTerm (ι k j * basisFreeMonoid k X (FreeMonoid.ofList w)) = 0 := by
          simp [constantTerm]
        rw [hconstant, zero_smul, add_zero]
        by_cases hj : j = i <;> simp only [hj, ite_true, ite_false, zero_mul]
  exact LinearMap.congr_fun h f

/-- On an ideal expression `a*r*b`, a relator of constant coefficient zero
leaves only a right multiple of its first-letter derivative modulo `(r)`. -/
theorem firstLetter_mul_relator_mul (i : X) (a r b : FreeAlgebra k X)
    (hr : constantTerm r = 0) :
    firstLetter i (a * r * b) = firstLetter i a * r * b +
      constantTerm a • (firstLetter i r * b) := by
  rw [firstLetter_mul i (a * r) b, map_mul (constantTerm (k := k) (X := X)) a r,
    hr, mul_zero, zero_smul, add_zero, firstLetter_mul i a r, add_mul, smul_mul_assoc]

variable [Fintype X]

/-- The unique first-letter decomposition, with the constant term kept. -/
theorem firstLetter_reconstruct (f : FreeAlgebra k X) :
    algebraMap k (FreeAlgebra k X) (constantTerm f) +
      ∑ i : X, ι k i * firstLetter i f = f := by
  have h : (Algebra.linearMap k (FreeAlgebra k X)).comp constantTerm.toLinearMap +
        ∑ i : X, (LinearMap.mulLeft k (ι k i)).comp (firstLetter i) = LinearMap.id := by
    apply (basisFreeMonoid k X).ext
    intro w
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply, Algebra.linearMap_apply,
      AlgHom.toLinearMap_apply]
    change algebraMap k (FreeAlgebra k X) (constantTerm (basisFreeMonoid k X w)) +
      ∑ i : X, ι k i * firstLetter i (basisFreeMonoid k X w) = basisFreeMonoid k X w
    obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
    cases w with
    | nil =>
        rw [FreeMonoid.ofList_nil, wordBasis_one]
        simp only [map_one, firstLetter_one, mul_zero, Finset.sum_const_zero, add_zero]
    | cons j w =>
        rw [constantTerm_wordBasis]
        simp only [List.cons_ne_nil, ite_false, map_zero, zero_add, firstLetter_wordBasis,
          FreeMonoid.toList_ofList, mul_ite, mul_zero]
        simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
          (wordBasis_cons (k := k) j w).symm
  simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.id_apply, Algebra.linearMap_apply,
    AlgHom.toLinearMap_apply] using LinearMap.congr_fun h f

/-- First-letter coordinates of a sum of generator multiples are its
original coefficient vector. -/
theorem firstLetter_sum_ι_mul (i : X) (f : X → FreeAlgebra k X) :
    firstLetter i (∑ j, ι k j * f j) = f i := by
  simp [map_sum, firstLetter_ι_mul]

end

end FreeAlgebra
