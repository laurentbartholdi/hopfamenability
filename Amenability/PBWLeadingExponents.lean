/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.WeightedPBW
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# Multiplicity indices for the existing PBW basis

This is a reindexing of `orderedMonomialBasis`, not a new PBW theorem.
Intrinsic weight and PBW length are separate numerical functions.
The subtraction lemma records the order fact needed for coalgebra contraction.
The pivot-count and subcoalgebra-density theorems are not yet supplied here.
-/

open Module

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]

/-- Sorted PBW words and finitely supported multiplicity vectors. -/
def pbwWordEquivExponent : PBWWord ι ≃ (ι →₀ ℕ) :=
  pbwWordEquivMultiset.trans Multiset.toFinsupp.toEquiv

@[simp]
theorem pbwWordEquivExponent_apply (word : PBWWord ι) (i : ι) :
    pbwWordEquivExponent word i = word.1.count i := by
  simp [pbwWordEquivExponent, pbwWordEquivMultiset]

/-- The actual enveloping-algebra PBW basis indexed by multiplicities. -/
def exponentMonomialBasis (b : Basis ι k L) :
    Basis (ι →₀ ℕ) k (UniversalEnvelopingAlgebra k L) :=
  (orderedMonomialBasis b).reindex pbwWordEquivExponent

@[simp]
theorem exponentMonomialBasis_apply (b : Basis ι k L) (a : ι →₀ ℕ) :
    exponentMonomialBasis b a =
      orderedMonomial b (pbwWordEquivExponent.symm a) := by
  simp [exponentMonomialBasis]

/-- Intrinsic degree of an exponent vector. -/
def exponentWeight (weight : ι → ℕ) (a : ι →₀ ℕ) : ℕ := a.weight weight

/-- Number of PBW letters. This is not intrinsic degree. -/
def exponentLength (a : ι →₀ ℕ) : ℕ := a.degree

@[simp]
theorem exponentLength_word (word : PBWWord ι) :
    exponentLength (pbwWordEquivExponent word) = word.1.length := by
  change (Multiset.toFinsupp (word.1 : Multiset ι)).sum (fun _ n => n) = _
  exact Multiset.toFinsupp_sum_eq _

theorem exponentWeight_word (weight : ι → ℕ) (word : PBWWord ι) :
    exponentWeight weight (pbwWordEquivExponent word) =
      pbwListWeight weight word.1 := by
  have hs := Finset.sum_multiset_map_count (word.1 : Multiset ι) weight
  simpa [exponentWeight, Finsupp.weight_apply, Finsupp.sum,
    pbwWordEquivExponent, pbwWordEquivMultiset, pbwListWeight,
    nsmul_eq_mul] using hs.symm

omit [LinearOrder ι] in
@[simp]
theorem exponentWeight_add (weight : ι → ℕ) (a b : ι →₀ ℕ) :
    exponentWeight weight (a + b) = exponentWeight weight a + exponentWeight weight b :=
  map_add (Finsupp.weight weight) a b

omit [LinearOrder ι] in
@[simp]
theorem exponentWeight_single (weight : ι → ℕ) (i : ι) :
    exponentWeight weight (Finsupp.single i 1) = weight i := by
  simp [exponentWeight, Finsupp.weight_apply]

omit [LinearOrder ι] in
theorem exponentWeight_sub_single (weight : ι → ℕ) {a : ι →₀ ℕ} {i : ι}
    (hi : a i ≠ 0) :
    exponentWeight weight (a - Finsupp.single i 1) + weight i = exponentWeight weight a :=
  Finsupp.weight_sub_single_add hi

omit [LinearOrder ι] in
/-- Adding the same exponent vector preserves the chosen monomial order. -/
theorem monomialOrder_add_lt (m : MonomialOrder ι) {a b : ι →₀ ℕ}
    (hab : m.toSyn a < m.toSyn b) (c : ι →₀ ℕ) :
    m.toSyn (a + c) < m.toSyn (b + c) := by
  simpa only [map_add, add_comm] using add_lt_add_right hab (m.toSyn c)

omit [LinearOrder ι] in
/-- Subtraction preserves strict leading-term comparisons on surviving
monomials. Both positivity hypotheses are essential. -/
theorem monomialOrder_sub_single_lt (m : MonomialOrder ι) {a b : ι →₀ ℕ} {i : ι}
    (ha : a i ≠ 0) (hb : b i ≠ 0) (hab : m.toSyn a < m.toSyn b) :
    m.toSyn (a - Finsupp.single i 1) < m.toSyn (b - Finsupp.single i 1) := by
  apply (add_lt_add_iff_right (m.toSyn (Finsupp.single i 1))).mp
  simpa only [← map_add, Finsupp.sub_add_single_one_cancel ha,
    Finsupp.sub_add_single_one_cancel hb] using hab

/-- Right multiplication has coefficient one on the exponent obtained by
adding one letter; every correction has strictly smaller PBW length. -/
theorem exponentMonomial_mul_iota_sub_mem (b : Basis ι k L)
    (a : ι →₀ ℕ) (i : ι) :
    exponentMonomialBasis b a * UniversalEnvelopingAlgebra.ι k (b i) -
        exponentMonomialBasis b (a + Finsupp.single i 1) ∈
      monomialFiltration b (exponentLength a) := by
  let u := (pbwWordEquivExponent (ι := ι)).symm a
  let v := (pbwWordEquivExponent (ι := ι)).symm (a + Finsupp.single i 1)
  have hu : Multiset.toFinsupp (u.1 : Multiset ι) = a :=
    pbwWordEquivExponent.apply_symm_apply a
  have hv : Multiset.toFinsupp (v.1 : Multiset ι) = a + Finsupp.single i 1 :=
    pbwWordEquivExponent.apply_symm_apply _
  have hp : ((u.1 ++ [i] : List ι) : Multiset ι) = (v.1 : Multiset ι) := by
    apply Multiset.toFinsupp.injective
    change Multiset.toFinsupp ((u.1 : Multiset ι) + {i}) = _
    simp only [Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, hu, hv]
  have hperm : (u.1 ++ [i]).Perm v.1 := Quotient.exact hp
  have h := pbwMonomial_perm_sub_mem_filtration b hperm
  have hlen : u.1.length = exponentLength a := by
    simpa [u] using (exponentLength_word u).symm
  simpa [exponentMonomialBasis_apply, orderedMonomial, pbwMonomial_append,
    pbwMonomial_cons, pbwMonomial_nil, List.length_append, hlen, u, v] using h

end

end UniversalEnvelopingAlgebra
