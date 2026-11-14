/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PBWInitialSubcoalgebra
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! # Leading exponents under right multiplication in an enveloping algebra -/

open Module

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]

/-- The PBW length filtration is precisely polynomial total degree under
the linear symbol map. This asserts no multiplicativity of that map. -/
theorem mem_monomialFiltration_iff_symbol_totalDegree (b : Basis ι k L)
    (x : UniversalEnvelopingAlgebra k L) (n : ℕ) :
    x ∈ monomialFiltration b n ↔ (pbwSymbol b x).totalDegree ≤ n := by
  classical
  constructor
  · intro hx
    have hle : monomialFiltration b n ≤
        (MvPolynomial.restrictTotalDegree ι k n).comap (pbwSymbol b).toLinearMap := by
      rw [monomialFiltration_eq_orderedMonomialFiltration, orderedMonomialFiltration]
      apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      change pbwSymbol b (orderedMonomial b w) ∈ MvPolynomial.restrictTotalDegree ι k n
      rw [MvPolynomial.mem_restrictTotalDegree, pbwSymbol_ordered,
        MvPolynomial.totalDegree_monomial _ one_ne_zero]
      change exponentLength (pbwWordEquivExponent w) ≤ n
      rwa [exponentLength_word]
    exact (MvPolynomial.mem_restrictTotalDegree ι n _).mp (hle hx)
  · intro hx
    let B := exponentMonomialBasis b
    have hexpand := B.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hexpand
    rw [← hexpand]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.smul_mem
    have hcoeff : (pbwSymbol b x).coeff a ≠ 0 := by
      rw [coeff_pbwSymbol]
      exact Finsupp.mem_support_iff.mp ha
    have hdegree : a.degree ≤ n :=
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)).trans hx
    rw [exponentMonomialBasis_apply]
    rw [monomialFiltration_eq_orderedMonomialFiltration]
    apply orderedMonomial_mem_orderedMonomialFiltration b
    have hlen := exponentLength_word (pbwWordEquivExponent.symm a)
    rw [Equiv.apply_symm_apply] at hlen
    exact hlen ▸ hdegree

/-- The correction to multiplication by one variable under the PBW symbol
map, kept as an actual linear endomorphism of the UEA. -/
def rightMultiplicationError (b : Basis ι k L) (i : ι) :
    UniversalEnvelopingAlgebra k L →ₗ[k] UniversalEnvelopingAlgebra k L :=
  LinearMap.mulRight k (UniversalEnvelopingAlgebra.ι k (b i)) -
    (pbwSymbol b).symm.toLinearMap.comp
      ((LinearMap.mulLeft k (MvPolynomial.X i)).comp (pbwSymbol b).toLinearMap)

theorem rightMultiplicationError_basis (b : Basis ι k L) (i : ι) (a : ι →₀ ℕ) :
    rightMultiplicationError b i (exponentMonomialBasis b a) =
      exponentMonomialBasis b a * UniversalEnvelopingAlgebra.ι k (b i) -
        exponentMonomialBasis b (a + Finsupp.single i 1) := by
  have htop : (pbwSymbol b).symm
      (MvPolynomial.X i * pbwSymbol b (exponentMonomialBasis b a)) =
        exponentMonomialBasis b (a + Finsupp.single i 1) := by
    apply (pbwSymbol b).injective
    rw [LinearEquiv.apply_symm_apply, pbwSymbol_basis, pbwSymbol_basis]
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm]
  simp only [rightMultiplicationError, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rw [htop]

/-- Right multiplication corrections preserve the preceding length bound. -/
theorem rightMultiplicationError_mem (b : Basis ι k L) (i : ι) {n : ℕ}
    {x : UniversalEnvelopingAlgebra k L} (hx : x ∈ monomialFiltration b n) :
    rightMultiplicationError b i x ∈ monomialFiltration b n := by
  have hle : monomialFiltration b n ≤
      (monomialFiltration b n).comap (rightMultiplicationError b i) := by
    conv_lhs => rw [monomialFiltration_eq_orderedMonomialFiltration, orderedMonomialFiltration]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hword : orderedMonomial b w = exponentMonomialBasis b (pbwWordEquivExponent w) := by
      rw [exponentMonomialBasis_apply, Equiv.symm_apply_apply]
    change rightMultiplicationError b i (orderedMonomial b w) ∈ monomialFiltration b n
    rw [hword, rightMultiplicationError_basis]
    exact monomialFiltration_mono b (by rwa [exponentLength_word])
      (exponentMonomial_mul_iota_sub_mem b (pbwWordEquivExponent w) i)
  exact hle hx

variable [WellFoundedGT ι]

/-- The true leading exponent of a right product is translated by the
generator exponent. The lower PBW-length corrections cannot cancel it. -/
theorem pbwSymbol_mul_iota_degree (b : Basis ι k L) (i : ι)
    (x : UniversalEnvelopingAlgebra k L) (hx : x ≠ 0) :
    x * UniversalEnvelopingAlgebra.ι k (b i) ≠ 0 ∧
      MonomialOrder.degLex.degree (pbwSymbol b (x * UniversalEnvelopingAlgebra.ι k (b i))) =
        MonomialOrder.degLex.degree (pbwSymbol b x) + Finsupp.single i 1 := by
  let p := pbwSymbol b x
  let q := MvPolynomial.X i * p
  let e := pbwSymbol b (rightMultiplicationError b i x)
  have hp : p ≠ 0 := (pbwSymbol b).map_ne_zero_iff.mpr hx
  have hq : MonomialOrder.degLex.degree q =
      MonomialOrder.degLex.degree p + Finsupp.single i 1 := by
    rw [MonomialOrder.degree_mul (MvPolynomial.X_ne_zero i) hp,
      MonomialOrder.degree_X, add_comm]
  have hqtotal : q.totalDegree = p.totalDegree + 1 := by
    rw [← MvPolynomial.degree_degLexDegree, hq, map_add, Finsupp.degree_single,
      MvPolynomial.degree_degLexDegree]
  have he : e.totalDegree ≤ p.totalDegree := by
    apply (mem_monomialFiltration_iff_symbol_totalDegree b _ _).mp
    apply rightMultiplicationError_mem
    exact (mem_monomialFiltration_iff_symbol_totalDegree b x _).mpr le_rfl
  have hlt : MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree e) <
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree q) := by
    rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    simpa only [ofDegLex_toDegLex, MvPolynomial.degree_degLexDegree, hqtotal] using
      lt_of_le_of_lt he (Nat.lt_succ_self p.totalDegree)
  have heq : pbwSymbol b (x * UniversalEnvelopingAlgebra.ι k (b i)) = q + e := by
    change _ = q + pbwSymbol b
      (x * UniversalEnvelopingAlgebra.ι k (b i) - (pbwSymbol b).symm q)
    rw [map_sub, LinearEquiv.apply_symm_apply]
    abel
  have hdeg := MonomialOrder.degree_add_of_lt hlt
  rw [← heq, hq] at hdeg
  refine ⟨?_, hdeg⟩
  intro hzero
  rw [hzero, map_zero, MonomialOrder.degree_zero] at hdeg
  have hc := congrArg (fun a : ι →₀ ℕ => a i) hdeg
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hc
  omega

/-- Right ideals are represented as actual modules over the opposite
enveloping algebra. Their PBW leading sets are upward closed. -/
theorem leadingExponents_rightModule_isUpperSet (b : Basis ι k L)
    (J : Submodule (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ (UniversalEnvelopingAlgebra k L)) :
    IsUpperSet (leadingExponents b MonomialOrder.degLex (J.restrictScalars k)) := by
  apply Finsupp.isUpperSet_of_add_single
  rintro a ⟨x, hx, hxne, hxa⟩ i
  obtain ⟨hyne, hya⟩ := pbwSymbol_mul_iota_degree b i x hxne
  refine ⟨x * UniversalEnvelopingAlgebra.ι k (b i), ?_, hyne, ?_⟩
  · exact J.smul_mem (MulOpposite.op (UniversalEnvelopingAlgebra.ι k (b i))) hx
  · rw [hya, hxa]

end

end UniversalEnvelopingAlgebra
