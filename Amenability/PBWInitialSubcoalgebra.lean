/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PBWCoalgebraContraction
import Amenability.PolynomialLeadingDerivative
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Initial exponents of a PBW subcoalgebra

The polynomial symbol map below is only a linear equivalence. Its use does
not identify the noncommutative enveloping product with polynomial multiplication.
-/

open Module

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]

/-- The ordered PBW linear symbol map. This is not an algebra morphism. -/
def pbwSymbol (b : Basis ι k L) :
    UniversalEnvelopingAlgebra k L ≃ₗ[k] MvPolynomial ι k :=
  (exponentMonomialBasis b).equiv (MvPolynomial.basisMonomials ι k) (Equiv.refl _)

@[simp]
theorem pbwSymbol_basis (b : Basis ι k L) (a : ι →₀ ℕ) :
    pbwSymbol b (exponentMonomialBasis b a) = MvPolynomial.monomial a 1 := by
  rw [pbwSymbol, Basis.equiv_apply]
  rfl

/-- PBW contraction corresponds linearly to formal polynomial differentiation. -/
theorem pbwSymbol_letterContraction (b : Basis ι k L) (i : ι)
    (x : UniversalEnvelopingAlgebra k L) :
    pbwSymbol b (letterContraction b i x) = MvPolynomial.pderiv i (pbwSymbol b x) := by
  have h : (pbwSymbol b).toLinearMap.comp (letterContraction b i) =
      (MvPolynomial.pderiv i).toLinearMap.comp (pbwSymbol b).toLinearMap := by
    apply (exponentMonomialBasis b).ext
    intro a
    change pbwSymbol b (letterContraction b i (exponentMonomialBasis b a)) =
      MvPolynomial.pderiv i (pbwSymbol b (exponentMonomialBasis b a))
    rw [letterContraction_exponent, map_nsmul, pbwSymbol_basis, pbwSymbol_basis,
      MvPolynomial.pderiv_monomial, ← map_nsmul (MvPolynomial.monomial _) (a i) (1 : k)]
    simp
  exact LinearMap.congr_fun h x

/-- Leading exponents are pivots of nonzero vectors, not the union of their
supports. Homogeneous initial sets will be obtained by restricting the witnesses. -/
def leadingExponents (b : Basis ι k L) (m : MonomialOrder ι)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) : Set (ι →₀ ℕ) :=
  {a | ∃ x ∈ S, x ≠ 0 ∧ m.degree (pbwSymbol b x) = a}

theorem leadingExponents_inf_subset (b : Basis ι k L) (m : MonomialOrder ι)
    (S T : Submodule k (UniversalEnvelopingAlgebra k L)) :
    leadingExponents b m (S ⊓ T) ⊆ leadingExponents b m S ∩ leadingExponents b m T := by
  rintro a ⟨x, hx, hne, ha⟩
  exact ⟨⟨x, hx.1, hne, ha⟩, ⟨x, hx.2, hne, ha⟩⟩

/-- A surviving coordinate subtraction is realized by an actual vector of
the same subcoalgebra, using its coproduct. -/
theorem leadingExponents_sub_single [CharZero k]
    (b : Basis ι k L) (m : MonomialOrder ι)
    {C : Submodule k (UniversalEnvelopingAlgebra k L)}
    (hC : HopfAmenability.IsSubcoalgebra C) {a : ι →₀ ℕ}
    (ha : a ∈ leadingExponents b m C) (i : ι) (hi : a i ≠ 0) :
    a - Finsupp.single i 1 ∈ leadingExponents b m C := by
  obtain ⟨x, hx, hne, hdeg⟩ := ha
  have hsymbol : pbwSymbol b x ≠ 0 := (pbwSymbol b).map_ne_zero_iff.mpr hne
  have hpos : m.degree (pbwSymbol b x) i ≠ 0 := by rwa [hdeg]
  obtain ⟨hdne, hddeg⟩ := m.pderiv_ne_zero_and_degree (pbwSymbol b x) hsymbol i hpos
  refine ⟨letterContraction b i x, ?_, ?_, ?_⟩
  · exact hC.rightContract_comul_mem (letterCoordinate b i) hx
  · intro hz
    apply hdne
    rw [← pbwSymbol_letterContraction, hz, map_zero]
  · rw [pbwSymbol_letterContraction, hddeg, hdeg]

/-- The leading-exponent set of any subcoalgebra is downward closed in the
coordinatewise order. This does not require finite Lie dimension. -/
theorem leadingExponents_isLowerSet [CharZero k]
    (b : Basis ι k L) (m : MonomialOrder ι)
    {C : Submodule k (UniversalEnvelopingAlgebra k L)}
    (hC : HopfAmenability.IsSubcoalgebra C) :
    IsLowerSet (leadingExponents b m C) := by
  apply Finsupp.isLowerSet_of_sub_single
  intro a ha i hi
  exact leadingExponents_sub_single b m hC ha i hi

end

end UniversalEnvelopingAlgebra
