/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Main

/-!
# Regression checks for the proved Engel foundations

These examples test the support lemmas. They are not manuscript conformance
checks: the constructed Lie algebra and its main endpoints are still missing.
-/

open scoped ENNReal

namespace HopfAmenability.NonamenableEngel.Tests

example : engelExponent 0 = 4 := engelExponent_zero
example : engelExponent 1 = 9 := engelExponent_one
example : engelExponent 2 = 13 := engelExponent_two

example (n : ℕ) :
    Fintype.card (StageMultiindex n) = (engelExponent n + n).choose n :=
  card_stageMultiindex n

example (d : RelatorLabel → ℕ) (hd : ∀ r, 1 + engelExponent r.1 ≤ d r)
    (s : Finset RelatorLabel) : ∑ r ∈ s, (1 / 2 : ℝ) ^ (d r - 1) ≤ 1 / 2 :=
  finite_degree_budget d hd s

example : HasSum (fun _ : Fin 0 → ℕ => (1 : ℝ)) 1 := by
  exact hasSum_unique _

example : HasSum (fun a : Fin 1 → ℕ => (1 / 2 : ℝ) ^ (∑ i, a i)) 2 := by
  simpa only [one_mul, Fin.prod_univ_one, pow_one,
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
    ProductMeasureCorrelation.hasSum_weightedExponents
    (fun _ : Fin 1 => 1) (by simp)

example (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * a n) =
      (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * a n := by
  simpa only [pow_one] using GradedHilbert.shifted_mass a 1

example {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
    (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
    (S : Submodule k V) (m : ℕ) (f : V →ₗ[k] W) (hf : Function.Injective f)
    (hS : S ≤ G m) (him : S.map f ≤ H (m + 1)) :
    GradedHilbert.componentMass H (S.map f) =
      (2 : ℝ≥0∞)⁻¹ * GradedHilbert.componentMass G S := by
  simpa only [pow_one] using GradedHilbert.componentMass_map_shift_of_le G H f hf hS him

example : (2 : ℚ) * (7 / 4 - 1) = 3 / 2 := by norm_num

example {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (hL : ∀ a b : L, ∃ n : ℕ, ((fun z => ⁅a, z⁆)^[n]) b = 0)
    (f : FreeLieAlgebra k (Fin 2) →ₗ⁅k⁆ L) : ¬ Function.Injective f :=
  FreeLieAlgebra.not_injective_of_ad_locallyNilpotent k hL f

example {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
    (b : Module.Basis ι k L) (i : ι) (a : ι →₀ ℕ) :
    UniversalEnvelopingAlgebra.letterContraction b i
        (UniversalEnvelopingAlgebra.exponentMonomialBasis b a) =
      a i • UniversalEnvelopingAlgebra.exponentMonomialBasis b (a - Finsupp.single i 1) :=
  UniversalEnvelopingAlgebra.letterContraction_exponent b i a

example {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (m : MonomialOrder ι)
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : IsSubcoalgebra C) :
    IsLowerSet (UniversalEnvelopingAlgebra.leadingExponents b m C) :=
  UniversalEnvelopingAlgebra.leadingExponents_isLowerSet b m hC

example {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
    (b : Module.Basis ι k L) (i : ι) :
    UniversalEnvelopingAlgebra.letterContraction b i
      (UniversalEnvelopingAlgebra.exponentMonomialBasis b 0) = 0 := by
  simp only [UniversalEnvelopingAlgebra.letterContraction_exponent,
    Finsupp.coe_zero, Pi.zero_apply, zero_nsmul]

end HopfAmenability.NonamenableEngel.Tests
