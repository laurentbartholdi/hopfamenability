/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Main

/-!
# Axiom audit of the proved foundations

This audit does not certify the missing main endpoints. It certifies the
support lemmas currently exported by `NonamenableEngel.Main`.
-/

#print axioms GradedHilbert.componentMass_mono
#print axioms GradedHilbert.componentMass_sup_add_inf
#print axioms GradedHilbert.componentMass_pos
#print axioms GradedHilbert.componentMass_ne_top
#print axioms GradedHilbert.componentMass_of_le
#print axioms GradedHilbert.shifted_mass
#print axioms GradedHilbert.componentMass_map_add_ker
#print axioms GradedHilbert.componentMass_map_of_injective
#print axioms GradedHilbert.componentMass_map_shift_of_le
#print axioms ProductMeasureCorrelation.finite_antitone_monotone
#print axioms ProductMeasureCorrelation.summable_antitone_monotone
#print axioms ProductMeasureCorrelation.geometric_antitone_monotone
#print axioms ProductMeasureCorrelation.hasSum_weightedExponents
#print axioms UniversalEnvelopingAlgebra.exponentMonomialBasis
#print axioms UniversalEnvelopingAlgebra.exponentMonomial_mul_iota_sub_mem
#print axioms UniversalEnvelopingAlgebra.letterContraction_exponent
#print axioms UniversalEnvelopingAlgebra.pbwSymbol_letterContraction
#print axioms UniversalEnvelopingAlgebra.leadingExponents_isLowerSet
#print axioms HopfAmenability.IsSubcoalgebra.rightContract_comul_mem
#print axioms MonomialOrder.pderiv_ne_zero_and_degree
#print axioms Finsupp.isLowerSet_of_sub_single
#print axioms LieDerivation.iterate_lie_eq_zero
#print axioms LieDerivation.locallyNilpotent_of_generators
#print axioms FreeLieAlgebra.iterate_ad_of_ne_zero
#print axioms FreeLieAlgebra.not_injective_of_ad_locallyNilpotent
#print axioms HopfAmenability.NonamenableEngel.exists_exponentBudget
#print axioms HopfAmenability.NonamenableEngel.engelExponent_zero
#print axioms HopfAmenability.NonamenableEngel.engelExponent_one
#print axioms HopfAmenability.NonamenableEngel.engelExponent_two
#print axioms HopfAmenability.NonamenableEngel.card_stageMultiindex
#print axioms HopfAmenability.NonamenableEngel.finite_degree_budget
