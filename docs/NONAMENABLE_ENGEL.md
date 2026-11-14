# Nonamenable Engel formalization: incomplete

Theorem 1.1 of `nonamenable-lie-algebra-en.pdf` is **not yet formalized**.
The current implementation contains proved foundations; it does not define
the manuscript's rational quotient `ConstructedLie`, and it does not claim
its scalar-extension Engel property, expansion, or nonamenability.

The starting checkout was branch `palomar` at
`e2d0d1c37b78196f5473e074625263c77107de37`, with substantial unrelated
working-tree changes. Those changes have been preserved. In particular, this
is not the `93f63c...` baseline described in the supplied instructions.
The toolchain and Mathlib manifest have not been changed.

## Audit of the preliminary implementation

The earlier untracked `Amenability/NonamenableEngel.lean` identified
`ConstructedLie` with the rank-four free Lie algebra and contained four
unproved main declarations. The free Lie algebra cannot satisfy the requested
Engel property. That implementation has been replaced with a compatibility
import of `Amenability.NonamenableEngel.Main`. The new umbrella exports only
the proved support below. None of the missing final results is encoded as an
axiom, field, instance, definition, or hypothesis of a named final endpoint.

## Proved declarations and manuscript correspondence

| Source step | Lean module and declarations | Scope |
| --- | --- | --- |
| Section 3, weighted dimension | `GradedHilbertMass`: `piece`, `componentMass`, `componentMass_pos`, `componentMass_mono`, `componentMass_sup_add_inf`, `componentMass_ne_top`, `componentMass_of_le` | Actual component intersections in a decomposed vector space; positivity and modularity require homogeneous subspaces. Values are extended nonnegative reals. Finiteness is proved for finite-dimensional test spaces. |
| Section 3, exact sequences | `GradedHilbertMass`: `PreservesComponents`, `map_isHomogeneous`, `inf_ker_isHomogeneous`, `componentMass_map_add_ker`, `componentMass_map_of_injective` | Degree-zero maps; kernel and image component maps are constructed. The identity uses addition, so it also makes sense for infinite mass. |
| Degree shift | `GradedHilbertMass`: `shifted_mass`, `componentMass_map_shift_of_le` | Shifted series, and actual injective maps between single homogeneous spaces. General shifted rank–nullity still needs assembling. |
| Lemma 3.1, multiplicity vectors | `PBWLeadingExponents`: `pbwWordEquivExponent`, `exponentMonomialBasis`, `exponentLength_word`, `exponentWeight_word` | Reindexing of the existing proved PBW basis. PBW length and intrinsic weight remain distinct. |
| Lemma 3.1, right multiplication | `PBWLeadingExponents.exponentMonomial_mul_iota_sub_mem` | Right multiplication by a basis generator has the expected monomial with coefficient one, modulo shorter PBW length. Full upward closure of leading sets is not yet proved. |
| Lemma 3.1, order under subtraction | `PBWLeadingExponents.monomialOrder_sub_single_lt` | Both exponents must survive coordinate subtraction. |
| Lemma 3.1, exact contraction | `PBWCoalgebraContraction`: `letterCoordinate`, `letterContraction`, `letterContraction_exponent` | Actual UEA coproduct and PBW coordinates; the formula is `α i • b^(α-single i 1)`, including `α i = 0`. No algebra-derivation claim is made. |
| Lemma 3.1, preservation of subcoalgebras | `HopfAmenability.IsSubcoalgebra.rightContract_comul_mem` | Tensor contraction commutes with the inclusion of the tensor square. |
| Lemma 3.1, downward closure | `PolynomialLeadingDerivative.pderiv_ne_zero_and_degree` (in namespace `MonomialOrder`), `PBWInitialSubcoalgebra.pbwSymbol_letterContraction`, `leadingExponents_isLowerSet` | Characteristic-zero leading coefficients survive. `pbwSymbol` is a linear equivalence, not an algebra map. Leading sets here use all nonzero vectors; the homogeneous-witness version still needs identifying. |
| Lemma 3.1, correlation | `ProductMeasureCorrelation`: `finite_antitone_monotone`, `summable_antitone_monotone`, `geometric_antitone_monotone` | Complete opposite-monotonicity correlation proof for product geometric weights. It specializes Mathlib's four-functions theorem and passes through finite sublattices with explicit summability. |
| Section 3, exponent partition function | `ProductMeasureCorrelation.hasSum_weightedExponents` | Convergent weighted exponent sum, including the empty alphabet. Its identification with the Hilbert mass of the genuinely graded UEA is still missing. |
| Section 2, Engel exponents | `NonamenableEngel.RelatorBudget`: `exists_exponentBudget`, `engelExponent`, `engelExponent_spec`, `engelExponent_min` | Least exponents, using stages numbered from zero. Values at stages zero, one, two are proved to be 4, 9, 13. |
| Section 2, coefficient count | `card_stageMultiindex`, `card_stageLabel` | Actual weak-composition label types, with stars-and-bars equivalences. Coefficient Lie elements have not yet been defined. |
| Section 2, finite relator budget | `finite_degree_budget` | Every finite set of labels has total weight at most 1/2, provided the coefficient-degree lower bound is supplied. That degree bound must still be proved for actual relators. |
| Section 2, extending Engel identities from generators | `LieDerivationLocalNilpotence`: `iterate_lie_eq_zero`, `locallyNilpotentSubalgebra`, `locallyNilpotent_of_generators` | Proved for arbitrary Lie derivations over commutative rings. The sum exponent is sufficient; no uniform nilpotence assumption is imposed on all vectors. |
| Section 2, excluding free pairs | `FreeLieEngel`: `iterate_ad_of_ne_zero`, `not_injective_of_ad_locallyNilpotent` | A generic theorem over every field. Nonvanishing uses the matrix representation `[E₀₀,E₀₁]=E₀₁`, rather than a free-associative coefficient calculation. It has not yet been instantiated on the manuscript construction. |

The generic modules import structural support and Mathlib only. They do not
import the global `Amenability` module or use the old projectivity/PSZ inputs.

## Remaining proof obligations

1. Construct the genuine positive free Lie/UEA gradings and homogeneous
   quotient gradings, with finite components and surviving independent
   degree-one generators.
2. Prove the pivot-count equality degree by degree, identify homogeneous
   leading sets, and prove their upward closure for actual right modules
   over the opposite enveloping algebra.
3. Identify the PBW exponent partition function with `h(B)`, finish the
   rank-one inequality, and then prove the rank-`k` submodule/subcoalgebra
   density inequality with denominator `h(B)`.
4. Prove the ordinary enveloping presentation equivalence, finite Lie
   truncation and injectivity in low degrees, first-letter operators, and
   the relation-kernel bound.
5. Develop the weighted maximizer/coarea construction and primitive transfer,
   including both degree-one shift factors. Neither Lemma 4.1 nor Lemma 5.1
   is yet proved.
6. Define the formal-coefficient Engel relators and their actual Lie quotient;
   prove homogeneity, the coefficient-degree lower bounds, generation, and
   all-field-extension specialization identities.
7. Prove homogeneous expansion and pass to arbitrary nonhomogeneous finite
   subspaces through dimension-preserving initial spaces. Then deduce the
   two nonamenability conclusions using the existing predicates.
8. Add actual manuscript-conformance examples for the completed construction
   and audit all final endpoints. The existing foundation regression tests
   are not a substitute for these examples.

The next central step is the pivot-count theorem and the remaining upward
closure statement, followed by the full density estimate. No final theorem
should be added by assuming one of these missing bridges.

## Validation

`Amenability/Tests/NonamenableEngelFoundations.lean` contains fully stated
foundation examples. `Amenability/Tests/NonamenableEngelAxiomAudit.lean`
prints the transitive axiom closures of the proved support. See
`docs/NONAMENABLE_ENGEL_VALIDATION.md` for commands, results, and retained logs.
