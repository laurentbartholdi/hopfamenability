# Nonamenable Engel formalization: complete

Theorem 1.1 of `nonamenable-lie-algebra-en.pdf` is formalized.
The fixed rational quotient `ConstructedLie` is defined by the actual formal
coefficient relators. It has a positive locally finite grading and four
independent generating elements in degree one. Its ordinary universal
enveloping algebra satisfies the exact `3/2` expansion inequality on every
finite-dimensional subspace, including nonhomogeneous subspaces. The Engel
property and exclusion of free pairs hold after every field extension.
Both ordinary UEA and Lie nonamenability use the project's existing predicates.
All audited dependency closures use only standard Lean foundations.

## Start here

Open [Amenability/NonamenableEngel/Theorem.lean](../Amenability/NonamenableEngel/Theorem.lean).
It displays the construction `L := FreeLieAlgebra ℚ (Fin 4) ⧸ engelIdeal`
and contains `HopfAmenability.NonamenableEngel.main_theorem`, which states
together that the four generators are independent and generate `L`, that
`L` is Engel, and that `L` is nonamenable. `scalar_extension_theorem` gives
the Engel and no-free-pair statements after any field extension.

Import it directly with `import Amenability.NonamenableEngel.Theorem`.
`Main.lean` remains the broader umbrella and also exports these declarations.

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
import of `Amenability.NonamenableEngel.Main`. The new umbrella exports the
genuine quotient, completed endpoints, and proved support below. Every main endpoint is a proved theorem about the actual quotient. No main
property is assumed in an axiom, field, instance, or hypothesis.

## Proved declarations and manuscript correspondence

| Source step | Lean module and declarations | Scope |
| --- | --- | --- |
| Section 3, weighted dimension | `GradedHilbertMass`: `piece`, `componentMass`, `componentMass_pos`, `componentMass_mono`, `componentMass_sup_add_inf`, `componentMass_ne_top`, `componentMass_of_le` | Actual component intersections in a decomposed vector space; positivity and modularity require homogeneous subspaces. Values are extended nonnegative reals. Finiteness is proved for finite-dimensional test spaces. |
| Section 3, exact sequences | `GradedHilbertMass`: `PreservesComponents`, `map_isHomogeneous`, `inf_ker_isHomogeneous`, `componentMass_map_add_ker`, `componentMass_map_of_injective` | Degree-zero maps; kernel and image component maps are constructed. The identity uses addition, so it also makes sense for infinite mass. |
| Degree shift | `GradedHilbertShift`: `RaisesDegree`, `componentMass_map_shift_add_ker`, `componentMass_map_shift`, `componentMass_map_shift_of_injective` | General shifted rank–nullity on actual homogeneous subspaces. The subtraction formula requires finite source mass; the additive formula also covers infinite mass. |
| Lemma 3.1, multiplicity vectors | `PBWLeadingExponents`: `pbwWordEquivExponent`, `exponentMonomialBasis`, `exponentLength_word`, `exponentWeight_word` | Reindexing of the existing proved PBW basis. PBW length and intrinsic weight remain distinct. |
| Lemma 3.1, right multiplication | `PBWInitialRightIdeal`: `pbwSymbol_mul_iota_degree`, `leadingExponents_rightModule_isUpperSet` | Upward closure for actual right ideals, represented by modules over the opposite UEA. Corrections have shorter PBW length. |
| Lemma 3.1, order under subtraction | `PBWLeadingExponents.monomialOrder_sub_single_lt` | Both exponents must survive coordinate subtraction. |
| Lemma 3.1, exact contraction | `PBWCoalgebraContraction`: `letterCoordinate`, `letterContraction`, `letterContraction_exponent` | Actual UEA coproduct and PBW coordinates; the formula is `α i • b^(α-single i 1)`, including `α i = 0`. No algebra-derivation claim is made. |
| Lemma 3.1, preservation of subcoalgebras | `HopfAmenability.IsSubcoalgebra.rightContract_comul_mem` | Tensor contraction commutes with the inclusion of the tensor square. |
| Lemma 3.1, downward closure | `PolynomialLeadingDerivative.pderiv_ne_zero_and_degree` (in namespace `MonomialOrder`), `PBWInitialSubcoalgebra.pbwSymbol_letterContraction`, `leadingExponents_isLowerSet` | Characteristic-zero leading coefficients survive. `pbwSymbol` is a linear equivalence. For component-closed spaces, the weighted component containing a leading monomial provides a homogeneous witness (`component_ne_zero_and_degree`). |
| Lemma 3.1, correlation | `ProductMeasureCorrelation`: `finite_antitone_monotone`, `summable_antitone_monotone`, `geometric_antitone_monotone` | Complete opposite-monotonicity correlation proof for product geometric weights. It specializes Mathlib's four-functions theorem and passes through finite sublattices with explicit summability. |
| Lemma 3.1, pivots and Hilbert mass | `PolynomialInitialDimension.finite_initialExponents_and_ncard`, `WeightedPolynomialInitial.ncard_initialExponents_weight`, `componentMass_eq_tsum_initial` | Actual leading pivots are counted, degree by degree. The line spanned by `1+X` has one pivot, not two. |
| Lemma 3.1, partition function | `PBWSubcoalgebraDensity`: `pbwDecomposition`, `pbwHilbertMass_top_eq_product`, `pbwHilbertMass_top_ne_zero_ne_top` | An actual PBW vector-space decomposition, finite positive partition function, and the empty-basis case. Identification with the intrinsic grading is proved and instantiated on the actual finite Lie truncations. |
| Lemma 3.1, full estimate | `weighted_pbw_rightIdeal_subcoalgebra_density`, `weighted_pbw_submodule_subcoalgebra_density` | The complete estimate for arbitrary finite-rank right submodules and component-closed subcoalgebras. The denominator is `h(B)`. All pivot, closure, correlation, and coordinate-layer bounds are discharged. |
| Finite coordinate powers | `GradedVectorMass`: `mass_power`, `mass_split`, `density_of_rank_one` | Componentwise powers have mass `r*h(C)`. Exact coordinate-layer additivity and inclusions for intersection layers give the rank induction, including rank zero. |
| Section 5, primitive kernel | `PrimitiveKernel.primitiveKernel_isSubcoalgebra`, `WeightedPrimitiveTransfer.primitiveKernel_isHomogeneous` | The actual kernel in `C` of multiplication followed by a vector-space quotient is a homogeneous subcoalgebra. No quotient-coalgebra instance is used. |
| Section 5, weighted increments | `GradedHilbertIncrement.realMass_sup_image_sub`, `realMass_sup_image_sub_ge`, `WeightedPrimitiveTransfer.weighted_primitive_transfer_step` | Exact full-space increment and test-space inequality, both with factor `1/2`, imply a single primitive comparison step under genuine semistability. |
| Section 5, largest weighted maximizers | `GradedHilbertFiniteProfiles.finite_realMass_values`, `WeightedDensity.exists_largestWeightedMaximizer`, `weightedDensitySubspace_antitone`, `IsWeightedMaximizer.semistable` | Finite degree vectors, modularity, sum closure, and maximal ordinary dimension construct the unique largest maximizer in a finite graded ambient space. Proper homogeneous inclusions strictly increase Hilbert mass. |
| Section 5, finite coarea | `FiniteAffineCoarea.exists_partition`, `WeightedDensityCoarea.exists_weighted_coarea`, `weighted_mass_comparison_of_density` | Constructed crossing-free partitions and midpoint selections prove exact finite sums, including a common partition for two families. Score at parameter one is zero without assuming its largest maximizer is zero. |
| Section 5, finite ambient spaces | `GradingSubspace.subspaceDecomposition`, `componentMass_subspace_map`, `BoundedWeightedDensity.boundedDensitySubspace_spec`, `boundedDensitySubspace_largest`, `bounded_density_mass_comparison` | Homogeneous finite subspaces inherit actual decompositions. Their largest maximizers and coarea are interpreted in the surrounding infinite-dimensional graded space, with no assumption on its total Hilbert mass. |
| Section 5, full generic transfer | `PrimitiveTransferFiltration.weighted_primitive_comparison`, `WeightedPrimitiveExpansion.primitiveHull_boundedDensity_le`, `weighted_graded_subspace_expansion_of_subcoalgebras` | The finite primitive sequence, pointwise inclusion of actual density maximizers, and finite coarea prove the generic transfer theorem. Its input is expansion on actual homogeneous subcoalgebras in the chosen finite ambient coalgebra; that input is discharged by `subcoalgebra_hull_expansion` on the actual quotient. |
| Section 6, homogeneous ordinary dimensions | `GradedExpansion.homogeneous_expansion_of_weighted` | The exact degree shift and direct sum `E + XE` turn weighted expansion by `7/4` into `3*dim E ≤ 2*dim(XE)`, for `E` contained in one homogeneous component. The lowest-degree initial-piece argument then passes this bound to arbitrary finite subspaces. |
| Section 4, ordinary enveloping presentation | `UniversalEnvelopingPresentation.quotientEquiv`, `ker_quotientMap`, `envelopingIdeal_lieSpan`; `FreeLieEnvelopingPresentation.presentationEquiv` | The ordinary UEA of a free Lie algebra modulo its generated Lie ideal is algebra-isomorphic to the free associative algebra modulo the two-sided ideal generated by the same Lie polynomials. The exact kernel is proved. |
| Section 4, first-letter operators | `FreeAlgebraFirstLetter.firstLetter`, `firstLetter_mul`, `firstLetter_reconstruct`, `firstLetter_mul_relator_mul` | Actual existing free-word basis; reconstruction keeps the constant term, and the product rule has the constant-term correction. |
| Section 4, relation inclusion and finite relators | `FirstLetterRelationKernel.relationVector_mem_derivativeRightModule`, `exists_finite_derivativeRightModule_for_subspace` | A relation is computed in the original presented algebra before mapping to a further quotient. Its image belongs to the genuine right module over the opposite algebra. A finite-dimensional relation space uses a common finite relator set. The weighted estimate is assembled in `NonamenableEngel.SubcoalgebraExpansion`. |
| Intrinsic free gradings | `FreeAlgebraGrading.wordGradedAlgebra`, `firstLetter_map_wordGrading`; `FreeLieGrading.wordGradedLieAlgebra`, `wordGrading_zero`, `finiteDimensional_wordGrading` | Actual word-length grading, first-letter degree lowering, and a positive free Lie grading obtained through the proved PBW injection. Components are finite for finite alphabets. |
| Homogeneous presentations | `HomogeneousGeneration`, `GradingQuotient`, `FreeLieQuotientGrading`, `PresentedEnvelopingGrading` | Homogeneous Lie subalgebra, Lie ideal and two-sided ideal generation; actual quotient decompositions and Lie/algebra gradings. The ordinary UEA grading is transported through its presentation equivalence, and its canonical Lie map preserves degree. Relators of degree at least two preserve independent degree-one generators. |
| Finite Lie truncations | `GradedTruncation.finiteDimensional_quotient_of_degreeGE_le`, `GradedLieQuotient.finiteDimensional_truncation`, `truncation_injOn_piece` | High-degree pieces form an actual Lie ideal. Its quotient is finite dimensional and the quotient map is injective on each component below the cutoff. Low-degree UEA injectivity is a separate result below. |
| Homogeneous bases and PBW degree identification | `GradingBasis.homogeneousBasis`, `homogeneousBasis_degree_pos`; `PBWIntrinsicGrading.pbwHomogeneousSubmodule_eq_intrinsic` | An actual basis assembled from finite component bases. Any genuine UEA algebra grading in which the basis letters have weights `d` equals the proved PBW vector grading. This separates intrinsic degree from PBW length. |
| Low-degree UEA truncation | `GradedEnvelopingTruncation.truncationMap_injOn_piece` | The exact ordinary UEA quotient kernel is contained in the high-degree two-sided ideal. The induced UEA map is therefore injective below the Lie cutoff. This is proved separately from Lie component injectivity. |
| Weighted finite relation bound | `GradingPi.mass_eq_componentMass`, `GradedRightModuleMass.finite_rightSpan_mass_le`, `WeightedRelationBound.finite_relation_mass_le` | Actual componentwise direct-sum grading on finite powers, compatible Hilbert mass, and a proved finite homogeneous right-module generation bound. The PBW density estimate gives the finite relation-space bound with its precise degree budget. |
| First-letter weights and matrix expansion | `GradedFirstLetterRelations.exists_finite_derivative_mass_bound`, `GradedMatrixExpansion.four_generator_expansion_of_kernel_bound` | The finite relator reduction now applies to actual first-letter vectors, using the degree-lowering theorem. Shifted rank--nullity on the four-coordinate matrix converts a kernel bound of `h(C)/2` into the exact `7h(C)/4` expansion. The original kernel is mapped through the actual finite truncation with preservation of mass in `RelationKernel`, and the half-mass bound is proved in `SubcoalgebraExpansion`. |
| Section 2, Engel exponents | `NonamenableEngel.RelatorBudget`: `exists_exponentBudget`, `engelExponent`, `engelExponent_spec`, `engelExponent_min` | Least exponents, using stages numbered from zero. Values at stages zero, one, two are proved to be 4, 9, 13. |
| Section 2, coefficient count | `card_stageMultiindex`, `card_stageLabel` | Actual weak-composition label types, with stars-and-bars equivalences. The corresponding actual coefficient Lie elements are now defined in `Relators`. |
| Section 2, finite relator budget | `finite_degree_budget`, `Relators.actual_finite_degree_budget` | Every finite set of labels has total weight at most 1/2. The actual coefficient-degree lower bound is proved and discharges the numerical theorem's hypothesis. |
| Section 2, extending Engel identities from generators | `LieDerivationLocalNilpotence`: `iterate_lie_eq_zero`, `locallyNilpotentSubalgebra`, `locallyNilpotent_of_generators` | Proved for arbitrary Lie derivations over commutative rings. The sum exponent is sufficient; no uniform nilpotence assumption is imposed on all vectors. |
| Section 2, excluding free pairs | `FreeLieEngel`: `iterate_ad_of_ne_zero`, `not_injective_of_ad_locallyNilpotent` | A generic theorem over every field. Nonvanishing uses the matrix representation `[E₀₀,E₀₁]=E₀₁`. It is instantiated by `ScalarExtension.constructed_no_free_pair` on the actual construction. |
| Section 2, ordered homogeneous basis | `GradingBasisEnumeration.naturalHomogeneousBasis`, `FreeBasis.freeBasis`, `freeBasisDegree_monotone` | A genuine basis indexed by natural numbers in nondecreasing intrinsic degree. Free iterated adjoints prove that every positive degree is nonzero, making the basis index infinite. |
| Section 2, actual presentation | `NonamenableEngel.Relators`: `engelRelator`, `engelRelator_mem`, `relatorDegree_lower_bound`, `ConstructedLie`, `generator_linearIndependent`; `Construction`: `constructedGradedLieAlgebra`, `generator_lieSpan`, `envelopingGradedAlgebra` | Coefficients are finite sums of ordered iterated brackets grouped by parameter multiplicity. They generate the actual Lie ideal. The resulting fixed rational quotient has positive finite-dimensional homogeneous pieces, four independent generating elements in degree one, and the ordinary UEA with an actual algebra grading. |
| Section 2, arbitrary field extensions | `EngelCoefficients.iterate_ad_sum_eq_coefficients`; `NonamenableEngel.ScalarExtension`: `scalar_exists_stage`, `stage_ad_kills_generators`, `constructed_ad_locallyNilpotent`, `constructed_no_free_pair` | The finite word expansion specializes over any commutative ring. Every element of `K ⊗[ℚ] ConstructedLie` lies in a finite basis stage; its adjoint kills the four generators at that stage and is locally nilpotent on every vector by Lie-derivation propagation. `K` is an arbitrary field extension, with no dimension or cardinality restriction. |
| Section 5, actual graded coalgebra envelopes | `GradingFiniteEnvelope.degreeLE_eq_span_basis`; `GradedEnvelopingEnvelope.orderedMonomialWeightFiltration_isSubcoalgebra`; `NonamenableEngel.EnvelopingEnvelopes.exists_finite_graded_subcoalgebra_envelope` | Splitting a PBW word never increases either factor's intrinsic degree. Degree cutoffs in the actual constructed UEA are finite homogeneous subcoalgebras and contain every given finite-dimensional subspace. |
| Section 4, actual finite truncation | `GeneratedEnvelopingGrading`; `NonamenableEngel.Truncation`: `finiteDimensional_truncatedLie`, `truncatedBasisDegree_pos`, `truncated_pbwGrading_eq`, `envelopingTruncationMap_preservesComponents`, `envelopingTruncationCoalgHom`, `envelopingTruncationMap_injOn_degreeLE` | The actual finite Lie quotient has a positive finite homogeneous basis and an ordinary UEA algebra grading identified with its PBW grading. The actual UEA quotient map preserves components and coproduct and is injective on the entire degree-at-most-`m` subspace below the cutoff. |

| Section 4, actual half-mass kernel bound | `NonamenableEngel.RelationKernel`, `SubcoalgebraExpansion.relationKernel_mass_le_half` | The kernel is computed before the further quotient. Its image lies in the derivative right module and the truncated subcoalgebra power. Low-degree injectivity preserves both test masses; the finite actual relator budget and PBW density prove `h(Z) ≤ h(C)/2`. |
| Section 5, actual weighted transfer | `NonamenableEngel.HomogeneousExpansion.constructed_weighted_expansion`, `constructed_single_degree_expansion` | The proved finite coalgebra envelopes and primitive generator list instantiate weighted transfer with all structural inputs discharged. |
| Section 6, arbitrary finite subspaces | `GradedLowestInitial.sum_finrank_lowestInitialPiece`, `GradedInitialExpansion.expansion_of_single_degree_expansion`, `NonamenableEngel.Expansion.constructed_expansion` | Lowest-degree initial pieces identify with successive quotients of the separated descending degree-tail filtration. Finite telescoping preserves dimension. Degree-one multiplication sends an initial piece into the next initial piece of the product space, so summing the single-degree bounds gives `3*dim W ≤ 2*dim(XW)` without homogeneity assumptions. |
| Theorem 1.1, nonamenability | `NonamenableEngel.Nonamenability.constructed_uea_not_algebraicallyAmenable`, `constructed_not_algebraicallyAmenable`, `constructed_not_amenable` | Expansion contradicts the existing ordinary Følner-subspace predicate at `ε=1/4`. The existing Lie generator test gives nonamenability in `IsAmenableLieAlgebra`. |

The generic modules import structural support and Mathlib only. They do not
import the global `Amenability` module or use the old projectivity/PSZ inputs.

## Public endpoints

All declarations below are in `HopfAmenability.NonamenableEngel` and are
exported by `Amenability.NonamenableEngel.Main`:

- `ConstructedLie`, `generator`, `constructedGrading`, and `ConstructedEnveloping`.
- `L` and `main_theorem`: the readable construction and combined main statement
  in `Theorem.lean`; `scalar_extension_theorem` combines the extension results.
- `generator_linearIndependent`, `generator_lieSpan`, `constructedGrading_zero`,
  and `finiteDimensional_constructedGrading`.
- `constructed_ad_locallyNilpotent K a b` and `constructed_no_free_pair K f`
  for arbitrary `[Field K] [Algebra ℚ K]`.
- `generatorSpace`: exactly the rational span of the four canonical UEA images.
- `constructed_expansion W`: the exact ordinary inequality using `actionSubspace`
  and `sfinrank`, for arbitrary finite-dimensional `W`.
- `constructed_uea_not_algebraicallyAmenable` in `HasActionFolnerSubspaces`,
  `constructed_not_algebraicallyAmenable` in `IsAlgebraicallyAmenableLieAlgebra`,
  and `constructed_not_amenable` in `IsAmenableLieAlgebra`.

The initial-space argument uses the lowest intrinsic degree rather than the
manuscript's highest-degree variant. This is valid because multiplication by
a homogeneous generator shifts every component by exactly one; cancellation
can only make the resulting lowest component zero, which still gives the
required initial-piece inclusion. The dimension-preservation and finite-sum
inequalities are proved explicitly. No finiteness assumption is made on the
total Hilbert mass of the constructed UEA.

There are no outstanding obligations for the requested main result.

## Validation

`Amenability/Tests/NonamenableEngelConformance.lean` checks all main statement
types, including arbitrary field extensions and arbitrary test subspaces.
`Amenability/Tests/NonamenableEngelFoundations.lean` contains fully stated
foundation examples. `Amenability/Tests/NonamenableEngelAxiomAudit.lean`
prints the transitive axiom closures of the proved support. See
`docs/NONAMENABLE_ENGEL_VALIDATION.md` for commands, results, and retained logs.
