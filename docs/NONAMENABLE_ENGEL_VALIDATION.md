# Nonamenable Engel formalization validation — 2026-11-14

**Status: complete main formalization.** The final checks below certify the
actual rational construction, all-field-extension Engel and no-free-pair
endpoints, ordinary expansion on arbitrary finite subspaces, and nonamenability.
Earlier sections retain the incremental validation history. The final section
contains the current complete validation evidence.

## Revisions and environment

- Starting HEAD: `e2d0d1c37b78196f5473e074625263c77107de37`.
- First foundation implementation commit: `9bf893e5d6a518e5829756d6b16171869a037ef1`.
- Branch: `palomar`.
- Lean toolchain: `leanprover/lean4:v4.34.0-rc2`.
- Mathlib revision: `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- The original report followed that implementation commit; the continuation
  below records the subsequent PBW-density and primitive-step work.

The workspace already contained numerous unrelated edits and untracked sources.
They were preserved and excluded from the implementation commit. Only the
`Amenability.NonamenableEngel` import was staged from the dirty root umbrella;
the other edits to that file remain unstaged. Thus the full-workspace build
below is evidence about the actual working tree, not an assertion that all
unrelated working-tree work is present in this commit.

## Baseline before edits

The following commands were run at the start:

```text
git rev-parse HEAD
lake build
lake env lean Amenability/AxiomAudit.lean
```

All exited zero. The build reported `Build completed successfully (8924 jobs)`.
It warned about the existing PSZ placeholder and four declarations in the
preliminary `Amenability/NonamenableEngel.lean`. The baseline project audit
identified the already authorized projectivity assumption and the PSZ-dependent
result. A successful baseline therefore did not certify the preliminary Engel
claims. Its named `ConstructedLie` was the free Lie algebra, rather than the
required quotient.

## Initial foundation checks

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.NonamenableEngel.Main Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/foundations-build.txt`; 2,158 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/full-build.txt`; 8,934 jobs |
| `lake env lean Amenability/NonamenableEngel/Main.lean` | 0 | `validation/nonamenable-engel/main.txt`; no output |
| `lake env lean Amenability/Tests/NonamenableEngelFoundations.lean` | 0 | `validation/nonamenable-engel/regressions.txt`; no output |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/axioms.txt`; all 31 closures retained |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/architecture.txt`; no output |
| `rg -n --glob '*.lean' '\bsorry\b|\badmit\b|^[[:space:]]*axiom[[:space:]]' Amenability` | 0 | `validation/nonamenable-engel/source-assumptions.txt`; exactly the two authorized historical sites |
| `git diff --cached --check` before implementation commit | 0 | no whitespace errors |

The dedicated axiom output for every checked declaration is exactly the allowed
set of foundation names:

```text
[propext, Classical.choice, Quot.sound]
```

In particular, none uses `sorryAx`, `takeuchiWigner_projective_left`, or the
designated PSZ result. The raw per-declaration output is committed, rather than
inferred from a source scan. The 13 new/replaced Lean sources also passed the
required-header and proof-shortcut scans; see `source-integrity.txt`.

The foundation examples cover the least exponent values 4, 9, 13; stars and
bars; the finite-subset numerical budget; empty and one-coordinate geometric
products; the degree-one mass factor; the arithmetic conversion from 7/4 to
3/2; generic exclusion of free pairs; exact PBW contraction including zero
multiplicity; and downward closure of leading exponents.

## Integration correction

The first full integration attempt failed because `TensorProduct.rightContract`
already existed in `FundamentalTheoremComodule.lean`. The actual failure output
is retained in `full-build-before-consolidation.txt`. Its definition and tensor
formula were consolidated in `TensorContraction.lean`, generalized to two
possibly different tensor factors. `FundamentalTheoremComodule.lean` now imports
the helper. Its existing associated-tensor theorem and all downstream sources
then rebuilt successfully. No existing Theorem A–J source was modified by this
work.

## Checks still unavailable

There is no final `NonamenableEngelConformance.lean`: no examples should assert
the missing construction or final endpoints. The generic foundation regression
file is deliberately named differently. In particular, the following remain
unavailable, rather than being replaced by assumed versions:

- the weighted PBW submodule/subcoalgebra density theorem;
- relation-kernel and graded-subcoalgebra expansion bounds;
- weighted primitive transfer and arbitrary graded-subspace expansion;
- the explicit rational coefficient presentation and scalar-extension identities;
- `constructed_expansion`, `constructed_ad_locallyNilpotent`,
  `constructed_no_free_pair`, and `constructed_not_amenable`.

The complete theorem and its final endpoint axiom audit are therefore not
claimed to pass.

## PBW density and primitive-step continuation

Starting HEAD for this continuation was
`1d42f2f4f70ebcb1aaa9eb1814d6acf6f31e253f`. The toolchain and Mathlib revision
are unchanged. Its implementation commit is
`23680e801211d55801e2c3c7d91676cd6eb16ad0`.
The full finite-rank density theorem is now proved as
`UniversalEnvelopingAlgebra.weighted_pbw_submodule_subcoalgebra_density`.
Its hypotheses are an actual right submodule, actual subcoalgebra,
positive PBW weights, and closure under the actual component projections.
The pivot-count, upper/lower-set, probability-correlation, and coordinate-layer
arguments are proved, rather than assumed. The rank-one ambient denominator
is finite and nonzero, including for an empty Lie basis.

The new `GradedHilbertShift` proves general homogeneous rank–nullity with
degree shift. `PrimitiveKernel` proves the subcoalgebra kernel step using a
vector-space quotient. `GradedHilbertIncrement` and `WeightedPrimitiveTransfer`
prove the exact increment, the test-subspace inequality, and one weighted
primitive comparison step. The complete maximizer/coarea transfer is still
missing; this is not yet Lemma 5.1 in full.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/density-build.txt`; 8,797 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/density-full-build.txt`; 8,945 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelFoundations.lean` | 0 | Includes the additional empty-basis regression; no output |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/density-axioms.txt`; all 66 closures retained |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/density-architecture.txt`; no output |

The new audit includes the full finite-rank density theorem, transported PBW
decomposition, mass of coordinate powers, shifted exact sequences, primitive
kernel, and weighted primitive comparison step. All 66 closures contain only
`propext`, `Classical.choice`, and `Quot.sound`. The eleven new source files
also passed the required-header and proof-shortcut scans; see
`density-source-integrity.txt` in the validation directory. The regression
file now also checks the pivot count for `span{1+X}`, arbitrary finite rank,
rank zero, coordinate-power normalization, and a general degree-one map with
its actual kernel.

The earlier list of unavailable checks should now be read with the full
PBW-density theorem removed. Relation-kernel/subcoalgebra expansion, full
weighted transfer, the presentation, and all final constructed endpoints
remain unavailable. Unrelated working-tree changes remain preserved and
excluded from this continuation's commit.

## Weighted maximizers and finite coarea continuation

Starting HEAD was `23680e801211d55801e2c3c7d91676cd6eb16ad0`; the implementation
commit is `73ee6f4d552467b9570d17b23b2c6ac6bc01c910`. Four further
structural modules now prove finite weighted profiles, the unique largest
weighted maximizer, semistability and parameter monotonicity, a constructed
finite crossing-free partition, exact coarea, and comparison on a common
partition. The existing unweighted density API is preserved. The new
real-valued masses are applied only to explicitly finite-dimensional spaces.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/coarea-build.txt`; 8,801 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/coarea-full-build.txt`; 8,949 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/coarea-axioms.txt`; all 83 closures retained |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/coarea-architecture.txt`; no output |

All 83 audited closures contain only the allowed standard foundations. The
foundation regression includes the exact finite coarea statement and the
endpoint example `E=top`: when the whole ambient space is admissible, it is
the largest maximizer at parameter one. The coarea proof therefore uses its
zero score at that endpoint, without asserting that its mass is zero.

This continuation does not yet telescope the primitive comparison or connect
the finite ambient gradings to the infinite-dimensional UEA. Those steps,
the presentation/truncation argument, and all final construction endpoints
remain outstanding.

## Full generic weighted transfer continuation

Starting HEAD was `73ee6f4d552467b9570d17b23b2c6ac6bc01c910`; the implementation
commit is `85968e0d1d5b31dce3703b10593b71a2d0f12e02`. The inherited
grading and bounded-maximizer interfaces now allow the surrounding graded
space to be infinite dimensional. The finite primitive comparison is
telescoped, the density-filtration inclusion is proved using the constructed
largest maximizer, and coarea proves
`weighted_graded_subspace_expansion_of_subcoalgebras`. This theorem assumes
expansion on actual finite homogeneous subcoalgebras in the source ambient
space. It proves the full transfer of that expansion; the manuscript's
presentation argument still has to discharge the subcoalgebra-expansion input.

`homogeneous_expansion_of_weighted` also proves the precise `7/4` to `3/2`
conversion on one homogeneous component. The foundation regressions state
both theorem types fully. They do not assert the missing constructed algebra.

The dedicated audit now contains 99 declarations, including all these new
interfaces and the generic transfer theorem. Its raw output is in
`validation/nonamenable-engel/transfer-axioms.txt`. All closures use only
`propext`, `Classical.choice`, and `Quot.sound`.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/transfer-build.txt`; 8,806 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/transfer-full-build.txt`; 8,954 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/transfer-axioms.txt`; all 99 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/transfer-architecture.txt`; no output |

## Ordinary presentations and first-letter relation inclusion

Starting HEAD was `85968e0d1d5b31dce3703b10593b71a2d0f12e02`.
`UniversalEnvelopingAlgebra.quotientEquiv` proves the ordinary UEA quotient
equivalence, and `ker_quotientMap` identifies the exact two-sided kernel.
`FreeLieAlgebra.presentationEquiv` specializes this to any set of free Lie
relators, using the existing Mathlib equivalence with the free associative
algebra. `FirstLetterRelationKernel` proves the original-algebra relation
inclusion and the finite-relator reduction. These are structural results;
intrinsic gradings, truncation, and the weighted kernel estimate remain open.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/presentation-build.txt`; 8,813 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/presentation-full-build.txt`; 8,960 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/presentation-axioms.txt`; all 114 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/presentation-architecture.txt`; no output |

All 114 closures use only standard foundations. Regressions include the
ordinary presentation type over four generators, first-letter reconstruction,
the relator product rule, and a relation computed in `H` before a map to `B`.
The final construction and manuscript-conformance endpoints are still absent.

## Intrinsic gradings and finite Lie truncations

Starting HEAD was `4ea3ca1fa48a9960c7e2f176c037c7a038d8aa15`.
Ten new structural modules construct actual free associative and free Lie
gradings, homogeneous generated ideals, quotient decompositions and algebra/
Lie gradings, finite Lie truncations with low-degree Lie injectivity, and
the ordinary UEA presentation grading. The first-letter operators lower
intrinsic degree by one. Degree-at-least-two relators preserve independent
degree-one generators. Homogeneous component bases assemble into a genuine
basis, and the proved PBW vector grading equals the actual UEA algebra
grading whenever the canonical basis letters have the stated degrees.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/grading-build.txt`; 8,823 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/grading-full-build.txt`; 8,970 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/grading-axioms.txt`; all 143 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/grading-architecture.txt`; no output |

All 143 closures contain only standard foundations. The ten new source
headers and a proof-shortcut scan passed. The added regression examples
check positivity, finite components and truncations, low-degree Lie
injectivity, generator independence under genuine degree hypotheses, the
first-letter shift, ordinary UEA grading, and the intrinsic/PBW equality.
Low-degree UEA injectivity, the weighted kernel estimate, the actual Engel
relators, and final manuscript endpoints remain open.

## Low-degree UEA injectivity and finite weighted relation bounds

Starting HEAD was `db872026cb7fd79d759144688433e4dcddcc05c3`.
`GradedEnvelopingTruncation` now proves the exact low-degree injectivity
statement for the ordinary UEA quotient map, using its proved two-sided
kernel and the actual high-degree associative ideal. `GradingPi` constructs
the componentwise decomposition on finite powers and identifies its mass.
`GradedRightModuleMass` proves the homogeneous finite right-generator mass
bound. `WeightedRelationBound` combines it with PBW density, and
`GradedFirstLetterRelations` applies the result to actual first-letter vectors
using a proved common finite relator set. `GradedMatrixExpansion` proves the
exact `7/4` conversion from the half-mass matrix-kernel bound.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/relation-build.txt`; 8,829 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/relation-full-build.txt`; 8,976 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/relation-axioms.txt`; all 154 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/relation-architecture.txt`; no output |

All 154 audited closures contain only standard foundations. Header and
proof-shortcut scans passed for the six new sources. Regression examples
state the UEA truncation injectivity, finite homogeneous right-module mass
bound, and four-generator matrix estimate in full. The actual original
kernel still needs to be mapped through finite truncation with preservation
of its mass and subcoalgebra containment; the actual coefficient relators,
coalgebra envelopes, and final manuscript endpoints remain absent.

## Actual Engel construction and all-field-extension endpoints

Starting HEAD was `03b216a0c0ab7c2232e07b7b4a69b012559cbe76`.
The construction is now an actual quotient, rather than a free-Lie stand-in.
`GradingBasisEnumeration` orders the homogeneous basis by degree;
`NonamenableEngel.FreeBasis` supplies the infinite rational free basis.
`Relators` defines coefficient elements by finite word expansion grouped by
parameter multiplicities, proves their intrinsic degrees and actual numerical
budget, and defines `ConstructedLie`. `Construction` proves positivity,
finite components, independent degree-one generation and the ordinary graded
UEA. `EngelCoefficients` proves specialization over commutative rings.
`ScalarExtension` proves the actual Engel and no-free-pair endpoints for an
arbitrary field extension, using a finite prefix of the base-changed basis
for each element and Lie-derivation local nilpotence on generators.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelConformance Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/engel-build.txt`; 8,836 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/engel-full-build.txt`; 8,982 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/engel-axioms.txt`; all 174 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/engel-architecture.txt`; no output |

All 174 closures, including both completed manuscript endpoints, contain
only `propext`, `Classical.choice`, and `Quot.sound`. Neither old project
assumption nor `sorryAx` occurs. Header and proof-shortcut scans passed for
the six new implementation modules and the new conformance module.
`NonamenableEngelConformance` checks the actual construction's generation,
positivity, finite components, ordinary UEA, and the exact all-field-extension
quantifiers `∀ a b, ∃ n`. Expansion and nonamenability remain open and are
not represented by theorem placeholders or extra hypotheses.

## Actual finite coalgebra envelopes and truncation gradings

Starting HEAD was `177d4c0838fb947a04dd9a1372ed7eaafda5f060`.
Finite degree cutoffs in the actual constructed UEA are now proved finite
homogeneous subcoalgebras, using the existing PBW coproduct word splitting
formula and the intrinsic homogeneous basis. Every finite subspace lies in
one such cutoff. Actual finite Lie truncations now carry their ordinary UEA
algebra gradings, with positive finite homogeneous bases and a proved equality
between the native and PBW gradings. The actual UEA truncation map preserves
degree and coproduct and is injective on the entire low-degree cutoff space.

The existing `pbwMapCoalgHom` declarations were moved unchanged from the
amenability-dependent `UniversalEnvelopingExtension` to the structural
`UniversalEnvelopingCoalgMap` module, with their names preserved. Both the
new structural source and the existing dependent source compiled.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelConformance Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/envelopes-build.txt`; 8,843 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/envelopes-full-build.txt`; 8,989 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/envelopes-axioms.txt`; all 188 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/envelopes-architecture.txt`; no output |

All 188 audited closures contain only standard foundations. Header and
proof-shortcut scans passed for the seven new sources. Actual conformance
examples check finite graded coalgebra envelopes, finite Lie truncation,
native ordinary UEA grading and its PBW equality, and injectivity below the
cutoff on a sum of homogeneous pieces. The original matrix-kernel bound,
its transfer and passage to arbitrary subspaces, and nonamenability remain
open.

## Complete main result: final validation

Starting HEAD for the final expansion work was
`0b4a7dccaf98ee209b8b950accd2ff2b1d422526`. The original relation kernel now
passes through the actual finite truncation with preserved mass. The finite
actual relator budget and PBW density prove the half-mass kernel bound.
Weighted primitive transfer is instantiated on the actual coalgebra envelopes.
The lowest-degree initial-piece argument then proves ordinary expansion on
arbitrary finite subspaces. Expansion contradicts the existing ordinary
Følner-subspace predicate, and the existing Lie generator test proves Lie
nonamenability. All five requested main properties are implemented.

| Exact command | Exit | Evidence |
| --- | --- | --- |
| `lake build Amenability.Tests.NonamenableEngelFoundations Amenability.Tests.NonamenableEngelConformance Amenability.Tests.NonamenableEngelAxiomAudit` | 0 | `validation/nonamenable-engel/final-build.txt`; 8,909 jobs |
| `lake build` | 0 | `validation/nonamenable-engel/final-full-build.txt`; 8,999 jobs |
| `lake env lean Amenability/Tests/NonamenableEngelAxiomAudit.lean` | 0 | `validation/nonamenable-engel/final-axioms.txt`; all 207 closures |
| `bash scripts/check_architecture.sh` | 0 | `validation/nonamenable-engel/final-architecture.txt`; no output |
| Header, proof-shortcut and global-umbrella import checks on all new Lean sources | 0 | `validation/nonamenable-engel/final-source-integrity.txt`; all 79 sources |
| `rg -n '\b(sorry|admit)\b|^[[:space:]]*axiom\b' Amenability --glob '*.lean'` | 0 | `validation/nonamenable-engel/final-source-assumptions.txt`; exactly the two authorized historical sites |
| `git diff --check` | 0 | no whitespace errors |

The transitive closures of `constructed_ad_locallyNilpotent`,
`constructed_no_free_pair`, `constructed_expansion`,
`constructed_uea_not_algebraicallyAmenable`, and `constructed_not_amenable`
contain only `propext`, `Classical.choice`, and `Quot.sound`. Neither
`sorryAx` nor either old project-local assumption is present. All 207 audited
declarations satisfy the same restriction.

Conformance checks state the exact arbitrary-field-extension quantifiers,
the ordinary UEA type, positive finite components and independent generation,
and the exact expansion statement with the canonical generator span and
arbitrary finite-dimensional `W`. A line spanned by `1+x₀` is also checked.
Both ordinary and Lie nonamenability use the existing project predicates.
The toolchain, Mathlib manifest and existing Theorems A--J were preserved;
unrelated working-tree changes remain unstaged.

## Readable main-theorem entry point — 2026-11-15

`Amenability/NonamenableEngel/Theorem.lean` now displays the concrete quotient
as `L` and contains a combined `main_theorem`: independent four-generator
generation, the Engel property on `L` itself, and Lie nonamenability.
`scalar_extension_theorem` combines the arbitrary-field-extension Engel and
no-free-pair results. The existing umbrella exports this file.

`lake build Amenability.NonamenableEngel.Main Amenability.Tests.NonamenableEngelConformance Amenability.Tests.NonamenableEngelAxiomAudit`
passed (8,909 jobs); see `validation/nonamenable-engel/entry-point-build.txt`.
The direct audit output is retained in `entry-point-axioms.txt`: all 209
closures, including both new theorems, use only `propext`, `Classical.choice`
and `Quot.sound`. The architecture and whitespace checks also passed.
