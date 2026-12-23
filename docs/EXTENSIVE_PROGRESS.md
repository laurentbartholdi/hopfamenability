# Extensive-amenability implementation status

Task specification: [CODEX_EXTENSIVE_AMENABILITY.md](CODEX_EXTENSIVE_AMENABILITY.md).
Source manuscript: `aa2.tex` (labels in the task specification).

This is an implementation checklist, not a claim that the full task is complete.

## Proved infrastructure and endpoints

- Generic ordinary algebra-module amenability extracted from
  `ProjectiveAmenability.lean`, preserving its API. Strict-boundary equivalence,
  finite-dimensional/nonzero and zero-module results, equivariant transport.
- Agreement with the existing Hopf action-Følner predicate, without a coalgebra
  assumption on the module.
- Primitive Hopf structure and the induced cocommutative Hopf action on the
  symmetric algebra, in arbitrary characteristic, using its universal property
  and convolution. The induced action has actual proved module laws.
- The concrete smash ring on the tensor space, its coefficient and actor
  embeddings, and its canonical coefficient-module action; associativity,
  unit laws, algebra laws and action compatibility are proved.
- Symmetric module-coalgebra compatibility, the smash bialgebra and its
  antipode, and the canonical split cleft sequence are proved. The bialgebra
  proof uses compositions of coalgebra maps; the antipode is obtained from
  an explicit factorization into convolution units. Coinvariants are computed
  from the normal-form tensor projections.
- Definition A uses this actual symmetric smash action. The zero case is proved.
- `prop:locally-finite`, including the finite-dimensional corollary: symmetric
  algebras preserve local finiteness, invariant algebra balls provide witnesses,
  and the existing ratio test applies. The commutative growth bound reuses the
  repository's proved PBW growth theorem via finite-dimensional abelian Lie
  subalgebras, rather than duplicating polynomial monomial counting.
- `thm:ext=>amen`: a nonzero extensively amenable module is ordinarily amenable.
  The universal differential is constructed with a square-zero extension;
  its equivariance and the half-dimension estimate are proved in arbitrary
  characteristic. The final argument uses the ordinary tensor-factor theorem.
- `lem:tensor`: generic injective-diagonal-map tensor-factor extraction, including
  finite splitting-field base change and ratio descent. The split-field proof
  is generalized in place in `TheoremB.lean`; its old coalgebra-specific endpoint
  remains available as a wrapper.
- `cor:all-modules`: every nonzero ordinary module over an amenable cocommutative
  Hopf algebra is amenable, and the converse by the regular module. The Hopf
  tensor equivalence and its antipode inverse are proved, not assumed.
- `thm:amen=>reg`: every module over an amenable cocommutative Hopf algebra
  is extensively amenable, including the regular module. This uses the actual
  split smash extension, the old forward cleft-extension theorem, and the
  ordinary-module corollary; it does not use the projectivity axiom.
- Quotient permanence: symmetric and smash functoriality, the smash
  module-coalgebra action, and restriction along Hopf morphisms are proved.
  The coalgebra quotient theorem and surjective change of acting algebra give
  `IsExtensivelyAmenableModule.of_surjective`, with no nonzero or splitting
  assumption. Equivariant equivalences and actual module quotients are included.
- `lem:induction`: coalgebra normal-basis induction is proved for an ordinary
  module factor and a quotient which is only a module coalgebra. Finite defects
  are derived from colinearity and the counit. The coaction contraction argument
  was generalized from `CleftAmenability.lean`; its old API remains a wrapper.
- Extension direction of `thm:exact`: actual vector-space splittings induce
  polynomial and relative smash normal forms, to which the proved induction
  theorem applies. The public endpoint `isExtensivelyAmenable_of_shortExact`
  has no equivariant splitting, coalgebra-on-module, or characteristic assumption.
- `thm:exact` in full: the separated relative polynomial degree filtration
  identifies the leading action with the split action. Agreement on generators
  is extended to every homogeneous polynomial through convolution, without
  dividing by degrees. Finite monomial/actor bases lift the tests in the actual
  smash products. `isExtensivelyAmenable_exact_iff` compiles with the manuscript's
  unrestricted short-exact-sequence hypotheses.

## Required coverage still to implement

- Remaining `cor:unions` endpoints, including arbitrary sums and directed locality.
- Increasing-filtered-space infrastructure (the exact-sequence theorem already
  uses the proved separated decreasing relative-filtration alternative).
- Classical extensive amenability of G-sets, finite-family and pivot-measure
  lemmas, and `thm:group`.
- Supercoalgebra transfer (`lem:pointed`), concrete exterior action, and all
  exterior analogues (`thm:exterior`).
- Exterior permutation comparison (`thm:comparison-perm`).
- Characteristic-two implications with the exact primitive-generation
  hypothesis (`prop:char-two`).
- Final coverage audit, all exports, and complete regression checks.

The characteristic-p final remark is optional after the named results. General
symmetric/exterior equivalence remains open. Duality is out of scope.

## Verification

The pre-change baseline build, architecture check, old statement/axiom audits,
and Palomar comparator passed. Its sole build warning is the already-authorized
PSZ placeholder in `TheoremH.lean`. The old projectivity axiom is unchanged.

New/modified Lean files are checked with `-DwarningAsError=true` during
development. `Amenability/Tests/ExtensiveConformance.lean` tests the exact
ordinary-module hypotheses and prints the axioms of the completed endpoints.
Final full-repository checks remain required when all coverage is implemented.
