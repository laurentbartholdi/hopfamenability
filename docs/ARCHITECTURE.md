# Repository architecture

The main dependency direction is:

```text
general algebra, coalgebra, filtration, and PBW infrastructure
  -> Hopf-module-coalgebra amenability definitions
  -> rounding Theorems A and B
  -> Hopf-algebra permanence Theorems C through E
  -> group and Lie applications Theorems F through I
  -> augmentation-associated-graded amenability Theorem J
```

Support files contain definitions and reusable lemmas. Each `TheoremX.lean`
contains the final public declaration for that manuscript theorem. Compile-time
`#check` commands belong in `Amenability.lean`, `AxiomAudit.lean`, or `Tests`.

The only project-local assumption is the projectivity axiom
`takeuchiWigner_projective_left`. Theorem H imports `Amenability.PSZ` for
the positive-characteristic construction and `Amenability.WittAlgebra`
for characteristic zero.

## Mathlib candidates

The coalgebra files, tensor-filtration files, `AscendingFiltrationBasis.lean`,
`WeightedPBW.lean`, `WeightedPBWGrowth.lean`,
`UniversalEnvelopingPBW.lean`, `SubexponentialGrowth.lean`, and the structural
universal-enveloping files are intended as possible upstream contributions.

## Extensive amenability

The second library depends on the main one. Five shared modules in
`Amenability/` supply algebraic module amenability, its Hopf comparison,
the diagonal tensor module, finite tensor envelopes and normal basis coactions.
`ExtensiveAmenability/Bridge.lean` compares the smash product action with the
independent definitions. `Hierarchy.lean` imports `Palomar.Proofs` for Lie
descent. The Solution imports the proof library, while the independent
Challenge imports only Mathlib. Never import both sets of declarations together.

The cocycle proof runs from the smash morphism in `Cocycles` through
`Twist`, `DegreeZero`, `OrbitFiltration`, `SplitPBW` and `OrbitNormal` to
`TheoremG`. The adjoint criterion applies this result to successive
centralizers. The two word constructions feed the local operator and
matrix Lie algebra modules. The finitary commutator module and the cut
kernel connect these algebras to Theorem G. `TheoremH` provides a focused
import for the exponential-growth witness. `Involvement` handles the two
strict inclusions by excluding finitely generated simple subquotients.
