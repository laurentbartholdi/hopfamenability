# On extensive amenability of algebras

Import [`ExtensiveAmenability.Solution`](Solution.lean) for all 13 results.
For the explicit simple Lie algebra over a field `k`, import
[`ExtensiveAmenability.TheoremH`](TheoremH.lean) and use
`ExtensiveAmenability.Example.Witness k` and `ExtensiveAmenability.Example.properties k`.
The independent [Challenge](Challenge.lean) shares declaration names with
[Defs](Defs.lean). Keep it out of the proof imports.

| Paper | Declaration in `ExtensiveAmenability` | Proof or definition |
| --- | --- | --- |
| Definition A | `ExtAmenable`, `LieExtAmenable` | [Defs](Defs.lean) |
| B | `propositionB` | [Bridge](Bridge.lean), ported |
| C | `theoremC` | [Bridge](Bridge.lean), ported |
| D (1)–(3) | `theoremD` | [Bridge](Bridge.lean), assembled from ported implications |
| D, arbitrary module universe | `theoremD_module` | [Bridge](Bridge.lean), ported |
| D (4) | `theoremD_adjoint` | [Adjoint](Adjoint.lean) |
| E | `theoremE` | [Bridge](Bridge.lean), ported |
| F | `theoremF` | [TheoremF](TheoremF.lean) |
| G | `theoremG` | [TheoremG](TheoremG.lean) |
| H | `theoremH` | [TheoremH](TheoremH.lean) |
| I | `corollaryI_EL_le_SL` | [Hierarchy](Hierarchy.lean) |
| I | `corollaryI_EL_ne_SL` | [Involvement](Involvement.lean) |
| I | `corollaryI_SL_le_AL` | [Hierarchy](Hierarchy.lean) |
| I | `corollaryI_SL_ne_AL` | [Involvement](Involvement.lean) and Theorem H |

## Conventions

1. Elek's Følner condition uses positive rational tolerances and strict inequality, which excludes the zero test space.
2. The statements use the action of the smash product on the symmetric algebra. The library constructs the Hopf structure and proves agreement in `extAmenable_iff`.
3. The Lie algebra action is specified by derivations. `ueaAction_ext` proves uniqueness and `lieExtAmenable_iff` identifies it with the enveloping Hopf algebra action.
4. Extensive amenability of a group action is stated using Følner families of finite subsets.

## Verification

Run these commands from the repository root.

```sh
lake build ExtensiveAmenability
scripts/check_palomar_extensive.sh
scripts/check_architecture.sh
scripts/check_palomar.sh
lake build
```

The extensive checker compares all 13 declarations against the independently
compiled Challenge and checks their axioms. Each proof uses only `propext`,
`Classical.choice` and `Quot.sound`. The hosted preflight uses the two
configuration paths in this directory and the project root as its Lake project.
Before registration, replace the source version placeholder with the revision
that contains Theorem H.

## Proof guide

[PROOFS.md](PROOFS.md) gives the mathematical plan. The operator and matrix
constructions are split into small modules. [Words](Words.lean) imports both
Toeplitz words. [MatrixGenerators](MatrixGenerators.lean) proves finite
generation and simplicity, [Finitary](Finitary.lean) gives amenability, and
[LowerGrowth](LowerGrowth.lean) and [UpperGrowth](UpperGrowth.lean) relate
word complexity to Lie growth. [Involvement](Involvement.lean) proves the
obstruction to membership in a Lie closure.
