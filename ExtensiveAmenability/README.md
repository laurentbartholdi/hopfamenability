# On extensive amenability of algebras

Import `ExtensiveAmenability.Solution` for the proved statements.
[Challenge.lean](Challenge.lean) gives the independent statements of all 13
targets. It shares declaration names with [Defs.lean](Defs.lean), so keep it
out of the proof imports. [PROOFS.md](PROOFS.md) describes the proof plan.

| Result | Declaration in `ExtensiveAmenability` | Proof status |
| --- | --- | --- |
| Definition A | `ExtAmenable`, `LieExtAmenable` | Defs |
| B | `propositionB` | Bridge, recovered |
| C | `theoremC` | Bridge, recovered |
| D (1)–(3) | `theoremD` | Bridge, recovered and assembled |
| D without universe restriction | `theoremD_module` | Bridge, recovered |
| D (4) | `theoremD_adjoint` | Forward implication in LieModules |
| E | `theoremE` | Bridge, recovered |
| F | `theoremF` | (3) ⇒ (2) in PermutationModules |
| G | `theoremG` | Twisted action in Cocycles |
| H | `theoremH` | Open |
| I | `corollaryI_EL_le_SL` | Hierarchy, proved |
| I | `corollaryI_EL_ne_SL` | Open |
| I | `corollaryI_SL_le_AL` | Hierarchy, proved |
| I | `corollaryI_SL_ne_AL` | Open |

## Conventions

Elek's condition uses a positive rational tolerance and strict inequality,
which forces a nonzero test space. The statement uses the action of the smash
product on the symmetric algebra. The library constructs its Hopf structure
and identifies the action in `extAmenable_iff`. For Lie modules the statement
specifies the action by derivations. `lieExtAmenable_iff` proves agreement
with the action of the enveloping Hopf algebra. For group actions the
statement uses finite Følner families of finite subsets.

## Verification

From the repository root run

```sh
lake build ExtensiveAmenability
scripts/check_palomar_extensive.sh
scripts/check_architecture.sh
scripts/check_palomar.sh
lake build
```

The extensive checker compares each available theorem with the directly
compiled Challenge and audits its axioms. It fails if any target is absent.
The seven proved claims use only `propext`, `Classical.choice` and `Quot.sound`.
A full hosted preflight and the revised arXiv identifier remain outstanding.

## Remaining proofs

* F needs the polynomial comparisons of §§4.2 and 4.4. Section 4.3 tests all
  required powers of each translation at once and chooses a small fiber.
  The level-set lemma accepts a bound on total loss. `GeneratorTest` proves
  §§1.3–1.4 by controlling the extra dimensions under sums and products of
  operators and applying the subexponential growth estimate at a fixed stride.
* G needs the module-coalgebra compatibility of the twisted action, the
  degree-zero lemma, the orbit filtration and the relative PBW normal basis.
  The reverse implication of D (4) then uses successive centralizers.
* H and the strict inclusions need the word constructions, local operators,
  elementary matrices, finitary cocycle and growth estimates in §§6–8,
  including the subquotient argument for finitely generated simple witnesses.
