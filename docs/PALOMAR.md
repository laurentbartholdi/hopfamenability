# Palomar submission: 18 independently proved claims

The package selects results from Laurent Bartholdi,
[Amenability of Lie, Group and Hopf algebras](https://arxiv.org/abs/2609.10373v1),
whose proofs require no unformalized literature input or project-local axiom.
Theorem D, the equivalence form of E, and arbitrary-characteristic strictness
in H are excluded from `Challenge.lean`, `Solution.lean`, and `comparator.json`.
Their library declarations and the top-level checks in `Amenability.lean`
remain available.

## Statement-to-proof map

Names are in `Palomar`, except the two A declarations in `HopfAmenability`.
Every declaration below is selected in `comparator.json`.

| Result | Compared declarations | Proof and scope |
|---|---|---|
| A | `palomar_rounding`, `palomar_amenability` | Sharp rounding and the two Følner conditions. |
| B | `theoremB` | Equivariant surjective coalgebra quotients. |
| C | `theoremC`, `theoremC_module` | All nonzero module coalgebras; the second allows an arbitrary target universe. |
| E | `theoremE_extension` | Cleft extensions of amenable Hopf algebras are amenable. |
| F | `theoremF_permutation`, `theoremF` | Permutation-module quotients and nonzero modules of amenable groups. |
| G | `theoremG_growth`, `theoremG_subalgebra`, `theoremG_quotient`, `theoremG_extension`, `theoremG_union` | Lie growth and permanence, using relative PBW for descent. |
| H | `theoremH_EL_SL`, `theoremH_SL_AL`, `theoremH_charZero` | Both hierarchy inclusions and characteristic-zero strictness via the Witt algebra. |
| I | `theoremI` | An amenable finitely generated Lie algebra of exponential growth with a locally finite-dimensional ideal and split one-dimensional quotient. |
| J | `theoremJ` | Amenability of the canonical augmentation-graded action and coalgebra. |

All 18 selected proofs may use only `propext`, `Classical.choice`, and
`Quot.sound`. The wider library retains `takeuchiWigner_projective_left` and
the designated positive-characteristic PSZ proof hole. Neither is an allowed
dependency of a selected claim. The excluded D and E iff wrappers formerly
assumed projectivity explicitly; the excluded general H wrapper assumed the
PSZ witness explicitly. These conditional claims are no longer submitted.

## Independent statements

`Challenge.lean` imports Mathlib only. Its selected theorem bodies are
deliberate placeholders; all definitions are complete. `Solution.lean`
imports the substantive proof development and supplies matching proofs.
It must never import Challenge.

Lie amenability is the algebraic Følner condition on the regular module of
U(L). The proof uses its established equivalence with the manuscript's
finite-subcoalgebra formulation. G's descent uses relative PBW, bypassing the
library's axiom-based Hopf descent endpoint.

J explicitly constructs the action and coalgebra on direct sums of successive
augmentation quotients, specifies action, counit and coproduct on homogeneous
representatives, and asserts the Følner condition for that coproduct. No
realization or amenability certificate is assumed. C retains its same-universe
equivalence and separate arbitrary-universe forward implication. Rational
tolerances and zero-based Lie growth balls remain explicit.

## Local verification and import minimization

The project pins Lean and Mathlib 4.35.0-rc2. Every committed Lean source uses
modules; public definitions expose the bodies needed downstream.

```sh
lake build Amenability Challenge Solution
lake shake --fix --add-public Amenability Solution
lake shake --fix --add-public Challenge
lake build Amenability Challenge Solution
bash scripts/check_architecture.sh
bash scripts/check_palomar.sh
```

`check_palomar.sh` compiles Challenge directly under a temporary module alias,
matching Palomar's build without repository Lake options. It compares selected
signatures and reachable declarations structurally, then audits each proof's
axioms. Both wrappers explicitly set `maxSynthPendingDepth 3` and
`backward.isDefEq.respectTransparency false` so direct compilation and Lake
compilation agree. Kernel definitional equality alone is insufficient for
Comparator's structural check.

The intentional Challenge placeholders and the library's designated PSZ hole
are distinct from the axiom-clean selected proofs. The top-level module still
checks the full manuscript theorem set.

## Hosted verification and submission

The **Palomar mechanical preflight** workflow runs the complete pinned reusable
verifier in full mode against the exact public commit. It enables NanoDa and
allows only the three standard Lean axioms. The workflow validates the commit
and records the authorization basis of responsible author or maintainer.
Local builds do not replace the full hosted preflight.

Submit only a SHA whose mechanical report says `status: pass`, using root
paths `comparator.json` and `formalization.yaml`. Editorial review and
registration follow separately. Palomar's live registry is authoritative for
publication status; accepted registration consent alone is not publication.

Earlier submission `omsmbc74bu0z` at commit
`e2d0d1c37b78196f5473e074625263c77107de37` passed hosted verification. Its saved
September 20 status was `registration-paused`, requesting operator attention.
This package changes the selected claims and pinned toolchain.

See the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
[agent protocol](https://submit.palomar-registry.org/llms.txt), and
[metadata standard](https://github.com/mathlib-initiative/formalization.yaml).
