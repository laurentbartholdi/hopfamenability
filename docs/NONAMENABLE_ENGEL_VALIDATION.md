# Nonamenable Engel foundation validation — 2026-11-14

**Status: incomplete formalization.** These checks certify the new foundations,
not Theorem 1.1 or an explicit nonamenable Engel Lie algebra. The full remaining
obligations and source correspondence are in `NONAMENABLE_ENGEL.md`.

## Revisions and environment

- Starting HEAD: `e2d0d1c37b78196f5473e074625263c77107de37`.
- Final implementation commit: `9bf893e5d6a518e5829756d6b16171869a037ef1`.
- Branch: `palomar`.
- Lean toolchain: `leanprover/lean4:v4.34.0-rc2`.
- Mathlib revision: `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- This report is a documentation-only follow-up to the implementation commit.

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

## Final checks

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
