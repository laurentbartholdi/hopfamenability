/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertMass
import Amenability.GradedHilbertShift
import Amenability.PrimitiveKernel
import Amenability.WeightedPrimitiveTransfer
import Amenability.WeightedDensityCoarea
import Amenability.WeightedPrimitiveExpansion
import Amenability.GradedExpansion
import Amenability.FreeLieEnvelopingPresentation
import Amenability.FirstLetterRelationKernel
import Amenability.PresentedEnvelopingGrading
import Amenability.PBWIntrinsicGrading
import Amenability.GradedEnvelopingTruncation
import Amenability.GradedFirstLetterRelations
import Amenability.GradedMatrixExpansion
import Amenability.ProductMeasureCorrelation
import Amenability.PBWSubcoalgebraDensity
import Amenability.FreeLieEngel
import Amenability.LieDerivationLocalNilpotence
import Amenability.NonamenableEngel.RelatorBudget
import Amenability.NonamenableEngel.ScalarExtension
import Amenability.NonamenableEngel.EnvelopingEnvelopes
import Amenability.NonamenableEngel.Truncation
import Amenability.NonamenableEngel.Nonamenability
import Amenability.NonamenableEngel.Theorem

/-!
# A nonamenable Lie algebra with no free pair after any field extension

For a readable entry point with the quotient definition and a single main
statement, open `Amenability/NonamenableEngel/Theorem.lean`: its declarations
are `L`, `main_theorem`, and `scalar_extension_theorem`.

The explicit rational quotient has a positive locally finite grading and four
independent degree-one generators. Its Engel property and absence of a free
pair hold after every field extension. Its ordinary UEA satisfies the `3/2`
expansion bound on every finite-dimensional subspace. Both ordinary UEA and
Lie nonamenability use the project's existing predicates.
See `docs/NONAMENABLE_ENGEL.md` for the manuscript correspondence and validation.
-/
