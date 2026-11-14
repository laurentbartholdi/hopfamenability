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

/-!
# The Engel construction and proved expansion foundations

The explicit rational quotient `ConstructedLie`, its positive locally finite
grading, and independent degree-one generators are implemented. Its Engel
property and absence of a free pair hold after every field extension.
The expansion and nonamenability endpoints of Theorem 1.1 remain incomplete.
See `docs/NONAMENABLE_ENGEL.md` for the precise proved/missing boundary.
-/
