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

/-!
# Foundations for the nonamenable Engel construction

This umbrella currently exports proved support lemmas only. The explicit
rational Lie quotient and the main endpoints of Theorem 1.1 are not yet
implemented. In particular, there is no declaration named `ConstructedLie`.
See `docs/NONAMENABLE_ENGEL.md` for the precise proved/missing boundary.
-/
