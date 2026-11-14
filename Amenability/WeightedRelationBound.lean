/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedRightModuleMass
import Amenability.PBWSubcoalgebraDensity

/-! # The weighted finite relation-module bound

Finite homogeneous relation vectors have total right-module mass bounded by
their degree budget times the ambient mass. The proved PBW density estimate
then bounds every subspace of their intersection with a coordinate power of
a homogeneous subcoalgebra. The ambient partition mass is finite and nonzero.
-/

open Module
open scoped ENNReal

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
variable {n r : ℕ} (b : Basis (Fin n) k L) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
variable [GradedAlgebra (pbwHomogeneousSubmodule b d)]

include hd in
theorem finite_relation_mass_le {ι : Type*}
    (v : ι → Fin r → UniversalEnvelopingAlgebra k L) (e : ι → ℕ)
    (hv : ∀ j i, v j i ∈ pbwHomogeneousSubmodule b d (e j)) (s : Finset ι)
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : HopfAmenability.IsSubcoalgebra C)
    (hChom : PBWComponentsClosed b d C)
    (Z : Submodule k (Fin r → UniversalEnvelopingAlgebra k L))
    (hZ : Z ≤ (Submodule.span (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ
      (v '' (s : Set ι))).restrictScalars k ⊓ GradedVector.power C r) :
    GradedVector.mass (pbwHomogeneousSubmodule b d) Z ≤
      (∑ j ∈ s, (2 : ℝ≥0∞)⁻¹ ^ e j) * pbwHilbertMass b d C := by
  let G := pbwHomogeneousSubmodule b d
  let D := Submodule.span (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ (v '' (s : Set ι))
  have : ∀ j, FiniteDimensional k (G j) := finiteDimensional_pbwHomogeneousSubmodule b d hd
  have hspan := GradedVector.finite_rightSpan_mass_le G v e hv s
  have hclosed : GradedVector.ComponentsClosed (pbwComponent b d) (D.restrictScalars k) := by
    have hp := (GradedVector.isHomogeneous_power_iff G r (D.restrictScalars k)).mp hspan.1
    intro j x hx
    have h := hp j x hx
    simpa only [G, componentProjection_pbw] using h
  have hden := pbwHilbertMass_top_ne_zero_ne_top b d hd
  have hratio : GradedVector.mass G (D.restrictScalars k) / pbwHilbertMass b d ⊤ ≤
      ∑ j ∈ s, (2 : ℝ≥0∞)⁻¹ ^ e j :=
    (ENNReal.div_le_iff hden.1 hden.2).mpr hspan.2
  calc
    _ ≤ GradedVector.mass G (D.restrictScalars k ⊓ GradedVector.power C r) :=
      GradedVector.mass_mono G hZ
    _ ≤ (GradedVector.mass G (D.restrictScalars k) / pbwHilbertMass b d ⊤) *
        pbwHilbertMass b d C :=
      weighted_pbw_submodule_subcoalgebra_density b d hd D C hC hclosed hChom
    _ ≤ _ := mul_le_mul hratio le_rfl bot_le bot_le

end

end UniversalEnvelopingAlgebra
