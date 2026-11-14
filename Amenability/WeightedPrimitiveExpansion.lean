/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.BoundedWeightedDensity
import Amenability.PrimitiveTransferFiltration

/-! # Weighted transfer from subcoalgebras to homogeneous subspaces -/

namespace HopfAmenability

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
variable (G : ℕ → Submodule k H) [DirectSum.Decomposition G]

/-- The actual family of homogeneous subcoalgebras, including zero. -/
def homogeneousSubcoalgebraFamily : AdmissibleFamily k H where
  admissible C := IsSubcoalgebra C ∧ C.IsHomogeneous G
  bot_admissible := ⟨isSubcoalgebra_bot, by
    intro n x hx
    have hx0 : x = 0 := hx
    simp only [hx0, DirectSum.decompose_zero, DirectSum.zero_apply,
      Submodule.coe_zero, Submodule.zero_mem]⟩
  sup_admissible hC hD := ⟨hC.1.sup hD.1, GradedHilbert.homogeneous_sup G hC.2 hD.2⟩
  inf_admissible hC hD := ⟨hC.1.inf hD.1, GradedHilbert.homogeneous_inf G hC.2 hD.2⟩

theorem homogeneousSubcoalgebraFamily_homogeneous (C : Submodule k H)
    (hC : (homogeneousSubcoalgebraFamily G).admissible C) : C.IsHomogeneous G := hC.2

variable [∀ n, FiniteDimensional k (G n)] [Coalgebra.IsCocomm k H]
variable (xs : List H) (hxs : ∀ x ∈ xs, Bialgebra.IsPrimitiveElem k x)
variable (hxsdeg : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
variable (A B : Submodule k H) [FiniteDimensional k A] [FiniteDimensional k B]
variable (hA : A.IsHomogeneous G) (hB : B.IsHomogeneous G)
variable (hAB : primitiveHull xs A ≤ B)
variable (E : Submodule k H) [FiniteDimensional k E] (hEA : E ≤ A) (hE : E.IsHomogeneous G)

include hxs in
/-- The pointwise inclusion of the weighted density filtrations. Every
kernel and intermediate subcoalgebra in the primitive comparison is proved;
the receiving maximizer is constructed in the actual finite ambient `B`. -/
theorem primitiveHull_boundedDensity_le (s : ℝ) :
    let C := GradedHilbert.boundedDensitySubspace G A hA (homogeneousSubcoalgebraFamily G)
      (homogeneousSubcoalgebraFamily_homogeneous G) E hEA hE s
    let T := GradedHilbert.boundedDensitySubspace G B hB (homogeneousSubcoalgebraFamily G)
      (homogeneousSubcoalgebraFamily_homogeneous G) (primitiveHull xs E)
      ((primitiveHull_mono xs hEA).trans hAB) (primitiveHull_isHomogeneous G xs hxsdeg E hE) s
    primitiveHull xs C ≤ T := by
  let 𝓛 := homogeneousSubcoalgebraFamily G
  let hhom := homogeneousSubcoalgebraFamily_homogeneous G
  let C := GradedHilbert.boundedDensitySubspace G A hA 𝓛 hhom E hEA hE s
  let F := primitiveHull xs E
  let hFB : F ≤ B := (primitiveHull_mono xs hEA).trans hAB
  let hF : F.IsHomogeneous G := primitiveHull_isHomogeneous G xs hxsdeg E hE
  let T := GradedHilbert.boundedDensitySubspace G B hB 𝓛 hhom F hFB hF s
  let U := E ⊓ C
  let V := T ⊔ primitiveHull xs C
  change primitiveHull xs C ≤ T
  have hC : 𝓛.admissible C :=
    GradedHilbert.boundedDensitySubspace_admissible G A hA 𝓛 hhom E hEA hE s
  have hT : 𝓛.admissible T :=
    GradedHilbert.boundedDensitySubspace_admissible G B hB 𝓛 hhom F hFB hF s
  have hCA : C ≤ A := GradedHilbert.boundedDensitySubspace_le G A hA 𝓛 hhom E hEA hE s
  have hTB : T ≤ B := GradedHilbert.boundedDensitySubspace_le G B hB 𝓛 hhom F hFB hF s
  have hU : U.IsHomogeneous G := GradedHilbert.homogeneous_inf G hE hC.2
  have hV : 𝓛.admissible V := ⟨hT.1.sup (primitiveHull_isSubcoalgebra xs hxs C hC.1),
    GradedHilbert.homogeneous_sup G hT.2 (primitiveHull_isHomogeneous G xs hxsdeg C hC.2)⟩
  have hVB : V ≤ B := sup_le hTB ((primitiveHull_mono xs hCA).trans hAB)
  have hcomp : s * (GradedHilbert.realMass G V - GradedHilbert.realMass G T) ≤
      GradedHilbert.realMass G (T ⊔ primitiveHull xs U) - GradedHilbert.realMass G T := by
    apply weighted_primitive_comparison G xs hxs hxsdeg C U T hC.1 hT.1 hC.2 hU hT.2 inf_le_right s
    intro J _ hJC hJ hJhom
    exact GradedHilbert.boundedDensitySubspace_semistable G A hA 𝓛 hhom E hEA hE s J hJC ⟨hJ, hJhom⟩
  have hinc := GradedHilbert.realMass_sup_sub_le_intersection_increment G T (primitiveHull xs U) F V
    hT.2 (primitiveHull_isHomogeneous G xs hxsdeg U hU) hF le_sup_left
      ((primitiveHull_mono xs (show U ≤ C from inf_le_right)).trans le_sup_right)
      (primitiveHull_mono xs (show U ≤ E from inf_le_left))
  have hscore : GradedHilbert.realMass G (F ⊓ T) - s * GradedHilbert.realMass G T ≤
      GradedHilbert.realMass G (F ⊓ V) - s * GradedHilbert.realMass G V := by
    nlinarith
  have hVT := GradedHilbert.boundedDensitySubspace_largest G B hB 𝓛 hhom F hFB hF s V hVB hV hscore
  exact le_sup_right.trans hVT

include hA hB hAB hxs hxsdeg hEA hE in
/-- Generic weighted transfer (the manuscript's Lemma 5.1). Expansion on
actual finite homogeneous subcoalgebras implies expansion on every finite
homogeneous test space inside `A`. The finite ambient coalgebras are actual
subspaces; no finiteness of `h(H)` or weighted-transfer hypothesis is used. -/
theorem weighted_graded_subspace_expansion_of_subcoalgebras
    (hAcoal : IsSubcoalgebra A) (hBcoal : IsSubcoalgebra B) (κ : ℝ)
    (hexpand : ∀ (C : Submodule k H) [FiniteDimensional k C],
      C ≤ A → IsSubcoalgebra C → C.IsHomogeneous G →
      κ * GradedHilbert.realMass G C ≤ GradedHilbert.realMass G (primitiveHull xs C)) :
    κ * GradedHilbert.realMass G E ≤ GradedHilbert.realMass G (primitiveHull xs E) := by
  apply GradedHilbert.bounded_density_mass_comparison G A hA (homogeneousSubcoalgebraFamily G)
    (homogeneousSubcoalgebraFamily_homogeneous G) E hEA hE ⟨hAcoal, hA⟩ B hB
      (homogeneousSubcoalgebraFamily G) (homogeneousSubcoalgebraFamily_homogeneous G) ⟨hBcoal, hB⟩
      (primitiveHull xs E) ((primitiveHull_mono xs hEA).trans hAB)
      (primitiveHull_isHomogeneous G xs hxsdeg E hE) κ
  intro s _ _
  let C := GradedHilbert.boundedDensitySubspace G A hA (homogeneousSubcoalgebraFamily G)
    (homogeneousSubcoalgebraFamily_homogeneous G) E hEA hE s
  have hC := GradedHilbert.boundedDensitySubspace_admissible G A hA
    (homogeneousSubcoalgebraFamily G) (homogeneousSubcoalgebraFamily_homogeneous G) E hEA hE s
  exact (hexpand C (GradedHilbert.boundedDensitySubspace_le G A hA (homogeneousSubcoalgebraFamily G)
    (homogeneousSubcoalgebraFamily_homogeneous G) E hEA hE s) hC.1 hC.2).trans
      (GradedHilbert.realMass_mono G
        (primitiveHull_boundedDensity_le G xs hxs hxsdeg A B hA hB hAB E hEA hE s))

end

end HopfAmenability
