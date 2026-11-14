/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PrimitiveKernel
import Amenability.GradedHilbertIncrement

/-! # The degree-one step in weighted primitive transfer -/

namespace HopfAmenability

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
variable (G : ℕ → Submodule k H) [DirectSum.Decomposition G]

theorem primitiveKernel_eq_inf_comap (x : H) (C V : Submodule k H) :
    primitiveKernel x C V = C ⊓ V.comap (LinearMap.mulLeft k x) := by
  ext c
  simp only [mem_primitiveKernel, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.mulLeft_apply]

/-- The actual primitive kernel is homogeneous whenever multiplication has
degree one and its source and receiving subspaces are homogeneous. -/
theorem primitiveKernel_isHomogeneous (x : H)
    (hxdeg : GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (C V : Submodule k H) (hC : C.IsHomogeneous G) (hV : V.IsHomogeneous G) :
    (primitiveKernel x C V).IsHomogeneous G := by
  rw [primitiveKernel_eq_inf_comap]
  intro n c hc
  exact ⟨hC n hc.1,
    GradedHilbert.raisesDegree_comap_isHomogeneous G G _ hxdeg hV n hc.2⟩

variable [∀ n, FiniteDimensional k (G n)]

/-- One step of the manuscript's weighted comparison. Semistability is
tested on genuine homogeneous subcoalgebras of `C`. The primitive kernel
property is proved above, and both increments have the same factor `1/2`. -/
theorem weighted_primitive_transfer_step [Coalgebra.IsCocomm k H]
    (x : H) (hx : Bialgebra.IsPrimitiveElem k x)
    (hxdeg : GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (C U V P : Submodule k H)
    [FiniteDimensional k C] [FiniteDimensional k U]
    [FiniteDimensional k V] [FiniteDimensional k P]
    (hC : IsSubcoalgebra C) (hV : IsSubcoalgebra V)
    (hChom : C.IsHomogeneous G) (hUhom : U.IsHomogeneous G)
    (hVhom : V.IsHomogeneous G) (hPhom : P.IsHomogeneous G)
    (hUC : U ≤ C) (hCV : C ≤ V) (hPV : P ≤ V) (s : ℝ)
    (hsem : ∀ (J : Submodule k H) [FiniteDimensional k J],
      J ≤ C → IsSubcoalgebra J → J.IsHomogeneous G →
      s * (GradedHilbert.realMass G C - GradedHilbert.realMass G J) ≤
        GradedHilbert.realMass G U - GradedHilbert.realMass G (U ⊓ J)) :
    s * (GradedHilbert.realMass G (V ⊔ C.map (LinearMap.mulLeft k x)) -
        GradedHilbert.realMass G V) ≤
      GradedHilbert.realMass G (P ⊔ U.map (LinearMap.mulLeft k x)) -
        GradedHilbert.realMass G P := by
  let J := primitiveKernel x C V
  have hJle : J ≤ C := inf_le_left
  have : FiniteDimensional k J := Submodule.finiteDimensional_of_le hJle
  have hJcoal : IsSubcoalgebra J := primitiveKernel_isSubcoalgebra x hx C V hCV hC hV
  have hJhom : J.IsHomogeneous G := primitiveKernel_isHomogeneous G x hxdeg C V hChom hVhom
  have hs := hsem J hJle hJcoal hJhom
  have hlarge := GradedHilbert.realMass_sup_image_sub G G _ hxdeg C hChom V hVhom
  have hsmall := GradedHilbert.realMass_sup_image_sub_ge G G _ hxdeg U hUhom P V hPhom hPV
  have hinter : U ⊓ J = U ⊓ V.comap (LinearMap.mulLeft k x) := by
    change U ⊓ primitiveKernel x C V = _
    rw [primitiveKernel_eq_inf_comap]
    ext c
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hUC h.1, h.2⟩⟩
  unfold GradedHilbert.realMass at hs hlarge hsmall ⊢
  rw [hinter] at hs
  rw [← primitiveKernel_eq_inf_comap x C V] at hlarge
  change _ = (1 / 2 : ℝ) ^ 1 *
    ((GradedHilbert.componentMass G C).toReal -
      (GradedHilbert.componentMass G J).toReal) at hlarge
  simp only [pow_one] at hlarge hsmall
  rw [hlarge]
  nlinarith

end

end HopfAmenability
