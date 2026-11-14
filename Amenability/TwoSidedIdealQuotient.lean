/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Hom

/-! # Transporting generated two-sided ideals and their quotients -/

namespace TwoSidedIdeal

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

theorem mem_span_algEquiv (e : A ≃ₐ[k] B) (S : Set A) (a : A) :
    a ∈ span S ↔ e a ∈ span (e '' S) := by
  have hforward : span S ≤ (span (e '' S)).comap e := by
    apply span_le.mpr
    intro x hx
    exact (mem_comap e).mpr (subset_span ⟨x, hx, rfl⟩)
  have hback : span (e '' S) ≤ (span S).comap e.symm := by
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply (mem_comap e.symm).mpr
    rw [e.symm_apply_apply]
    exact subset_span hx
  constructor
  · exact fun ha => (mem_comap e).mp (hforward ha)
  · intro ha
    have hz := (mem_comap e.symm).mp (hback ha)
    rwa [e.symm_apply_apply] at hz

theorem spanRingCon_comap_algEquiv (e : A ≃ₐ[k] B) (S : Set A) :
    (span S).ringCon = (span (e '' S)).ringCon.comap e := by
  apply RingCon.ext
  intro a b
  change (span S).ringCon a b ↔ (span (e '' S)).ringCon (e a) (e b)
  rw [(span S).rel_iff, (span (e '' S)).rel_iff]
  simpa only [map_sub] using mem_span_algEquiv e S (a - b)

/-- The quotient by a generated two-sided ideal transports along an actual
algebra equivalence. -/
def quotientSpanEquiv (e : A ≃ₐ[k] B) (S : Set A) :
    (span S).ringCon.Quotient ≃ₐ[k] (span (e '' S)).ringCon.Quotient :=
  RingCon.congrₐ k e (spanRingCon_comap_algEquiv e S)

end TwoSidedIdeal
