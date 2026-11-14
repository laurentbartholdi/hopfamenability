/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingFiniteEnvelope
import Amenability.PBWIntrinsicGrading
import Amenability.PBWCoalgebraContraction
import Amenability.SubcoalgebraBasic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Finite graded subcoalgebra envelopes in an intrinsically graded UEA -/

open Module
open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]

theorem orderedMonomialWeightFiltration_isSubcoalgebra (b : Basis ι k L) (d : ι → ℕ) (m : ℕ) :
    HopfAmenability.IsSubcoalgebra (orderedMonomialWeightFiltration b d m) := by
  let C := orderedMonomialWeightFiltration b d m
  let T := (LinearMap.range (TensorProduct.mapIncl C C)).comap (Coalgebra.comul (R := k))
  have hCT : C ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change Coalgebra.comul (R := k) (pbwMonomial b w.1) ∈
      LinearMap.range (TensorProduct.mapIncl C C)
    rw [comul_pbwMonomial_wordSplittings]
    apply list_sum_mem
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hs := wordSplittings_sublists hp
    have hleft : pbwMonomial b p.1 ∈ C := by
      apply orderedMonomial_mem_weightFiltration b d ⟨p.1, w.2.sublist hs.1⟩
      exact ((hs.1.map d).sum_le_sum (fun _ _ => Nat.zero_le _)).trans hw
    have hright : pbwMonomial b p.2 ∈ C := by
      apply orderedMonomial_mem_weightFiltration b d ⟨p.2, w.2.sublist hs.2⟩
      exact ((hs.2.map d).sum_le_sum (fun _ _ => Nat.zero_le _)).trans hw
    exact ⟨⟨pbwMonomial b p.1, hleft⟩ ⊗ₜ[k] ⟨pbwMonomial b p.2, hright⟩, rfl⟩
  intro x hx
  exact hCT hx

variable (G : ℕ → Submodule k (UniversalEnvelopingAlgebra k L)) [GradedAlgebra G]

theorem orderedMonomialWeightFiltration_eq_degreeLE (b : Basis ι k L) (d : ι → ℕ)
    (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) (m : ℕ) :
    orderedMonomialWeightFiltration b d m = GradedHilbert.degreeLE G m := by
  rw [GradedHilbert.degreeLE_eq_span_basis G (orderedMonomialBasis b)
    (fun w => pbwListWeight d w.1) (fun w => by
      simpa only [orderedMonomialBasis_apply, orderedMonomial] using
        pbwMonomial_mem_intrinsic G b d hb w.1)]
  simp only [orderedMonomialBasis_apply]
  rfl

theorem degreeLE_isSubcoalgebra (b : Basis ι k L) (d : ι → ℕ)
    (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) (m : ℕ) :
    HopfAmenability.IsSubcoalgebra (GradedHilbert.degreeLE G m) := by
  rw [← orderedMonomialWeightFiltration_eq_degreeLE G b d hb m]
  exact orderedMonomialWeightFiltration_isSubcoalgebra b d m

end

end UniversalEnvelopingAlgebra
