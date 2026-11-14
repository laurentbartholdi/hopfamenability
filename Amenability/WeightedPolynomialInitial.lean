/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PolynomialInitialDimension
import Amenability.GradedHilbertMass
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Weighted homogeneous components and initial exponents -/

namespace MonomialOrder

noncomputable section

open scoped ENNReal

variable {k ι : Type*} [Field k] (m : MonomialOrder ι)

/-- The component containing the leading exponent retains exactly that
leading exponent. This uses its coefficient, rather than the union of supports. -/
theorem component_ne_zero_and_degree (d : ι → ℕ) (p : MvPolynomial ι k) (hp : p ≠ 0) :
    let j := Finsupp.weight d (m.degree p)
    MvPolynomial.weightedHomogeneousComponent d j p ≠ 0 ∧
      m.degree (MvPolynomial.weightedHomogeneousComponent d j p) = m.degree p := by
  classical
  dsimp
  let q := MvPolynomial.weightedHomogeneousComponent d (Finsupp.weight d (m.degree p)) p
  have hc : q.coeff (m.degree p) ≠ 0 := by
    simpa [q, MvPolynomial.coeff_weightedHomogeneousComponent] using
      m.coeff_degree_ne_zero_iff.mpr hp
  have hne : q ≠ 0 := by
    intro hq
    exact hc (hq ▸ MvPolynomial.coeff_zero _)
  refine ⟨hne, m.toSyn.injective (le_antisymm ?_ ?_)⟩
  · apply m.degree_le_degree_of_support_subset
    rw [MvPolynomial.support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  · exact m.le_degree (MvPolynomial.mem_support_iff.mpr hc)

/-- Closure under actual weighted component projections. -/
def WeightedComponentsClosed (d : ι → ℕ) (S : Submodule k (MvPolynomial ι k)) : Prop :=
  ∀ j p, p ∈ S → MvPolynomial.weightedHomogeneousComponent d j p ∈ S

theorem initialExponents_inf_weighted (d : ι → ℕ) (S : Submodule k (MvPolynomial ι k))
    (hS : WeightedComponentsClosed d S) (j : ℕ) :
    m.initialExponents (S ⊓ MvPolynomial.weightedHomogeneousSubmodule k d j) =
      m.initialExponents S ∩ {a | Finsupp.weight d a = j} := by
  classical
  ext a
  constructor
  · rintro ⟨p, hp, hpne, hpa⟩
    refine ⟨⟨p, hp.1, hpne, hpa⟩, ?_⟩
    rw [← hpa]
    exact hp.2 (m.coeff_degree_ne_zero_iff.mpr hpne)
  · rintro ⟨⟨p, hp, hpne, hpa⟩, haj⟩
    obtain ⟨hqne, hqdeg⟩ := component_ne_zero_and_degree m d p hpne
    rw [hpa, haj] at hqne hqdeg
    exact ⟨MvPolynomial.weightedHomogeneousComponent d j p,
      ⟨hS j p hp, MvPolynomial.weightedHomogeneousComponent_mem d p j⟩,
      hqne, hqdeg⟩

/-- An intersection written inside the homogeneous piece has the same
dimension as the ambient intersection. -/
def weightedPieceEquiv (d : ι → ℕ) (S : Submodule k (MvPolynomial ι k)) (j : ℕ) :
    GradedHilbert.piece (MvPolynomial.weightedHomogeneousSubmodule k d) S j ≃ₗ[k]
      ↥(S ⊓ MvPolynomial.weightedHomogeneousSubmodule k d j) where
  toFun x := ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Degree-by-degree pivot counting for an arbitrary component-closed
subspace, which may itself be infinite dimensional. -/
theorem ncard_initialExponents_weight [Finite ι] (d : ι → ℕ) (hd : ∀ i, d i ≠ 0)
    (S : Submodule k (MvPolynomial ι k)) (hS : WeightedComponentsClosed d S) (j : ℕ) :
    (m.initialExponents S ∩ {a | Finsupp.weight d a = j}).ncard =
      Module.finrank k
        (GradedHilbert.piece (MvPolynomial.weightedHomogeneousSubmodule k d) S j) := by
  have : FiniteDimensional k (MvPolynomial.weightedHomogeneousSubmodule k d j) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (MvPolynomial.weightedHomogeneousSubmodule_fg k d hd j)
  have : FiniteDimensional k ↥(S ⊓ MvPolynomial.weightedHomogeneousSubmodule k d j) :=
    Submodule.finiteDimensional_of_le inf_le_right
  rw [← initialExponents_inf_weighted m d S hS j]
  exact (m.finite_initialExponents_and_ncard _).2.trans (weightedPieceEquiv d S j).finrank_eq.symm

/-- The two equivalent ways of writing one weight fiber of the pivot set. -/
def initialWeightFiberEquiv (d : ι → ℕ) (S : Submodule k (MvPolynomial ι k)) (j : ℕ) :
    {a : m.initialExponents S // Finsupp.weight d a.1 = j} ≃
      ↥(m.initialExponents S ∩ {a | Finsupp.weight d a = j}) where
  toFun a := ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The weighted dimension of a component-closed subspace equals the sum
of the weights of its pivot exponents. Infinite sums are extended nonnegative
sums, so this statement does not presume their convergence. -/
theorem componentMass_eq_tsum_initial [Finite ι] (d : ι → ℕ) (hd : ∀ i, d i ≠ 0)
    (S : Submodule k (MvPolynomial ι k)) (hS : WeightedComponentsClosed d S) :
    GradedHilbert.componentMass (MvPolynomial.weightedHomogeneousSubmodule k d) S =
      ∑' a : m.initialExponents S, (2 : ℝ≥0∞)⁻¹ ^ Finsupp.weight d a.1 := by
  classical
  rw [GradedHilbert.componentMass, ← ENNReal.tsum_fiberwise
    (fun a : m.initialExponents S => (2 : ℝ≥0∞)⁻¹ ^ Finsupp.weight d a.1)
    (fun a => Finsupp.weight d a.1)]
  apply tsum_congr
  intro j
  let F := {a : m.initialExponents S // Finsupp.weight d a.1 = j}
  have hfinite : (m.initialExponents S ∩ {a | Finsupp.weight d a = j}).Finite :=
    (Finsupp.finite_of_nat_weight_eq d hd j).subset (fun _ h => h.2)
  have : Finite ↥(m.initialExponents S ∩ {a | Finsupp.weight d a = j}) := hfinite.to_subtype
  have : Finite F := Finite.of_equiv _ (initialWeightFiberEquiv m d S j).symm
  have hcard : Nat.card F =
      Module.finrank k
        (GradedHilbert.piece (MvPolynomial.weightedHomogeneousSubmodule k d) S j) := by
    rw [Nat.card_congr (initialWeightFiberEquiv m d S j), Nat.card_coe_set_eq,
      ncard_initialExponents_weight m d hd S hS j]
  change (2 : ℝ≥0∞)⁻¹ ^ j * _ = ∑' a : F, (2 : ℝ≥0∞)⁻¹ ^ Finsupp.weight d a.1.1
  calc
    _ = (Nat.card F : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ j := by rw [hcard, mul_comm]
    _ = ∑' _ : F, (2 : ℝ≥0∞)⁻¹ ^ j := by
      rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard]
      simp
    _ = _ := tsum_congr (fun a => by rw [a.2])

end

end MonomialOrder
