/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.PBWInitialRightIdeal
import Amenability.GradingBasis
import Amenability.WeightedPolynomialDensity
import Amenability.GradedVectorMass
import Amenability.GradingTransport

/-!
# Finite-rank weighted PBW subcoalgebra density

The right ideal is an actual module over the opposite enveloping algebra.
The weighted homogeneous pieces and their mass are subspaces of the actual
UEA, transported from the polynomial vector space by the ordered PBW basis.
No algebra equivalence with a polynomial algebra is used.
-/

open Module
open scoped ENNReal

namespace UniversalEnvelopingAlgebra

noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] {n : ℕ}

/-- The vector-space homogeneous pieces of an intrinsically weighted PBW basis. -/
def pbwHomogeneousSubmodule (b : Basis (Fin n) k L) (d : Fin n → ℕ) (j : ℕ) :
    Submodule k (UniversalEnvelopingAlgebra k L) :=
  (MvPolynomial.weightedHomogeneousSubmodule k d j).comap (pbwSymbol b).toLinearMap

/-- The weighted PBW pieces form an actual direct-sum decomposition. -/
@[instance_reducible]
def pbwDecomposition (b : Basis (Fin n) k L) (d : Fin n → ℕ) :
    DirectSum.Decomposition (pbwHomogeneousSubmodule b d) := by
  letI := MvPolynomial.weightedDecomposition k d
  exact DirectSum.comapDecomposition (pbwSymbol b) (MvPolynomial.weightedHomogeneousSubmodule k d)

/-- Weighted dimension of the actual homogeneous component intersections. -/
def pbwHilbertMass (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) : ℝ≥0∞ :=
  GradedHilbert.componentMass (pbwHomogeneousSubmodule b d) S

/-- Homogeneity expressed through the actual PBW component projections. -/
def PBWComponentsClosed (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) : Prop :=
  MonomialOrder.WeightedComponentsClosed d (S.map (pbwSymbol b).toLinearMap)

/-- The actual homogeneous component projection in the PBW vector grading. -/
def pbwComponent (b : Basis (Fin n) k L) (d : Fin n → ℕ) (j : ℕ) :
    UniversalEnvelopingAlgebra k L →ₗ[k] UniversalEnvelopingAlgebra k L :=
  (pbwSymbol b).symm.toLinearMap.comp
    ((MvPolynomial.weightedHomogeneousComponent d j).comp (pbwSymbol b).toLinearMap)

theorem pbwSymbol_component (b : Basis (Fin n) k L) (d : Fin n → ℕ) (j : ℕ)
    (x : UniversalEnvelopingAlgebra k L) :
    pbwSymbol b (pbwComponent b d j x) =
      MvPolynomial.weightedHomogeneousComponent d j (pbwSymbol b x) := by
  simp only [pbwComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

theorem pbwDecomposition_component (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (x : UniversalEnvelopingAlgebra k L) (j : ℕ) :
    letI := pbwDecomposition b d
    (DirectSum.decompose (pbwHomogeneousSubmodule b d) x j : UniversalEnvelopingAlgebra k L) =
      pbwComponent b d j x := by
  let := MvPolynomial.weightedDecomposition k d
  change (pbwSymbol b).symm
      (DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule k d) (pbwSymbol b x) j) = _
  unfold pbwComponent
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 1
  exact MvPolynomial.weightedDecomposition.decompose'_apply k d (pbwSymbol b x) j

/-- Projection is independent of the chosen decomposition instance. This
also applies when the PBW pieces carry an independently constructed algebra grading. -/
theorem componentProjection_pbw (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    [inst : DirectSum.Decomposition (pbwHomogeneousSubmodule b d)] (j : ℕ) :
    GradedHilbert.componentProjection (pbwHomogeneousSubmodule b d) j = pbwComponent b d j := by
  have he : inst = pbwDecomposition b d := Subsingleton.elim _ _
  subst inst
  apply LinearMap.ext
  intro x
  exact pbwDecomposition_component b d x j

theorem pbwComponent_mem (b : Basis (Fin n) k L) (d : Fin n → ℕ) (j : ℕ)
    (x : UniversalEnvelopingAlgebra k L) :
    pbwComponent b d j x ∈ pbwHomogeneousSubmodule b d j := by
  change pbwSymbol b (pbwComponent b d j x) ∈ MvPolynomial.weightedHomogeneousSubmodule k d j
  rw [pbwSymbol_component]
  exact MvPolynomial.weightedHomogeneousComponent_mem d (pbwSymbol b x) j

theorem pbwComponent_eq_self (b : Basis (Fin n) k L) (d : Fin n → ℕ) (j : ℕ)
    {x : UniversalEnvelopingAlgebra k L} (hx : x ∈ pbwHomogeneousSubmodule b d j) :
    pbwComponent b d j x = x := by
  apply (pbwSymbol b).injective
  rw [pbwSymbol_component]
  exact MvPolynomial.weightedHomogeneousComponent_eq_self hx

theorem pbwComponentsClosed_iff (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) :
    PBWComponentsClosed b d S ↔ ∀ j x, x ∈ S → pbwComponent b d j x ∈ S := by
  constructor
  · intro h j x hx
    obtain ⟨y, hy, hyeq⟩ := h j (pbwSymbol b x) ⟨x, hx, rfl⟩
    have heq : pbwComponent b d j x = y := by
      apply (pbwSymbol b).injective
      rw [pbwSymbol_component]
      exact hyeq.symm
    rwa [heq]
  · rintro h j p ⟨x, hx, rfl⟩
    exact ⟨pbwComponent b d j x, h j x hx, pbwSymbol_component b d j x⟩

theorem pbwComponentsClosed_iff_isHomogeneous (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) :
    letI := pbwDecomposition b d
    PBWComponentsClosed b d S ↔ S.IsHomogeneous (pbwHomogeneousSubmodule b d) := by
  let := pbwDecomposition b d
  rw [pbwComponentsClosed_iff]
  constructor
  · intro h j x hx
    rw [pbwDecomposition_component]
    exact h j x hx
  · intro h j x hx
    rw [← pbwDecomposition_component]
    exact h j hx

theorem finiteDimensional_pbwHomogeneousSubmodule (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (j : ℕ) :
    FiniteDimensional k (pbwHomogeneousSubmodule b d j) := by
  have : FiniteDimensional k (MvPolynomial.weightedHomogeneousSubmodule k d j) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (MvPolynomial.weightedHomogeneousSubmodule_fg k d (fun i => (hd i).ne') j)
  let e := LinearEquiv.ofSubmodule' (pbwSymbol b) (MvPolynomial.weightedHomogeneousSubmodule k d j)
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The symbol equivalence restricts to the actual homogeneous intersections. -/
def pbwHomogeneousPieceEquiv (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) (j : ℕ) :
    GradedHilbert.piece (pbwHomogeneousSubmodule b d) S j ≃ₗ[k]
      GradedHilbert.piece (MvPolynomial.weightedHomogeneousSubmodule k d)
        (S.map (pbwSymbol b).toLinearMap) j where
  toFun x := ⟨⟨pbwSymbol b x.1.1, x.1.2⟩, ⟨x.1.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨(pbwSymbol b).symm y.1.1, by
      change pbwSymbol b ((pbwSymbol b).symm y.1.1) ∈
        MvPolynomial.weightedHomogeneousSubmodule k d j
      rw [LinearEquiv.apply_symm_apply]
      exact y.1.2⟩, by
        obtain ⟨x, hx, hxy⟩ := y.2
        change (pbwSymbol b).symm y.1.1 ∈ S
        have heq : pbwSymbol b x = y.1.1 := hxy
        rw [← heq, LinearEquiv.symm_apply_apply]
        exact hx⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (pbwSymbol b) x.1.1 y.1.1
  map_smul' a x := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (pbwSymbol b) a x.1.1
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact LinearEquiv.symm_apply_apply (pbwSymbol b) x.1.1
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact LinearEquiv.apply_symm_apply (pbwSymbol b) y.1.1

/-- PBW mass agrees with polynomial mass because the homogeneous intersections
are linearly equivalent, not because the product is commutative. -/
theorem pbwHilbertMass_eq_polynomialMass (b : Basis (Fin n) k L) (d : Fin n → ℕ)
    (S : Submodule k (UniversalEnvelopingAlgebra k L)) :
    pbwHilbertMass b d S =
      WeightedPolynomialDensity.mass d (S.map (pbwSymbol b).toLinearMap) := by
  unfold pbwHilbertMass WeightedPolynomialDensity.mass GradedHilbert.componentMass
  apply tsum_congr
  intro j
  rw [(pbwHomogeneousPieceEquiv b d S j).finrank_eq]

/-- The finite PBW Hilbert partition function, with the empty basis included. -/
theorem pbwHilbertMass_top_eq_product (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L)) =
      ENNReal.ofReal (∏ i, (1 - (1 / 2 : ℝ) ^ d i)⁻¹) := by
  rw [pbwHilbertMass_eq_polynomialMass, Submodule.map_top, LinearEquiv.range,
    WeightedPolynomialDensity.mass_top_eq d MonomialOrder.degLex hd, Finset.prod_inv_distrib]
  exact (ENNReal.ofReal_inv_of_pos (WeightedPolynomialDensity.normalizer_pos d hd)).symm

/-- The ambient enveloping Hilbert mass is finite and nonzero. -/
theorem pbwHilbertMass_top_ne_zero_ne_top (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L)) ≠ 0 ∧
      pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L)) ≠ ⊤ := by
  rw [pbwHilbertMass_eq_polynomialMass, Submodule.map_top, LinearEquiv.range]
  exact ⟨WeightedPolynomialDensity.mass_top_ne_zero d MonomialOrder.degLex hd,
    WeightedPolynomialDensity.mass_top_ne_top d MonomialOrder.degLex hd⟩

variable [CharZero k]

/-- Rank-one case of the manuscript's weighted PBW density theorem.
The right ideal is genuinely a right module. The two component-closure
hypotheses assert homogeneity; all leading-set and correlation bounds are proved. -/
theorem weighted_pbw_rightIdeal_subcoalgebra_density (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (J : Submodule (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ (UniversalEnvelopingAlgebra k L))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : HopfAmenability.IsSubcoalgebra C)
    (hJhom : PBWComponentsClosed b d (J.restrictScalars k))
    (hChom : PBWComponentsClosed b d C) :
    pbwHilbertMass b d (J.restrictScalars k ⊓ C) ≤
      (pbwHilbertMass b d (J.restrictScalars k) /
        pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L))) *
          pbwHilbertMass b d C := by
  simp_rw [pbwHilbertMass_eq_polynomialMass]
  rw [Submodule.map_inf _ (pbwSymbol b).injective, Submodule.map_top, LinearEquiv.range]
  apply WeightedPolynomialDensity.mass_inf_le_ratio d MonomialOrder.degLex hd _ _ hJhom hChom
  · rw [initialExponents_pbwSymbol]
    exact leadingExponents_rightModule_isUpperSet b J
  · rw [initialExponents_pbwSymbol]
    exact leadingExponents_isLowerSet b MonomialOrder.degLex hC

/-- The full finite-rank weighted PBW submodule/subcoalgebra estimate.
The denominator is the rank-one ambient Hilbert mass, for every `r`, including zero. -/
theorem weighted_pbw_submodule_subcoalgebra_density (b : Basis (Fin n) k L)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) {r : ℕ}
    (D : Submodule (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ
      (Fin r → UniversalEnvelopingAlgebra k L))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : HopfAmenability.IsSubcoalgebra C)
    (hDhom : GradedVector.ComponentsClosed (pbwComponent b d) (D.restrictScalars k))
    (hChom : PBWComponentsClosed b d C) :
    GradedVector.mass (pbwHomogeneousSubmodule b d)
        (D.restrictScalars k ⊓ GradedVector.power C r) ≤
      (GradedVector.mass (pbwHomogeneousSubmodule b d) (D.restrictScalars k) /
        pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L))) *
          pbwHilbertMass b d C := by
  have : ∀ j, FiniteDimensional k (pbwHomogeneousSubmodule b d j) :=
    finiteDimensional_pbwHomogeneousSubmodule b d hd
  refine GradedVector.density_of_rank_one (pbwHomogeneousSubmodule b d) (pbwComponent b d)
    (pbwComponent_mem b d) (fun j x hx => pbwComponent_eq_self b d j hx) C
    ((pbwComponentsClosed_iff b d C).mp hChom)
    (pbwHilbertMass b d (⊤ : Submodule k (UniversalEnvelopingAlgebra k L))) ?_ D hDhom
  intro J hJ
  exact weighted_pbw_rightIdeal_subcoalgebra_density b d hd J C hC
    ((pbwComponentsClosed_iff b d (J.restrictScalars k)).mpr hJ) hChom

end

end UniversalEnvelopingAlgebra
