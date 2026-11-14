/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Main

/-!
# Regression checks for the proved Engel foundations

These examples test the support lemmas. They are not manuscript conformance
checks: the constructed Lie algebra and its main endpoints are still missing.
-/

open scoped ENNReal

namespace HopfAmenability.NonamenableEngel.Tests

-- The ordinary UEA, with a two-sided associative relator ideal.
noncomputable example (R : Set (FreeLieAlgebra ℚ (Fin 4))) :
    UniversalEnvelopingAlgebra ℚ
      (FreeLieAlgebra ℚ (Fin 4) ⧸ FreeLieAlgebra.relatorIdeal R) ≃ₐ[ℚ]
        FreeLieAlgebra.PresentedAssociative R := FreeLieAlgebra.presentationEquiv R

example (f : FreeAlgebra ℚ (Fin 4)) :
    algebraMap ℚ (FreeAlgebra ℚ (Fin 4)) (FreeAlgebra.constantTerm f) +
      ∑ i : Fin 4, FreeAlgebra.ι ℚ i * FreeAlgebra.firstLetter i f = f :=
  FreeAlgebra.firstLetter_reconstruct f

example (a r b : FreeAlgebra ℚ (Fin 4)) (i : Fin 4) (hr : FreeAlgebra.constantTerm r = 0) :
    FreeAlgebra.firstLetter i (a * r * b) = FreeAlgebra.firstLetter i a * r * b +
      FreeAlgebra.constantTerm a • (FreeAlgebra.firstLetter i r * b) :=
  FreeAlgebra.firstLetter_mul_relator_mul i a r b hr

-- Relations hold before the map to a further quotient `B`.
example {H B : Type*} [Ring H] [Algebra ℚ H] [Ring B] [Algebra ℚ B]
    (q : FreeAlgebra ℚ (Fin 4) →ₐ[ℚ] H) (hq : Function.Surjective q) (π : H →ₐ[ℚ] B)
    (R : Set (FreeAlgebra ℚ (Fin 4))) (hR : ∀ r ∈ R, FreeAlgebra.constantTerm r = 0)
    (hker : TwoSidedIdeal.ker q = TwoSidedIdeal.span R) (c : Fin 4 → H)
    (hc : ∑ i, q (FreeAlgebra.ι ℚ i) * c i = 0) :
    (fun i => π (c i)) ∈ FreeAlgebra.derivativeRightModule (π.comp q) R :=
  FreeAlgebra.relationVector_mem_derivativeRightModule q hq π R hR hker c hc

example {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
    (G : ℕ → Submodule k H) [DirectSum.Decomposition G]
    [∀ j, FiniteDimensional k (G j)]
    (xs : List H)
    (hxs : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (E : Submodule k H) [FiniteDimensional k E] (m : ℕ) (hE : E ≤ G m)
    (hexpand : (7 / 4 : ℝ) * GradedHilbert.realMass G E ≤
      GradedHilbert.realMass G (primitiveHull xs E)) :
    3 * Module.finrank k E ≤ 2 * Module.finrank k (primitiveProducts xs E) :=
  homogeneous_expansion_of_weighted G xs hxs E hE hexpand

-- The weighted transfer theorem discharges all primitive kernels and coarea.
example {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (G : ℕ → Submodule k H) [DirectSum.Decomposition G]
    [∀ j, FiniteDimensional k (G j)] (xs : List H)
    (hxs : ∀ x ∈ xs, Bialgebra.IsPrimitiveElem k x)
    (hxsdeg : ∀ x ∈ xs, GradedHilbert.RaisesDegree G G 1 (LinearMap.mulLeft k x))
    (A B : Submodule k H) [FiniteDimensional k A] [FiniteDimensional k B]
    (hA : A.IsHomogeneous G) (hB : B.IsHomogeneous G)
    (hAB : primitiveHull xs A ≤ B) (hAcoal : IsSubcoalgebra A) (hBcoal : IsSubcoalgebra B)
    (E : Submodule k H) [FiniteDimensional k E] (hEA : E ≤ A) (hE : E.IsHomogeneous G)
    (hexpand : ∀ (C : Submodule k H) [FiniteDimensional k C],
      C ≤ A → IsSubcoalgebra C → C.IsHomogeneous G →
      (7 / 4 : ℝ) * GradedHilbert.realMass G C ≤ GradedHilbert.realMass G (primitiveHull xs C)) :
    (7 / 4 : ℝ) * GradedHilbert.realMass G E ≤ GradedHilbert.realMass G (primitiveHull xs E) :=
  weighted_graded_subspace_expansion_of_subcoalgebras G xs hxs hxsdeg A B hA hB hAB
    E hEA hE hAcoal hBcoal (7 / 4) hexpand

-- At parameter one the largest maximizer can be the whole nonzero space.
example {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
    (𝓛 : AdmissibleFamily k V) (htop : 𝓛.admissible ⊤)
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (hE : (⊤ : Submodule k V).IsHomogeneous G) :
    GradedHilbert.weightedDensitySubspace G 𝓛 hhom ⊤ hE 1 = ⊤ := by
  apply top_unique
  apply (GradedHilbert.weightedDensitySubspace_isLargestMaximizer G 𝓛 hhom ⊤ hE 1).2
  refine ⟨htop, ?_⟩
  intro D _
  simp only [GradedHilbert.weightedScore, top_inf_eq, one_mul, sub_self, le_refl]

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
    (𝓛 : AdmissibleFamily k V)
    (hhom : ∀ C, 𝓛.admissible C → C.IsHomogeneous G)
    (E : Submodule k V) (hE : E.IsHomogeneous G)
    (hA : ∃ A : Submodule k V, 𝓛.admissible A ∧ E ≤ A) :
    ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧
      (∀ i < N, t i < t (i + 1)) ∧
      ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
        GradedHilbert.realMass G
          (GradedHilbert.weightedDensitySubspace G 𝓛 hhom E hE ((t i + t (i + 1)) / 2)) =
        GradedHilbert.realMass G E :=
  GradedHilbert.exists_weighted_coarea G 𝓛 hhom E hE hA

example {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (x : H) (hx : Bialgebra.IsPrimitiveElem k x) (C V : Submodule k H)
    (hCV : C ≤ V) (hC : IsSubcoalgebra C) (hV : IsSubcoalgebra V) :
    IsSubcoalgebra (C ⊓ V.comap (LinearMap.mulLeft k x)) := by
  have heq : primitiveKernel x C V = C ⊓ V.comap (LinearMap.mulLeft k x) := by
    ext c
    simp only [mem_primitiveKernel, Submodule.mem_inf, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  rw [← heq]
  exact primitiveKernel_isSubcoalgebra x hx C V hCV hC hV

-- One pivot for the line spanned by `1 + X`, although its support has two terms.
example :
    (MonomialOrder.degLex.initialExponents
      (ℚ ∙ (1 + MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ))).ncard = 1 := by
  rw [(MonomialOrder.degLex.finite_initialExponents_and_ncard _).2]
  apply finrank_span_singleton
  intro h
  have := congrArg (MvPolynomial.constantCoeff) h
  norm_num at this

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (G : ℕ → Submodule k V) [∀ j, FiniteDimensional k (G j)]
    (C : Submodule k V) (r : ℕ) :
    GradedVector.mass G (GradedVector.power C r) =
      r * GradedHilbert.componentMass G C :=
  GradedVector.mass_power G C r

example {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (G : ℕ → Submodule k V) (D : Submodule k (Fin 0 → V)) :
    GradedVector.mass G D = 0 := GradedVector.mass_zero G D

-- A degree-one map halves the mass after subtracting its actual kernel.
example {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
    [∀ j, FiniteDimensional k (G j)]
    (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
    (f : V →ₗ[k] W) (hf : GradedHilbert.RaisesDegree G H 1 f)
    (S : Submodule k V) [FiniteDimensional k S] (hS : S.IsHomogeneous G) :
    GradedHilbert.componentMass H (S.map f) = (2 : ℝ≥0∞)⁻¹ *
      (GradedHilbert.componentMass G S -
        GradedHilbert.componentMass G (S ⊓ LinearMap.ker f)) := by
  simpa only [pow_one] using GradedHilbert.componentMass_map_shift G H f hf hS

example {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    {n r : ℕ} (b : Module.Basis (Fin n) k L) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (D : Submodule (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ
      (Fin r → UniversalEnvelopingAlgebra k L))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : IsSubcoalgebra C)
    (hD : GradedVector.ComponentsClosed
      (UniversalEnvelopingAlgebra.pbwComponent b d) (D.restrictScalars k))
    (hChom : UniversalEnvelopingAlgebra.PBWComponentsClosed b d C) :
    GradedVector.mass (UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d)
        (D.restrictScalars k ⊓ GradedVector.power C r) ≤
      (GradedVector.mass (UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d)
          (D.restrictScalars k) / UniversalEnvelopingAlgebra.pbwHilbertMass b d ⊤) *
        UniversalEnvelopingAlgebra.pbwHilbertMass b d C :=
  UniversalEnvelopingAlgebra.weighted_pbw_submodule_subcoalgebra_density b d hd D C hC hD hChom

-- The zero-dimensional Lie algebra has partition function one.
example {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (b : Module.Basis (Fin 0) k L) (d : Fin 0 → ℕ) :
    UniversalEnvelopingAlgebra.pbwHilbertMass b d ⊤ = 1 := by
  rw [UniversalEnvelopingAlgebra.pbwHilbertMass_top_eq_product b d (fun i => Fin.elim0 i)]
  simp

example {k ι : Type*} [Field k] (m : MonomialOrder ι)
    (S : Submodule k (MvPolynomial ι k)) [FiniteDimensional k S] :
    (m.initialExponents S).Finite ∧ (m.initialExponents S).ncard = Module.finrank k S :=
  m.finite_initialExponents_and_ncard S

example {k : Type*} [Field k] {n : ℕ} (m : MonomialOrder (Fin n))
    (d : Fin n → ℕ) (hd : ∀ i, d i ≠ 0) (S : Submodule k (MvPolynomial (Fin n) k))
    (hS : MonomialOrder.WeightedComponentsClosed d S) :
    GradedHilbert.componentMass (MvPolynomial.weightedHomogeneousSubmodule k d) S =
      ∑' a : m.initialExponents S, (2 : ℝ≥0∞)⁻¹ ^ Finsupp.weight d a.1 :=
  m.componentMass_eq_tsum_initial d hd S hS

example {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] {n : ℕ}
    (b : Module.Basis (Fin n) k L) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (J : Submodule (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ (UniversalEnvelopingAlgebra k L))
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : IsSubcoalgebra C)
    (hJhom : UniversalEnvelopingAlgebra.PBWComponentsClosed b d (J.restrictScalars k))
    (hChom : UniversalEnvelopingAlgebra.PBWComponentsClosed b d C) :
    UniversalEnvelopingAlgebra.pbwHilbertMass b d (J.restrictScalars k ⊓ C) ≤
      (UniversalEnvelopingAlgebra.pbwHilbertMass b d (J.restrictScalars k) /
        UniversalEnvelopingAlgebra.pbwHilbertMass b d ⊤) *
          UniversalEnvelopingAlgebra.pbwHilbertMass b d C :=
  UniversalEnvelopingAlgebra.weighted_pbw_rightIdeal_subcoalgebra_density b d hd J C hC hJhom hChom

example : engelExponent 0 = 4 := engelExponent_zero
example : engelExponent 1 = 9 := engelExponent_one
example : engelExponent 2 = 13 := engelExponent_two

example (n : ℕ) :
    Fintype.card (StageMultiindex n) = (engelExponent n + n).choose n :=
  card_stageMultiindex n

example (d : RelatorLabel → ℕ) (hd : ∀ r, 1 + engelExponent r.1 ≤ d r)
    (s : Finset RelatorLabel) : ∑ r ∈ s, (1 / 2 : ℝ) ^ (d r - 1) ≤ 1 / 2 :=
  finite_degree_budget d hd s

example : HasSum (fun _ : Fin 0 → ℕ => (1 : ℝ)) 1 := by
  exact hasSum_unique _

example : HasSum (fun a : Fin 1 → ℕ => (1 / 2 : ℝ) ^ (∑ i, a i)) 2 := by
  simpa only [one_mul, Fin.prod_univ_one, pow_one,
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
    ProductMeasureCorrelation.hasSum_weightedExponents
    (fun _ : Fin 1 => 1) (by simp)

example (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * a n) =
      (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * a n := by
  simpa only [pow_one] using GradedHilbert.shifted_mass a 1

example {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
    (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
    (S : Submodule k V) (m : ℕ) (f : V →ₗ[k] W) (hf : Function.Injective f)
    (hS : S ≤ G m) (him : S.map f ≤ H (m + 1)) :
    GradedHilbert.componentMass H (S.map f) =
      (2 : ℝ≥0∞)⁻¹ * GradedHilbert.componentMass G S := by
  simpa only [pow_one] using GradedHilbert.componentMass_map_shift_of_le G H f hf hS him

example : (2 : ℚ) * (7 / 4 - 1) = 3 / 2 := by norm_num

example {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (hL : ∀ a b : L, ∃ n : ℕ, ((fun z => ⁅a, z⁆)^[n]) b = 0)
    (f : FreeLieAlgebra k (Fin 2) →ₗ⁅k⁆ L) : ¬ Function.Injective f :=
  FreeLieAlgebra.not_injective_of_ad_locallyNilpotent k hL f

example {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
    (b : Module.Basis ι k L) (i : ι) (a : ι →₀ ℕ) :
    UniversalEnvelopingAlgebra.letterContraction b i
        (UniversalEnvelopingAlgebra.exponentMonomialBasis b a) =
      a i • UniversalEnvelopingAlgebra.exponentMonomialBasis b (a - Finsupp.single i 1) :=
  UniversalEnvelopingAlgebra.letterContraction_exponent b i a

example {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) (m : MonomialOrder ι)
    (C : Submodule k (UniversalEnvelopingAlgebra k L)) (hC : IsSubcoalgebra C) :
    IsLowerSet (UniversalEnvelopingAlgebra.leadingExponents b m C) :=
  UniversalEnvelopingAlgebra.leadingExponents_isLowerSet b m hC

example {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
    (b : Module.Basis ι k L) (i : ι) :
    UniversalEnvelopingAlgebra.letterContraction b i
      (UniversalEnvelopingAlgebra.exponentMonomialBasis b 0) = 0 := by
  simp only [UniversalEnvelopingAlgebra.letterContraction_exponent,
    Finsupp.coe_zero, Pi.zero_apply, zero_nsmul]

example : FreeLieAlgebra.wordGrading ℚ (Fin 4) 0 = ⊥ :=
  FreeLieAlgebra.wordGrading_zero

example (n : ℕ) :
    FiniteDimensional ℚ (FreeLieAlgebra.wordGrading ℚ (Fin 4) n) := inferInstance

example (d : ℕ) : FiniteDimensional ℚ
    (LieIdeal.truncation (FreeLieAlgebra.wordGrading ℚ (Fin 4)) d) := inferInstance

example (d n : ℕ) (hn : n < d) : Set.InjOn
    (HopfAmenability.LieIdeal.quotientMkLieHom
      (LieIdeal.degreeGE (FreeLieAlgebra.wordGrading ℚ (Fin 4)) d))
    (FreeLieAlgebra.wordGrading ℚ (Fin 4) n) :=
  LieIdeal.truncation_injOn_piece _ hn

example (R : Set (FreeLieAlgebra ℚ (Fin 4)))
    (hR : ∀ r ∈ R, ∃ n, 2 ≤ n ∧ r ∈ FreeLieAlgebra.wordGrading ℚ (Fin 4) n) :
    LinearIndependent ℚ (fun i : Fin 4 =>
      HopfAmenability.LieIdeal.quotientMkLieHom (FreeLieAlgebra.relatorIdeal R)
        (FreeLieAlgebra.of ℚ i)) :=
  FreeLieAlgebra.quotient_generators_linearIndependent R hR

example (i : Fin 4) (n : ℕ) :
    (FreeAlgebra.wordGrading ℚ (Fin 4) (n + 1)).map (FreeAlgebra.firstLetter i) ≤
      FreeAlgebra.wordGrading ℚ (Fin 4) n :=
  FreeAlgebra.firstLetter_map_wordGrading i n

noncomputable example (R : Set (FreeLieAlgebra ℚ (Fin 4)))
    (hR : ∀ r ∈ R, ∃ n, r ∈ FreeLieAlgebra.wordGrading ℚ (Fin 4) n) :
    GradedAlgebra (FreeLieAlgebra.envelopingWordGrading R) :=
  FreeLieAlgebra.envelopingWordGradedAlgebra R hR

example {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] {n : ℕ}
    (G : ℕ → Submodule k (UniversalEnvelopingAlgebra k L)) [GradedAlgebra G]
    (b : Module.Basis (Fin n) k L) (d : Fin n → ℕ)
    (hb : ∀ i, UniversalEnvelopingAlgebra.ι k (b i) ∈ G (d i)) :
    UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule b d = G :=
  UniversalEnvelopingAlgebra.pbwHomogeneousSubmodule_eq_intrinsic G b d hb

example {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (G : ℕ → Submodule k (UniversalEnvelopingAlgebra k L)) [GradedAlgebra G]
    (J : ℕ → Submodule k L) [GradedLieAlgebra J]
    (hι : ∀ n x, x ∈ J n → UniversalEnvelopingAlgebra.ι k x ∈ G n)
    (d n : ℕ) (hn : n < d) :
    Set.InjOn (UniversalEnvelopingAlgebra.quotientMap (LieIdeal.degreeGE J d)) (G n) :=
  UniversalEnvelopingAlgebra.truncationMap_injOn_piece G J hι hn

example {k A : Type*} [Field k] [Ring A] [Algebra k A] {r : ℕ}
    (G : ℕ → Submodule k A) [GradedAlgebra G] [∀ n, FiniteDimensional k (G n)]
    {ι : Type*} (v : ι → Fin r → A) (d : ι → ℕ) (hv : ∀ j i, v j i ∈ G (d j))
    (s : Finset ι) :
    letI := GradedVector.powerDecomposition G r
    let D := (Submodule.span Aᵐᵒᵖ (v '' (s : Set ι))).restrictScalars k
    D.IsHomogeneous (GradedVector.powerGrading G r) ∧
      GradedVector.mass G D ≤ (∑ j ∈ s, (2 : ℝ≥0∞)⁻¹ ^ d j) *
        GradedHilbert.componentMass G ⊤ :=
  GradedVector.finite_rightSpan_mass_le G v d hv s

example {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (G : ℕ → Submodule k A) [GradedAlgebra G] [∀ n, FiniteDimensional k (G n)]
    (x : Fin 4 → A) (hx : ∀ i, x i ∈ G 1)
    (C : Submodule k A) [FiniteDimensional k C] (hC : C.IsHomogeneous G)
    (hZ : GradedVector.mass G
      (GradedVector.power C 4 ⊓ (GradedVector.leftProductMap x).ker) ≤
        (2 : ℝ≥0∞)⁻¹ * GradedHilbert.componentMass G C) :
    (7 / 4 : ℝ) * GradedHilbert.realMass G C ≤
      GradedHilbert.realMass G
        ((GradedVector.power C 4).map (GradedVector.leftProductMap x)) :=
  GradedVector.four_generator_expansion_of_kernel_bound G x hx C hC hZ

end HopfAmenability.NonamenableEngel.Tests
