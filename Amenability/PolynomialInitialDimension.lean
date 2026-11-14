/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Card

/-!
# Dimension of a space of leading monomials

For a finite-dimensional polynomial subspace, the number of attainable
leading exponents is its dimension. The proof removes the largest pivot
by taking a coefficient kernel; it does not identify pivots with supports.
-/

namespace MonomialOrder

noncomputable section

variable {k ι : Type*} [Field k] (m : MonomialOrder ι)

/-- Exponents attained as leading exponents of nonzero elements. -/
def initialExponents (S : Submodule k (MvPolynomial ι k)) : Set (ι →₀ ℕ) :=
  {a | ∃ p ∈ S, p ≠ 0 ∧ m.degree p = a}

@[simp]
theorem initialExponents_bot : initialExponents m (⊥ : Submodule k (MvPolynomial ι k)) = ∅ := by
  ext a
  simp [initialExponents]

@[simp]
theorem initialExponents_top :
    initialExponents m (⊤ : Submodule k (MvPolynomial ι k)) = Set.univ := by
  classical
  ext a
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨MvPolynomial.monomial a 1, Submodule.mem_top, ?_, ?_⟩
    · exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
    · simp only [degree_monomial, one_ne_zero, ite_false]

theorem initialExponents_inf_subset (S T : Submodule k (MvPolynomial ι k)) :
    initialExponents m (S ⊓ T) ⊆ initialExponents m S ∩ initialExponents m T := by
  rintro a ⟨p, hp, hpne, hpa⟩
  exact ⟨⟨p, hp.1, hpne, hpa⟩, ⟨p, hp.2, hpne, hpa⟩⟩

/-- Polynomials bounded by one monomial in the chosen monomial order. -/
def degreeBound (a : ι →₀ ℕ) : Submodule k (MvPolynomial ι k) where
  carrier := {p | m.toSyn (m.degree p) ≤ m.toSyn a}
  zero_mem' := by
    change m.toSyn (m.degree (0 : MvPolynomial ι k)) ≤ m.toSyn a
    rw [degree_zero, map_zero]
    exact bot_le
  add_mem' hp hq := m.degree_add_le.trans (sup_le hp hq)
  smul_mem' _ _ hp := m.degree_smul_le.trans hp

/-- A nonzero finite-dimensional subspace has a largest attainable leading
exponent. Bounds on the basis extend to the whole subspace by linearity. -/
theorem exists_max_initial (S : Submodule k (MvPolynomial ι k))
    [FiniteDimensional k S] (hS : S ≠ ⊥) :
    ∃ p ∈ S, p ≠ 0 ∧ ∀ q ∈ S, m.toSyn (m.degree q) ≤ m.toSyn (m.degree p) := by
  classical
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  have hdim : 0 < Module.finrank k S := Module.finrank_pos
  let b := Module.finBasis k S
  have hidx : (Finset.univ : Finset (Fin (Module.finrank k S))).Nonempty :=
    ⟨⟨0, hdim⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => m.toSyn (m.degree (b j : MvPolynomial ι k))) hidx
  refine ⟨b i, (b i).2, ?_, ?_⟩
  · intro hz
    exact b.ne_zero i (Subtype.ext hz)
  · have htop : (⊤ : Submodule k S) ≤
        (degreeBound m (m.degree (b i : MvPolynomial ι k))).comap S.subtype := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hi j (Finset.mem_univ _)
    intro q hq
    exact htop (show (⟨q, hq⟩ : S) ∈ ⊤ from trivial)

/-- The coefficient kernel, inside the domain, agrees with the corresponding
intersection in the ambient polynomial vector space. -/
def coefficientKernelEquiv (S : Submodule k (MvPolynomial ι k)) (a : ι →₀ ℕ) :
    LinearMap.ker ((MvPolynomial.lcoeff k a).comp S.subtype) ≃ₗ[k]
      ↥(S ⊓ LinearMap.ker (MvPolynomial.lcoeff k a)) where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem not_mem_initialExponents_inf_ker (S : Submodule k (MvPolynomial ι k)) (a : ι →₀ ℕ) :
    a ∉ initialExponents m (S ⊓ LinearMap.ker (MvPolynomial.lcoeff k a)) := by
  rintro ⟨p, hp, hpne, hpa⟩
  have hcoeff := m.coeff_degree_ne_zero_iff.mpr hpne
  rw [hpa] at hcoeff
  exact hcoeff hp.2

/-- Passing to a largest-pivot coefficient kernel removes exactly that pivot. -/
theorem initialExponents_eq_insert (S : Submodule k (MvPolynomial ι k))
    {a : ι →₀ ℕ} (ha : a ∈ initialExponents m S)
    (hmax : ∀ p ∈ S, m.toSyn (m.degree p) ≤ m.toSyn a) :
    initialExponents m S =
      insert a (initialExponents m (S ⊓ LinearMap.ker (MvPolynomial.lcoeff k a))) := by
  classical
  ext b
  constructor
  · rintro ⟨p, hp, hpne, hpb⟩
    by_cases hba : b = a
    · exact Set.mem_insert_iff.mpr (Or.inl hba)
    · apply Set.mem_insert_of_mem
      refine ⟨p, ⟨hp, ?_⟩, hpne, hpb⟩
      apply m.coeff_eq_zero_of_lt
      exact lt_of_le_of_ne (hmax p hp)
        (fun h => hba (hpb.symm.trans (m.toSyn.injective h)))
  · rintro (rfl | ⟨p, hp, hpne, hpb⟩)
    · exact ha
    · exact ⟨p, hp.1, hpne, hpb⟩

/-- The number of pivot exponents is the dimension of the subspace.
Finiteness of the pivot set is proved simultaneously, rather than assumed. -/
theorem finite_initialExponents_and_ncard (S : Submodule k (MvPolynomial ι k))
    [FiniteDimensional k S] :
    (initialExponents m S).Finite ∧ (initialExponents m S).ncard = Module.finrank k S := by
  classical
  suffices H : ∀ n : ℕ, ∀ S : Submodule k (MvPolynomial ι k),
      ∀ [FiniteDimensional k S], Module.finrank k S = n →
        (initialExponents m S).Finite ∧ (initialExponents m S).ncard = Module.finrank k S from
    H _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S inst hdim
      by_cases hS : S = ⊥
      · subst S
        simp
      obtain ⟨p, hp, hpne, hmax⟩ := exists_max_initial m S hS
      let a := m.degree p
      let f : S →ₗ[k] k := (MvPolynomial.lcoeff k a).comp S.subtype
      let K := S ⊓ LinearMap.ker (MvPolynomial.lcoeff k a)
      have hf : f ≠ 0 := by
        intro hz
        have hval := LinearMap.congr_fun hz ⟨p, hp⟩
        exact (m.coeff_degree_ne_zero_iff.mpr hpne) hval
      have hrank : Module.finrank k K + 1 = Module.finrank k S := by
        have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
        rwa [(coefficientKernelEquiv S a).finrank_eq] at h
      have hlt : Module.finrank k K < n := by omega
      obtain ⟨hKfinite, hKcard⟩ := ih _ hlt K rfl
      have hset : initialExponents m S = insert a (initialExponents m K) :=
        initialExponents_eq_insert m S ⟨p, hp, hpne, rfl⟩ hmax
      rw [hset]
      refine ⟨hKfinite.insert a, ?_⟩
      rw [Set.ncard_insert_of_notMem (not_mem_initialExponents_inf_ker m S a) hKfinite, hKcard]
      exact hrank

end

end MonomialOrder
