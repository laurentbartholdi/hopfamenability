/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight

/-! # Leading exponents of a surviving partial derivative -/

namespace MonomialOrder

variable {k ι : Type*} [Field k] [CharZero k]

/-- If a leading monomial survives differentiation, it remains the leading
monomial after subtracting one from that coordinate. Characteristic zero
is used exactly to ensure that its multiplicity remains nonzero. -/
theorem pderiv_ne_zero_and_degree (m : MonomialOrder ι) (p : MvPolynomial ι k)
    (hp : p ≠ 0) (i : ι) (hi : m.degree p i ≠ 0) :
    MvPolynomial.pderiv i p ≠ 0 ∧
      m.degree (MvPolynomial.pderiv i p) = m.degree p - Finsupp.single i 1 := by
  classical
  let a : ι →₀ ℕ := m.degree p
  have hcancel : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
    Finsupp.sub_add_single_one_cancel hi
  have hcoord : (a - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = a i := by
    simpa using congrArg (fun x : ι →₀ ℕ => x i) hcancel
  have hcast : ((a - Finsupp.single i 1 : ι →₀ ℕ) i : k) + 1 = (a i : k) := by
    exact_mod_cast hcoord
  have hcoeff : (MvPolynomial.pderiv i p).coeff (a - Finsupp.single i 1) ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv, hcancel, hcast]
    exact mul_ne_zero (m.coeff_degree_ne_zero_iff.mpr hp) (Nat.cast_ne_zero.mpr hi)
  have hmem := MvPolynomial.mem_support_iff.mpr hcoeff
  have hne : MvPolynomial.pderiv i p ≠ 0 := by
    intro hz
    rw [hz, MvPolynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  refine ⟨hne, m.toSyn.injective ?_⟩
  apply le_antisymm
  · apply m.degree_le_iff.mpr
    intro b hb
    have hbcoeff := MvPolynomial.mem_support_iff.mp hb
    rw [MvPolynomial.coeff_pderiv] at hbcoeff
    have hbmem : b + Finsupp.single i 1 ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hbcoeff)
    have hle := m.le_degree hbmem
    apply (add_le_add_iff_right (m.toSyn (Finsupp.single i 1))).mp
    rw [← map_add, ← map_add]
    change m.toSyn (b + Finsupp.single i 1) ≤
      m.toSyn (a - Finsupp.single i 1 + Finsupp.single i 1)
    rw [hcancel]
    exact hle
  · exact m.le_degree hmem

end MonomialOrder

namespace Finsupp

/-- Unit downward steps suffice for downward closure in exponent space. -/
theorem isLowerSet_of_sub_single {ι : Type*} (S : Set (ι →₀ ℕ))
    (hS : ∀ a ∈ S, ∀ i, a i ≠ 0 → a - single i 1 ∈ S) : IsLowerSet S := by
  classical
  intro b a hab hb
  have H : ∀ n : ℕ, ∀ b : ι →₀ ℕ, b.degree = n → a ≤ b → b ∈ S → a ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro b hbn hab hb
        by_cases heq : a = b
        · simpa only [heq] using hb
        have hcoord : ∃ i, a i < b i := by
          by_contra! h
          apply heq
          ext i
          exact (hab i).antisymm (h i)
        obtain ⟨i, hi⟩ := hcoord
        have hbi : b i ≠ 0 := by omega
        have hcancel := Finsupp.sub_add_single_one_cancel hbi
        have hdegree : (b - single i 1).degree + 1 = b.degree := by
          simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hcancel
        have hle : a ≤ b - single i 1 := by
          intro j
          by_cases hji : j = i
          · subst j
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] using hab j
        exact ih (b - single i 1).degree (by omega) _ rfl hle (hS b hb i hbi)
  exact H b.degree b rfl hab hb

/-- Unit upward steps suffice for upward closure in exponent space. -/
theorem isUpperSet_of_add_single {ι : Type*} (S : Set (ι →₀ ℕ))
    (hS : ∀ a ∈ S, ∀ i, a + single i 1 ∈ S) : IsUpperSet S := by
  classical
  have hc : IsLowerSet Sᶜ := isLowerSet_of_sub_single Sᶜ (by
    intro a ha i hi hsub
    have hmem := hS (a - single i 1) hsub i
    rw [Finsupp.sub_add_single_one_cancel hi] at hmem
    exact ha hmem)
  simpa only [compl_compl] using hc.compl

end Finsupp
