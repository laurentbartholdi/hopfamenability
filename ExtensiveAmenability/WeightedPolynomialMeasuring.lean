/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.GradingFiltrationAlgebra
public import ExtensiveAmenability.ConvolutionFunctor
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Triangular Hopf actions on weighted polynomial algebras

An algebra map into the convolution algebra is a coalgebra measuring.
Agreement to leading order on variables implies agreement to leading order
on every weighted homogeneous polynomial, in arbitrary characteristic.
-/

@[expose] public section

open Coalgebra WithConv MvPolynomial

namespace HopfAmenability

noncomputable section

variable {k A σ : Type*} [Field k] [Ring A] [HopfAlgebra k A]
variable (w : σ → ℕ)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

local notation "P" => MvPolynomial σ k
local notation "G" => weightedHomogeneousSubmodule k w

/-- Two measurings agree in degree `n`, with the second one homogeneous. -/
def MeasuringLeadingAgreement (α β : P →ₐ[k] WithConv (A →ₗ[k] P))
    (n : ℕ) (p : P) : Prop :=
  ∀ a : A, β p a ∈ G n ∧ α p a - β p a ∈ gradingFiltration G (n + 1)

variable {w}
variable {α β : MvPolynomial σ k →ₐ[k] WithConv (A →ₗ[k] MvPolynomial σ k)}

theorem measuringLeadingAgreement_zero (n : ℕ) : MeasuringLeadingAgreement w α β n 0 := by
  intro a
  simp [map_zero]

theorem measuringLeadingAgreement_C (c : k) : MeasuringLeadingAgreement w α β 0 (C c) := by
  intro a
  have hα : α (C c) a = algebraMap k P (c * Coalgebra.counit (R := k) a) := by
    rw [show C c = algebraMap k P c from rfl, AlgHom.commutes,
      LinearMap.convAlgebraMap_apply]
    simp [Algebra.smul_def]
  have hβ : β (C c) a = algebraMap k P (c * Coalgebra.counit (R := k) a) := by
    rw [show C c = algebraMap k P c from rfl, AlgHom.commutes,
      LinearMap.convAlgebraMap_apply]
    simp [Algebra.smul_def]
  rw [hα, hβ, sub_self]
  exact ⟨isWeightedHomogeneous_C w _, Submodule.zero_mem _⟩

theorem MeasuringLeadingAgreement.add {n : ℕ} {p q : P}
    (hp : MeasuringLeadingAgreement w α β n p) (hq : MeasuringLeadingAgreement w α β n q) :
    MeasuringLeadingAgreement w α β n (p + q) := by
  intro a
  simp only [map_add, LinearMap.add_apply, WithConv.ofConv_add]
  refine ⟨(G n).add_mem (hp a).1 (hq a).1, ?_⟩
  convert (gradingFiltration G (n + 1)).add_mem (hp a).2 (hq a).2 using 1
  abel

theorem MeasuringLeadingAgreement.filtered {n : ℕ} {p : P}
    (hp : MeasuringLeadingAgreement w α β n p) (a : A) : α p a ∈ gradingFiltration G n := by
  have hd := gradingFiltration_antitone G (Nat.le_succ n) (hp a).2
  have hβ := grading_mem_filtration G n ⟨_, (hp a).1⟩
  simpa only [sub_add_cancel] using (gradingFiltration G n).add_mem hd hβ

theorem MeasuringLeadingAgreement.mul {i j : ℕ} {p q : P}
    (hp : MeasuringLeadingAgreement w α β i p) (hq : MeasuringLeadingAgreement w α β j q) :
    MeasuringLeadingAgreement w α β (i + j) (p * q) := by
  intro a
  rw [map_mul α, map_mul β, (ℛ k a).convMul_apply, (ℛ k a).convMul_apply]
  constructor
  · apply (G (i + j)).sum_mem
    intro t _
    exact SetLike.mul_mem_graded (hp _).1 (hq _).1
  · rw [← Finset.sum_sub_distrib]
    apply (gradingFiltration G (i + j + 1)).sum_mem
    intro t _
    have h₁ : (α p ((ℛ k a).left t) - β p ((ℛ k a).left t)) *
        α q ((ℛ k a).right t) ∈ gradingFiltration G (i + j + 1) := by
      have h := gradingFiltration_mul_mem G (hp ((ℛ k a).left t)).2
        (hq.filtered ((ℛ k a).right t))
      simpa only [add_assoc, add_comm, add_left_comm] using h
    have h₂ : β p ((ℛ k a).left t) *
        (α q ((ℛ k a).right t) - β q ((ℛ k a).right t)) ∈
          gradingFiltration G (i + j + 1) := by
      have h := gradingFiltration_mul_mem G
        (grading_mem_filtration G i ⟨_, (hp ((ℛ k a).left t)).1⟩)
        (hq ((ℛ k a).right t)).2
      simpa only [add_assoc] using h
    convert (gradingFiltration G (i + j + 1)).add_mem h₁ h₂ using 1
    ring

theorem MeasuringLeadingAgreement.pow {i : ℕ} {p : P}
    (hp : MeasuringLeadingAgreement w α β i p) (n : ℕ) :
    MeasuringLeadingAgreement w α β (n * i) (p ^ n) := by
  induction n with
  | zero => simpa using (measuringLeadingAgreement_C (α := α) (β := β) (w := w) 1)
  | succ n hn => simpa [pow_succ, Nat.succ_mul] using hn.mul hp

/-- Checking variables suffices for all monomials; no division by degrees occurs. -/
theorem measuringLeadingAgreement_monomial
    (hX : ∀ x, MeasuringLeadingAgreement w α β (w x) (X x))
    (d : σ →₀ ℕ) (c : k) :
    MeasuringLeadingAgreement w α β (Finsupp.weight w d) (monomial d c) := by
  classical
  induction d using Finsupp.induction with
  | zero => simpa using (measuringLeadingAgreement_C (α := α) (β := β) (w := w) c)
  | @single_add x n d _ _ hd =>
    rw [monomial_single_add, map_add, Finsupp.weight_single]
    exact ((hX x).pow n).mul hd

/-- Agreement on variables extends to all weighted homogeneous polynomials. -/
theorem measuringLeadingAgreement_homogeneous
    (hX : ∀ x, MeasuringLeadingAgreement w α β (w x) (X x))
    {n : ℕ} {p : P} (hp : p.IsWeightedHomogeneous w n) :
    MeasuringLeadingAgreement w α β n p := by
  classical
  rw [p.as_sum]
  apply Finset.sum_induction
  · intro p q hp hq
    exact hp.add hq
  · exact measuringLeadingAgreement_zero n
  · intro d hd
    have h := measuringLeadingAgreement_monomial hX d (p.coeff d)
    rwa [hp (mem_support_iff.mp hd)] at h

/-- Triangular measurings preserve the relative descending filtration. -/
theorem measuring_mem_gradingFiltration
    (hX : ∀ x, MeasuringLeadingAgreement w α β (w x) (X x))
    {n : ℕ} {p : P} (hp : p ∈ gradingFiltration G n) (a : A) :
    α p a ∈ gradingFiltration G n := by
  rw [gradingFiltration_eq_iSup] at hp
  induction hp using Submodule.iSup_induction' with
  | mem j p hp =>
    exact gradingFiltration_antitone G j.2
      ((measuringLeadingAgreement_homogeneous hX hp).filtered a)
  | zero => simp
  | add p q _ _ hp hq => simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
      using Submodule.add_mem _ hp hq

/-- The lowest homogeneous component of the triangular action is exactly
the graded action on the lowest component. -/
theorem gradingComponent_measuring_lowest
    (hX : ∀ x, MeasuringLeadingAgreement w α β (w x) (X x))
    (n : ℕ) (p : gradingFiltration G n) (a : A) :
    (gradingComponent G n (α p a) : P) = β (gradingComponent G n p) a := by
  let p₀ := (gradingComponent G n p : P)
  have h₀ := measuringLeadingAgreement_homogeneous hX (gradingComponent G n p).2
  have hhigh := measuring_mem_gradingFiltration hX (sub_gradingComponent_mem G n p) a
  have hd : α p a - β p₀ a ∈ gradingFiltration G (n + 1) := by
    have h := (gradingFiltration G (n + 1)).add_mem hhigh (h₀ a).2
    simpa only [map_sub, WithConv.ofConv_sub, LinearMap.sub_apply,
      sub_add_sub_cancel] using h
  have hz := (mem_gradingFiltration G (n + 1) _).mp hd n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hz
  exact (congrArg (G n).subtype hz).trans
    (congrArg (G n).subtype (gradingComponent_same G n ⟨_, (h₀ a).1⟩))

end

end HopfAmenability
