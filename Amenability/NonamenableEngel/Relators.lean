/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.FreeBasis
import Amenability.NonamenableEngel.RelatorBudget
import Amenability.FreeLieQuotientGrading

/-! # Actual formal-coefficient Engel relators

Expand the iterated adjoint into ordered parameter words, then group words
by their multiplicities. The resulting finite sums are the formal parameter
coefficients, defined in the ordinary rational free Lie algebra.
-/

namespace HopfAmenability.NonamenableEngel

noncomputable section

def adWord {L J : Type*} [LieRing L] (e : J → L) : List J → L → L
  | [], x => x
  | j :: w, x => ⁅e j, adWord e w x⁆

theorem adWord_mem {k L J : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (G : ℕ → Submodule k L) [GradedLieAlgebra G]
    (e : J → L) (d : J → ℕ) (he : ∀ j, e j ∈ G (d j))
    (w : List J) {x : L} {m : ℕ} (hx : x ∈ G m) :
    adWord e w x ∈ G ((w.map d).sum + m) := by
  induction w with
  | nil => simpa [adWord] using hx
  | cons j w hw =>
    have h := SetLike.GradedBracket.bracket_mem (he j) hw
    change ⁅e j, adWord e w x⁆ ∈ G (d j + ((w.map d).sum + m)) at h
    simpa only [adWord, List.map_cons, List.sum_cons, Nat.add_assoc] using h

def wordMultiplicity {N m : ℕ} (w : Fin m → Fin N) : Fin N → ℕ :=
  fun j => (List.ofFn w).count j

theorem sum_count_weight {J : Type*} [Fintype J] [DecidableEq J]
    (w : List J) (d : J → ℕ) : ∑ j, w.count j * d j = (w.map d).sum := by
  induction w with
  | nil => simp
  | cons j w hw =>
    simp only [List.count_cons, List.map_cons, List.sum_cons]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, hw]
    simp [Nat.add_comm]

theorem wordMultiplicity_sum {N m : ℕ} (w : Fin m → Fin N) :
    ∑ j, wordMultiplicity w j = m := by
  simpa only [wordMultiplicity, mul_one, List.map_const', List.length_ofFn,
    List.sum_replicate, smul_eq_mul, mul_one] using sum_count_weight (List.ofFn w) (fun _ => 1)

def adCoefficient {L : Type*} [LieRing L] {N : ℕ} (e : Fin N → L)
    (m : ℕ) (a : Fin N → ℕ) (x : L) : L := by
  classical
  exact ∑ w : Fin m → Fin N,
    if wordMultiplicity w = a then adWord e (List.ofFn w) x else 0

def stageBasis (n : ℕ) (j : Fin (n + 1)) : FreeLie := freeBasis j.val

def stageBasisDegree (n : ℕ) (j : Fin (n + 1)) : ℕ := freeBasisDegree j.val

def relatorDegree (r : RelatorLabel) : ℕ :=
  1 + ∑ j, r.2.2.val j * stageBasisDegree r.1 j

/-- One actual coefficient of `(ad (∑ t_j e_j))^m x_i`. -/
def engelRelator (r : RelatorLabel) : FreeLie := by
  exact adCoefficient (stageBasis r.1) (engelExponent r.1) r.2.2.val
    (FreeLieAlgebra.of ℚ r.2.1)

theorem engelRelator_mem (r : RelatorLabel) : engelRelator r ∈ freeGrading (relatorDegree r) := by
  classical
  unfold engelRelator adCoefficient
  apply Submodule.sum_mem
  intro w _
  split_ifs with hw
  · have he : ∀ j, stageBasis r.1 j ∈ freeGrading (stageBasisDegree r.1 j) :=
      fun j => freeBasis_mem j.val
    have h := adWord_mem freeGrading (stageBasis r.1) (stageBasisDegree r.1) he
      (List.ofFn w) (FreeLieAlgebra.of_mem_wordGrading (k := ℚ) r.2.1)
    have hdegree : (List.map (stageBasisDegree r.1) (List.ofFn w)).sum =
        ∑ j, r.2.2.val j * stageBasisDegree r.1 j := by
      rw [← sum_count_weight]
      change ∑ j, wordMultiplicity w j * stageBasisDegree r.1 j = _
      rw [hw]
    simpa only [hdegree, Nat.add_comm, relatorDegree] using h
  · exact Submodule.zero_mem _

theorem relatorDegree_lower_bound (r : RelatorLabel) :
    1 + engelExponent r.1 ≤ relatorDegree r := by
  have hsum : ∑ j, r.2.2.val j ≤ ∑ j, r.2.2.val j * stageBasisDegree r.1 j := by
    apply Finset.sum_le_sum
    intro j _
    have h := freeBasisDegree_pos j.val
    change r.2.2.val j ≤ r.2.2.val j * freeBasisDegree j.val
    nlinarith
  rw [r.2.2.property] at hsum
  exact Nat.add_le_add_left hsum 1

theorem relatorDegree_ge_two (r : RelatorLabel) : 2 ≤ relatorDegree r := by
  have h := relatorDegree_lower_bound r
  have hm := (engelExponent_spec r.1).1
  omega

def engelRelatorSet : Set FreeLie := Set.range engelRelator

def engelIdeal : LieIdeal ℚ FreeLie := FreeLieAlgebra.relatorIdeal engelRelatorSet

/-- The fixed rational Lie quotient in the manuscript's construction. -/
abbrev ConstructedLie := FreeLie ⧸ engelIdeal

def generator (i : Fin 4) : ConstructedLie :=
  LieIdeal.quotientMkLieHom engelIdeal (FreeLieAlgebra.of ℚ i)

theorem generator_linearIndependent : LinearIndependent ℚ generator := by
  apply FreeLieAlgebra.quotient_generators_linearIndependent engelRelatorSet
  rintro _ ⟨r, rfl⟩
  exact ⟨relatorDegree r, relatorDegree_ge_two r, engelRelator_mem r⟩

theorem actual_finite_degree_budget (s : Finset RelatorLabel) :
    ∑ r ∈ s, (1 / 2 : ℝ) ^ (relatorDegree r - 1) ≤ 1 / 2 :=
  finite_degree_budget relatorDegree relatorDegree_lower_bound s

end

end HopfAmenability.NonamenableEngel
