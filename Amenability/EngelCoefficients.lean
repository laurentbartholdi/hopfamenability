/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.NonamenableEngel.Relators
import Mathlib.Algebra.BigOperators.Fin

/-! # Specialization of formal Engel coefficients over arbitrary fields -/

namespace HopfAmenability.NonamenableEngel

noncomputable section

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

theorem iterate_ad_sum_eq_wordSum {N : ℕ} (e : Fin N → L) (t : Fin N → k)
    (x : L) (m : ℕ) :
    ((fun z => ⁅∑ j, t j • e j, z⁆)^[m]) x =
      ∑ w : Fin m → Fin N, (∏ i, t (w i)) • adWord e (List.ofFn w) x := by
  classical
  induction m with
  | zero => simp [adWord]
  | succ m hm =>
    rw [Function.iterate_succ_apply', hm, sum_lie]
    simp_rw [lie_sum, smul_lie, lie_smul, smul_smul]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin N)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, adWord]

theorem prod_count_weight {J : Type*} [Fintype J] [DecidableEq J]
    (w : List J) (t : J → k) : ∏ j, t j ^ w.count j = (w.map t).prod := by
  induction w with
  | nil => simp
  | cons j w hw =>
    simp only [List.count_cons, pow_add, Finset.prod_mul_distrib, List.map_cons, List.prod_cons]
    rw [hw]
    simp [mul_comm]

theorem iterate_ad_sum_eq_coefficients {N m : ℕ}
    [Fintype {a : Fin N → ℕ // ∑ j, a j = m}]
    (e : Fin N → L) (t : Fin N → k) (x : L) :
    ((fun z => ⁅∑ j, t j • e j, z⁆)^[m]) x =
      ∑ a : {a : Fin N → ℕ // ∑ j, a j = m},
        (∏ j, t j ^ a.val j) • adCoefficient e m a.val x := by
  classical
  rw [iterate_ad_sum_eq_wordSum]
  unfold adCoefficient
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let a : {a : Fin N → ℕ // ∑ j, a j = m} := ⟨wordMultiplicity w, wordMultiplicity_sum w⟩
  rw [Finset.sum_eq_single a]
  · simp only [a, ite_true]
    congr 1
    change (∏ i, t (w i)) = ∏ j, t j ^ (List.ofFn w).count j
    rw [prod_count_weight]
    rw [← List.ofFn_comp' w t, List.prod_ofFn]
  · intro b _ hba
    have hne : wordMultiplicity w ≠ b.val := by
      intro h
      apply hba
      exact Subtype.ext h.symm
    simp [hne]
  · simp

theorem map_adWord {M J : Type*} [LieRing M] [LieAlgebra k M]
    (f : L →ₗ⁅k⁆ M) (e : J → L) (w : List J) (x : L) :
    f (adWord e w x) = adWord (fun j => f (e j)) w (f x) := by
  induction w with
  | nil => rfl
  | cons j w hw => simp only [adWord, f.map_lie, hw]

theorem map_adCoefficient {M : Type*} [LieRing M] [LieAlgebra k M] {N : ℕ}
    (f : L →ₗ⁅k⁆ M) (e : Fin N → L) (m : ℕ) (a : Fin N → ℕ) (x : L) :
    f (adCoefficient e m a x) = adCoefficient (fun j => f (e j)) m a (f x) := by
  classical
  unfold adCoefficient
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [map_adWord]

end

end HopfAmenability.NonamenableEngel
