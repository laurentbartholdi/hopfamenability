/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Algebra.Lie.Derivation.Basic

/-! # The elements locally killed by a Lie derivation form a Lie subalgebra -/

namespace LieDerivation

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem iterate_eq_zero_of_le (D : LieDerivation R L L) {x : L} {n m : ℕ}
    (hx : D^[n] x = 0) (hnm : n ≤ m) : D^[m] x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm, Function.iterate_add_apply, hx]
  exact Function.iterate_fixed (map_zero D) j

/-- A slightly nonoptimal exponent avoids positivity conditions on the
input exponents and handles zero vectors without special cases. -/
theorem iterate_lie_eq_zero (D : LieDerivation R L L) {x y : L} {r s : ℕ}
    (hx : D^[r] x = 0) (hy : D^[s] y = 0) : D^[r + s] ⁅x, y⁆ = 0 := by
  rw [D.iterate_apply_lie]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij' := Finset.mem_antidiagonal.mp hij
  by_cases hi : r ≤ ij.1
  · rw [D.iterate_eq_zero_of_le hx hi, zero_lie, smul_zero]
  · have hj : s ≤ ij.2 := by omega
    rw [D.iterate_eq_zero_of_le hy hj, lie_zero, smul_zero]

/-- The subalgebra of vectors killed by some (vector-dependent) iterate.
This does not assume one common nilpotence exponent for the whole algebra. -/
def locallyNilpotentSubalgebra (D : LieDerivation R L L) : LieSubalgebra R L where
  carrier := {x | ∃ n : ℕ, D^[n] x = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    have hlin := map_add (D.toLinearMap ^ (r + s)) x y
    simp only [Module.End.pow_apply, LieDerivation.coeFn_coe] at hlin
    rw [hlin, D.iterate_eq_zero_of_le hr (Nat.le_add_right r s),
      D.iterate_eq_zero_of_le hs (Nat.le_add_left s r), add_zero]
  smul_mem' := by
    rintro a x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hlin := map_smul (D.toLinearMap ^ n) a x
    simp only [Module.End.pow_apply, LieDerivation.coeFn_coe] at hlin
    rw [hlin, hn, smul_zero]
  lie_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, D.iterate_lie_eq_zero hr hs⟩

/-- Local nilpotence propagates from any Lie generating set. -/
theorem locallyNilpotent_of_generators (D : LieDerivation R L L)
    (S : Set L) (hgen : LieSubalgebra.lieSpan R L S = ⊤)
    (hS : ∀ x ∈ S, ∃ n : ℕ, D^[n] x = 0) :
    ∀ x : L, ∃ n : ℕ, D^[n] x = 0 := by
  have hle : LieSubalgebra.lieSpan R L S ≤ D.locallyNilpotentSubalgebra :=
    LieSubalgebra.lieSpan_le.mpr hS
  rw [hgen] at hle
  exact fun x => hle (LieSubalgebra.mem_top x)

end LieDerivation
