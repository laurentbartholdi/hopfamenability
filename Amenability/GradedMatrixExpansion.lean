/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingPi
import Amenability.GradedHilbertIncrement

/-! # The degree-one four-generator matrix estimate -/

noncomputable section

namespace GradedVector

open GradedHilbert
open scoped ENNReal

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def leftProductMap {r : ℕ} (x : Fin r → A) : (Fin r → A) →ₗ[k] A :=
  ∑ i, (LinearMap.mulLeft k (x i)).comp (LinearMap.proj i)

@[simp]
theorem leftProductMap_apply {r : ℕ} (x c : Fin r → A) :
    leftProductMap (k := k) x c = ∑ i, x i * c i := by
  simp [leftProductMap]

variable (G : ℕ → Submodule k A) [GradedAlgebra G]

theorem leftProductMap_raisesDegree {r : ℕ} (x : Fin r → A) (hx : ∀ i, x i ∈ G 1) :
    RaisesDegree (powerGrading G r) G 1 (leftProductMap x) := by
  intro n c hc
  rw [leftProductMap_apply]
  apply Submodule.sum_mem
  intro i _
  simpa only [Nat.add_comm] using SetLike.mul_mem_graded (hx i) ((mem_power _ _).mp hc i)

variable [∀ n, FiniteDimensional k (G n)]

omit [GradedAlgebra G] in
theorem realMass_power (C : Submodule k A) [FiniteDimensional k C] (r : ℕ) :
    realMass (powerGrading G r) (power C r) = r * realMass G C := by
  unfold realMass
  rw [← mass_eq_componentMass G r, mass_power G C r, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Shifted rank--nullity turns the relation-kernel mass bound into the
manuscript's exact `7/4` weighted expansion factor. -/
theorem four_generator_expansion_of_kernel_bound (x : Fin 4 → A) (hx : ∀ i, x i ∈ G 1)
    (C : Submodule k A) [FiniteDimensional k C] (hC : C.IsHomogeneous G)
    (hZ : mass G (power C 4 ⊓ (leftProductMap x).ker) ≤
      (2 : ℝ≥0∞)⁻¹ * componentMass G C) :
    (7 / 4 : ℝ) * realMass G C ≤ realMass G ((power C 4).map (leftProductMap x)) := by
  let _ := powerDecomposition G 4
  have hrank := realMass_map_shift_add_ker (powerGrading G 4) G (leftProductMap x)
    (leftProductMap_raisesDegree G x hx) (power_isHomogeneous G 4 C hC)
  rw [realMass_power G C 4, pow_one] at hrank
  have hbound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) (componentMass_ne_top G C)) hZ
  rw [mass_eq_componentMass G 4] at hbound
  change realMass (powerGrading G 4) (power C 4 ⊓ (leftProductMap x).ker) ≤ _ at hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hbound
  change realMass (powerGrading G 4) (power C 4 ⊓ (leftProductMap x).ker) ≤
    (2 : ℝ)⁻¹ * realMass G C at hbound
  norm_num at hrank hbound
  linarith

end GradedVector
