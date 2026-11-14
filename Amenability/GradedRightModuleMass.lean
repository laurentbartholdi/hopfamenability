/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingPi
import Amenability.GradedHilbertShift
import Mathlib.Algebra.Module.Opposite

/-! # Hilbert mass of finitely generated homogeneous right modules -/

noncomputable section

open scoped ENNReal

namespace GradedHilbert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

theorem isHomogeneous_sup {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) : (S ⊔ T).IsHomogeneous G := by
  intro n x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  simpa using Submodule.add_mem_sup (hS n hs) (hT n ht)

theorem componentMass_sup_le [∀ n, FiniteDimensional k (G n)] {S T : Submodule k V}
    (hS : S.IsHomogeneous G) (hT : T.IsHomogeneous G) :
    componentMass G (S ⊔ T) ≤ componentMass G S + componentMass G T := by
  calc
    _ ≤ componentMass G (S ⊔ T) + componentMass G (S ⊓ T) := le_self_add
    _ = _ := componentMass_sup_add_inf G hS hT

end GradedHilbert

namespace GradedVector

open GradedHilbert MulOpposite

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable {r : ℕ}

def rightMultiply (g : Fin r → A) : A →ₗ[k] (Fin r → A) where
  toFun a := fun i => g i * a
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact Algebra.mul_smul_comm _ _ _

def rightMultiplyOp (g : Fin r → A) : A →ₗ[Aᵐᵒᵖ] (Fin r → A) where
  toFun a := fun i => g i * a
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' a b := by ext i; exact (mul_assoc (g i) b (unop a)).symm

theorem restrictScalars_range_rightMultiply (g : Fin r → A) :
    (rightMultiplyOp g).range.restrictScalars k = (rightMultiply (k := k) g).range := rfl

theorem span_singleton_eq_range_rightMultiply (g : Fin r → A) :
    Submodule.span Aᵐᵒᵖ {g} = (rightMultiplyOp g).range := by
  apply le_antisymm
  · apply (Submodule.span_singleton_le_iff_mem g _).mpr
    exact ⟨1, by ext; exact mul_one _⟩
  · rintro _ ⟨a, rfl⟩
    change op a • g ∈ Submodule.span Aᵐᵒᵖ {g}
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton g))

variable (G : ℕ → Submodule k A) [GradedAlgebra G]

theorem rightMultiply_raisesDegree (g : Fin r → A) (d : ℕ) (hg : ∀ i, g i ∈ G d) :
    RaisesDegree G (powerGrading G r) d (rightMultiply g) := by
  intro n a ha
  apply (mem_power _ _).mpr
  intro i
  change g i * a ∈ G (n + d)
  simpa only [Nat.add_comm] using SetLike.mul_mem_graded (hg i) ha

theorem range_rightMultiply_isHomogeneous (g : Fin r → A) (d : ℕ) (hg : ∀ i, g i ∈ G d) :
    letI := powerDecomposition G r
    (rightMultiply (k := k) g).range.IsHomogeneous (powerGrading G r) := by
  let _ := powerDecomposition G r
  have h := raisesDegree_map_isHomogeneous G (powerGrading G r) (rightMultiply g)
    (rightMultiply_raisesDegree G g d hg) (fun _ _ _ => Submodule.mem_top)
  simpa only [Submodule.map_top] using h

theorem mass_range_rightMultiply_le [∀ n, FiniteDimensional k (G n)]
    (g : Fin r → A) (d : ℕ) (hg : ∀ i, g i ∈ G d) :
    mass G (rightMultiply (k := k) g).range ≤
      (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G ⊤ := by
  let _ := powerDecomposition G r
  rw [mass_eq_componentMass G r]
  have h := componentMass_map_shift_add_ker G (powerGrading G r) (rightMultiply g)
    (rightMultiply_raisesDegree G g d hg) (S := ⊤) (fun _ _ _ => Submodule.mem_top)
  rw [Submodule.map_top] at h
  exact le_trans le_self_add h.le

/-- A finite family of homogeneous vectors generates a homogeneous right
module. Its Hilbert mass is at most the sum of their shifted source masses.
No assumption on the total source mass is used. -/
theorem finite_rightSpan_mass_le [∀ n, FiniteDimensional k (G n)]
    {ι : Type*} (v : ι → Fin r → A) (d : ι → ℕ) (hv : ∀ j i, v j i ∈ G (d j))
    (s : Finset ι) :
    letI := powerDecomposition G r
    let D := (Submodule.span Aᵐᵒᵖ (v '' (s : Set ι))).restrictScalars k
    D.IsHomogeneous (powerGrading G r) ∧
      mass G D ≤ (∑ j ∈ s, (2 : ℝ≥0∞)⁻¹ ^ d j) * componentMass G ⊤ := by
  classical
  let _ := powerDecomposition G r
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      Submodule.restrictScalars_bot, Finset.sum_empty, zero_mul]
    constructor
    · intro n x hx
      have hx : x = 0 := hx
      simp [hx]
    · rw [mass_eq_componentMass G r, componentMass_bot]
  | @insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert,
      span_singleton_eq_range_rightMultiply, Submodule.restrictScalars_sup,
      restrictScalars_range_rightMultiply]
    have hjhom := range_rightMultiply_isHomogeneous G (v j) (d j) (hv j)
    constructor
    · exact isHomogeneous_sup _ hjhom ih.1
    · calc
        _ ≤ mass G (rightMultiply (k := k) (v j)).range +
            mass G ((Submodule.span Aᵐᵒᵖ (v '' (s : Set ι))).restrictScalars k) := by
              simpa only [mass_eq_componentMass G r] using
                componentMass_sup_le (powerGrading G r) hjhom ih.1
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ d j * componentMass G ⊤ +
            (∑ j ∈ s, (2 : ℝ≥0∞)⁻¹ ^ d j) * componentMass G ⊤ :=
          add_le_add (mass_range_rightMultiply_le G (v j) (d j) (hv j)) ih.2
        _ = _ := by rw [Finset.sum_insert hj, add_mul]

end GradedVector
