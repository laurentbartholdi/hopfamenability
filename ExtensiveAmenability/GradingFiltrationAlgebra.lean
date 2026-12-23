/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.GradingFiltration
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Multiplication in the descending filtration of a graded algebra -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
variable (G : ℕ → Submodule k R) [GradedAlgebra G]

/-- Multiplication respects the descending degree filtration. -/
theorem gradingFiltration_mul_mem {i j : ℕ} {r s : R}
    (hr : r ∈ gradingFiltration G i) (hs : s ∈ gradingFiltration G j) :
    r * s ∈ gradingFiltration G (i + j) := by
  rw [gradingFiltration_eq_iSup] at hr hs
  induction hr using Submodule.iSup_induction' with
  | mem n r hr =>
    induction hs using Submodule.iSup_induction' with
    | mem m s hs =>
      have hmul : r * s ∈ G (n + m) := SetLike.mul_mem_graded hr hs
      exact gradingFiltration_antitone G (add_le_add n.2 m.2)
        (grading_mem_filtration G (n + m) ⟨r * s, hmul⟩)
    | zero => simp
    | add s t _ _ hs ht => simpa only [mul_add] using Submodule.add_mem _ hs ht
  | zero => simp
  | add r t _ _ hr ht => simpa only [add_mul] using Submodule.add_mem _ hr ht

/-- The lowest component of a product of filtered elements is the product
of their lowest components. -/
theorem gradingComponent_mul_lowest (i j : ℕ)
    (r : gradingFiltration G i) (s : gradingFiltration G j) :
    (gradingComponent G (i + j) ((r : R) * (s : R)) : R) =
      (gradingComponent G i r : R) * (gradingComponent G j s : R) := by
  let r₀ := (gradingComponent G i r : R)
  let s₀ := (gradingComponent G j s : R)
  have hr₀ : r₀ ∈ gradingFiltration G i := grading_mem_filtration G i _
  have ht₁ : ((r : R) - r₀) * (s : R) ∈ gradingFiltration G (i + j + 1) := by
    have := gradingFiltration_mul_mem G (sub_gradingComponent_mem G i r) s.2
    simpa only [add_assoc, add_comm, add_left_comm] using this
  have ht₂ : r₀ * ((s : R) - s₀) ∈ gradingFiltration G (i + j + 1) := by
    have := gradingFiltration_mul_mem G hr₀ (sub_gradingComponent_mem G j s)
    simpa only [add_assoc] using this
  have hd : (r : R) * (s : R) - r₀ * s₀ ∈ gradingFiltration G (i + j + 1) := by
    convert (gradingFiltration G (i + j + 1)).add_mem ht₁ ht₂ using 1
    noncomm_ring
  have hz := (mem_gradingFiltration G (i + j + 1) _).mp hd (i + j) (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at hz
  have hm : r₀ * s₀ ∈ G (i + j) :=
    SetLike.mul_mem_graded (gradingComponent G i r).2 (gradingComponent G j s).2
  exact (congrArg (G (i + j)).subtype hz).trans
    (congrArg (G (i + j)).subtype (gradingComponent_same G (i + j) ⟨_, hm⟩))

end

end HopfAmenability
