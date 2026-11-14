/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Homogeneous generation

The homogeneous core is the span of the homogeneous elements actually in a
subspace. Bilinear closure descends to this core. This proves homogeneity of
generated Lie subalgebras and ideals without assuming a presentation grading.
-/

noncomputable section

namespace GradedHilbert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

def homogeneousCore (P : Submodule k V) : Submodule k V :=
  Submodule.span k {x | x ∈ P ∧ ∃ n, x ∈ G n}

omit [DirectSum.Decomposition G] in
theorem homogeneousCore_le (P : Submodule k V) : homogeneousCore G P ≤ P :=
  Submodule.span_le.mpr fun _ hx => hx.1

theorem homogeneousCore_isHomogeneous (P : Submodule k V) :
    (homogeneousCore G P).IsHomogeneous G := by
  classical
  intro n x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxP, m, hm⟩ := hx
    by_cases hmn : m = n
    · subst m
      rw [DirectSum.decompose_of_mem_same G hm]
      exact Submodule.subset_span ⟨hxP, n, hm⟩
    · rw [DirectSum.decompose_of_mem_ne G hm hmn]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    simpa using
      (homogeneousCore G P).add_mem hx hy
  | smul a x _ hx =>
    simpa only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul] using
      (homogeneousCore G P).smul_mem a hx

theorem homogeneousCore_eq (P : Submodule k V) (hP : P.IsHomogeneous G) :
    homogeneousCore G P = P := by
  classical
  apply le_antisymm (homogeneousCore_le G P)
  intro x hx
  rw [← DirectSum.sum_support_decompose G x]
  apply Submodule.sum_mem
  intro n _
  exact Submodule.subset_span ⟨hP n hx, n, (DirectSum.decompose G x n).2⟩

theorem span_isHomogeneous (R : Set V) (hR : ∀ x ∈ R, ∃ n, x ∈ G n) :
    (Submodule.span k R).IsHomogeneous G := by
  have hle : Submodule.span k R ≤ homogeneousCore G (Submodule.span k R) := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span ⟨Submodule.subset_span hx, hR x hx⟩
  have heq := le_antisymm hle (homogeneousCore_le G (Submodule.span k R))
  rw [heq]
  exact homogeneousCore_isHomogeneous G _

omit [DirectSum.Decomposition G] in
/-- Bilinear closure follows from closure on homogeneous elements. -/
theorem homogeneousCore_bilinear (f : V →ₗ[k] V →ₗ[k] V)
    (hf : ∀ i j x, x ∈ G i → ∀ y, y ∈ G j → f x y ∈ G (i + j))
    {P Q T : Submodule k V}
    (h : ∀ x ∈ P, ∀ y ∈ Q, f x y ∈ T)
    {x y : V} (hx : x ∈ homogeneousCore G P) (hy : y ∈ homogeneousCore G Q) :
    f x y ∈ homogeneousCore G T := by
  have hmap : Submodule.map₂ f (homogeneousCore G P) (homogeneousCore G Q) ≤
      homogeneousCore G T := by
    rw [homogeneousCore, homogeneousCore, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨a, ⟨ha, i, hi⟩, b, ⟨hb, j, hj⟩, rfl⟩
    exact Submodule.subset_span ⟨h a ha b hb, i + j, hf i j a hi b hj⟩
  exact hmap (Submodule.apply_mem_map₂ f hx hy)

end GradedHilbert

namespace LieSubalgebra

open GradedHilbert
attribute [local instance] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable (G : ℕ → Submodule k L) [GradedLieAlgebra G]

def homogeneousCore (P : LieSubalgebra k L) : LieSubalgebra k L where
  __ := GradedHilbert.homogeneousCore G P.toSubmodule
  lie_mem' hx hy := homogeneousCore_bilinear G (LieAlgebra.ad k L).toLinearMap
    (fun _ _ _ hx _ hy => SetLike.GradedBracket.bracket_mem hx hy)
    (fun _ hx _ hy => P.lie_mem hx hy) hx hy

theorem lieSpan_isHomogeneous (R : Set L) (hR : ∀ x ∈ R, ∃ n, x ∈ G n) :
    (lieSpan k L R).toSubmodule.IsHomogeneous G := by
  have hle : lieSpan k L R ≤ homogeneousCore (G := G) (lieSpan k L R) := by
    apply lieSpan_le.mpr
    intro x hx
    exact Submodule.subset_span ⟨subset_lieSpan hx, hR x hx⟩
  have heq : (lieSpan k L R).toSubmodule =
      GradedHilbert.homogeneousCore G (lieSpan k L R).toSubmodule :=
    le_antisymm hle (homogeneousCore_le G _)
  rw [heq]
  exact homogeneousCore_isHomogeneous G _

end LieSubalgebra

namespace LieIdeal

open GradedHilbert
attribute [local instance] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable (G : ℕ → Submodule k L) [GradedLieAlgebra G]

def homogeneousCore (P : LieIdeal k L) : LieIdeal k L where
  __ := GradedHilbert.homogeneousCore G P.toSubmodule
  lie_mem {x y} hy := by
    have hx : x ∈ GradedHilbert.homogeneousCore G (⊤ : Submodule k L) := by
      rw [homogeneousCore_eq G ⊤ (fun _ _ _ => Submodule.mem_top)]
      exact Submodule.mem_top
    exact homogeneousCore_bilinear G (LieAlgebra.ad k L).toLinearMap
      (fun _ _ _ hx _ hy => SetLike.GradedBracket.bracket_mem hx hy)
      (fun _ _ _ hy => P.lie_mem hy) hx hy

theorem lieSpan_isHomogeneous (R : Set L) (hR : ∀ x ∈ R, ∃ n, x ∈ G n) :
    (LieSubmodule.lieSpan k L R).toSubmodule.IsHomogeneous G := by
  have hle : LieSubmodule.lieSpan k L R ≤
      homogeneousCore (G := G) (LieSubmodule.lieSpan k L R) := by
    apply LieSubmodule.lieSpan_le.mpr
    intro x hx
    exact Submodule.subset_span ⟨LieSubmodule.subset_lieSpan hx, hR x hx⟩
  have heq : (LieSubmodule.lieSpan k L R).toSubmodule =
      GradedHilbert.homogeneousCore G (LieSubmodule.lieSpan k L R).toSubmodule :=
    le_antisymm hle (homogeneousCore_le G _)
  rw [heq]
  exact homogeneousCore_isHomogeneous G _

end LieIdeal

namespace TwoSidedIdeal

open GradedHilbert

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (G : ℕ → Submodule k A) [GradedAlgebra G]

def homogeneousCore (P : TwoSidedIdeal A) : TwoSidedIdeal A :=
  let C := GradedHilbert.homogeneousCore G (P.asIdeal.restrictScalars k)
  .mk' C C.zero_mem (fun hx hy => C.add_mem hx hy) (fun hx => C.neg_mem hx)
    (fun {x y} hy => by
      have hx : x ∈ GradedHilbert.homogeneousCore G (⊤ : Submodule k A) := by
        rw [homogeneousCore_eq G ⊤ (fun _ _ _ => Submodule.mem_top)]
        exact Submodule.mem_top
      exact homogeneousCore_bilinear G (LinearMap.mul k A)
        (fun _ _ _ hx _ hy => SetLike.mul_mem_graded hx hy)
        (fun _ _ _ hy => P.mul_mem_left _ _ hy) hx hy)
    (fun {x y} hx => by
      have hy : y ∈ GradedHilbert.homogeneousCore G (⊤ : Submodule k A) := by
        rw [homogeneousCore_eq G ⊤ (fun _ _ _ => Submodule.mem_top)]
        exact Submodule.mem_top
      exact homogeneousCore_bilinear G (LinearMap.mul k A)
        (fun _ _ _ hx _ hy => SetLike.mul_mem_graded hx hy)
        (fun _ hx _ _ => P.mul_mem_right _ _ hx) hx hy)

@[simp]
theorem mem_homogeneousCore (P : TwoSidedIdeal A) (x : A) :
    x ∈ homogeneousCore G P ↔
      x ∈ GradedHilbert.homogeneousCore G (P.asIdeal.restrictScalars k) := by
  change x - 0 ∈ GradedHilbert.homogeneousCore G (P.asIdeal.restrictScalars k) ↔ _
  rw [sub_zero]

theorem span_isHomogeneous (R : Set A) (hR : ∀ x ∈ R, ∃ n, x ∈ G n) :
    ((span R).asIdeal.restrictScalars k).IsHomogeneous G := by
  have hle : span R ≤ homogeneousCore G (span R) := by
    apply span_le.mpr
    intro x hx
    apply (mem_homogeneousCore G (span R) x).mpr
    exact Submodule.subset_span ⟨subset_span hx, hR x hx⟩
  have heq : (span R).asIdeal.restrictScalars k =
      GradedHilbert.homogeneousCore G ((span R).asIdeal.restrictScalars k) :=
    le_antisymm (fun x hx => by
      exact (mem_homogeneousCore G _ _).mp (hle hx)) (homogeneousCore_le G _)
  rw [heq]
  exact homogeneousCore_isHomogeneous G _

end TwoSidedIdeal
