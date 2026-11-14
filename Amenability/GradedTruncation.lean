/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.HomogeneousGeneration
import Amenability.GradingQuotient

/-! # Intrinsic high-degree ideals and finite truncations -/

noncomputable section

namespace GradedHilbert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

def degreeGE (d : ℕ) : Submodule k V :=
  Submodule.span k {x | ∃ n, d ≤ n ∧ x ∈ G n}

omit [DirectSum.Decomposition G] in
theorem mem_degreeGE {d n : ℕ} (hn : d ≤ n) {x : V} (hx : x ∈ G n) :
    x ∈ degreeGE G d := Submodule.subset_span ⟨n, hn, hx⟩

theorem degreeGE_isHomogeneous (d : ℕ) : (degreeGE G d).IsHomogeneous G :=
  span_isHomogeneous G _ (by rintro x ⟨n, _, hn⟩; exact ⟨n, hn⟩)

theorem decompose_eq_zero_of_mem_degreeGE {d n : ℕ} (hn : n < d)
    {x : V} (hx : x ∈ degreeGE G d) : (DirectSum.decompose G x n : V) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, hx⟩ := hx
    exact DirectSum.decompose_of_mem_ne G hx (by omega)
  | zero => simp
  | add x y _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    simpa only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
      smul_zero] using congrArg (a • ·) hx

theorem degreeGE_inf_piece {d n : ℕ} (hn : n < d) : degreeGE G d ⊓ G n = ⊥ := by
  apply bot_unique
  intro x hx
  apply (Submodule.mem_bot k).mpr
  rw [← DirectSum.decompose_of_mem_same G hx.2]
  exact decompose_eq_zero_of_mem_degreeGE G hn hx.1

omit [DirectSum.Decomposition G] in
theorem degreeGE_bilinear_homogeneous_right (f : V →ₗ[k] V →ₗ[k] V)
    (hf : ∀ i j x, x ∈ G i → ∀ y, y ∈ G j → f x y ∈ G (i + j))
    (d : ℕ) {x y : V} (hx : x ∈ homogeneousCore G (⊤ : Submodule k V))
    (hy : y ∈ degreeGE G d) : f x y ∈ degreeGE G d := by
  have hmap : Submodule.map₂ f (homogeneousCore G ⊤) (degreeGE G d) ≤ degreeGE G d := by
    rw [homogeneousCore, degreeGE, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨a, ⟨_, i, hi⟩, b, ⟨j, hj, hb⟩, rfl⟩
    exact Submodule.subset_span ⟨i + j, by omega, hf i j a hi b hb⟩
  exact hmap (Submodule.apply_mem_map₂ f hx hy)

theorem degreeGE_bilinear_right (f : V →ₗ[k] V →ₗ[k] V)
    (hf : ∀ i j x, x ∈ G i → ∀ y, y ∈ G j → f x y ∈ G (i + j))
    (d : ℕ) (x : V) {y : V} (hy : y ∈ degreeGE G d) : f x y ∈ degreeGE G d := by
  apply degreeGE_bilinear_homogeneous_right G f hf d _ hy
  rw [homogeneousCore_eq G ⊤ (fun _ _ _ => Submodule.mem_top)]
  exact Submodule.mem_top

/-- Killing all degrees at least `d` leaves a genuinely finite-dimensional
quotient when the original homogeneous pieces are finite dimensional. -/
theorem finiteDimensional_quotient_of_degreeGE_le [∀ n, FiniteDimensional k (G n)]
    (S : Submodule k V) (d : ℕ) (hS : degreeGE G d ≤ S) :
    FiniteDimensional k (V ⧸ S) := by
  let T : Submodule k (V ⧸ S) := ⨆ n : Fin d, quotientGrading G S n
  have hT : T = ⊤ := by
    classical
    apply top_unique
    intro q _
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    rw [← DirectSum.sum_support_decompose G x, map_sum]
    apply Submodule.sum_mem
    intro n _
    by_cases hn : n < d
    · exact Submodule.mem_iSup_of_mem (⟨n, hn⟩ : Fin d)
        ⟨DirectSum.decompose G x n, (DirectSum.decompose G x n).2, rfl⟩
    · have hz : S.mkQ (DirectSum.decompose G x n) = 0 := by
        apply (Submodule.Quotient.mk_eq_zero S).mpr
        exact hS (mem_degreeGE G (by omega) (DirectSum.decompose G x n).2)
      rw [hz]
      exact T.zero_mem
  have : FiniteDimensional k T := inferInstance
  exact FiniteDimensional.of_injective (LinearMap.id.codRestrict T (fun x => by
    rw [hT]; exact Submodule.mem_top)) (fun _ _ h => congrArg Subtype.val h)

end GradedHilbert

namespace LieIdeal

open GradedHilbert

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable (G : ℕ → Submodule k L) [GradedLieAlgebra G]

def degreeGE (d : ℕ) : LieIdeal k L where
  __ := GradedHilbert.degreeGE G d
  lie_mem hy := by
    let _ := LieRing.ofAssociativeRing (A := Module.End k L)
    exact degreeGE_bilinear_right G (LieAlgebra.ad k L).toLinearMap
      (fun _ _ _ hx _ hy => SetLike.GradedBracket.bracket_mem hx hy) d _ hy

theorem degreeGE_isHomogeneous (d : ℕ) : (degreeGE G d).toSubmodule.IsHomogeneous G :=
  GradedHilbert.degreeGE_isHomogeneous G d

end LieIdeal
