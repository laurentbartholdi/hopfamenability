/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertMass
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Rank–nullity for homogeneous maps with a degree shift -/

namespace GradedHilbert

noncomputable section

open scoped ENNReal

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]

/-- A genuine homogeneous map of degree `d`, defined on homogeneous elements. -/
def RaisesDegree (d : ℕ) (f : V →ₗ[k] W) : Prop :=
  ∀ n x, x ∈ G n → f x ∈ H (n + d)

/-- The component in degree `n+d` is exactly the image of the component in
degree `n`. No injectivity is needed. -/
theorem raisesDegree_component {d : ℕ} (f : V →ₗ[k] W) (hf : RaisesDegree G H d f)
    (n : ℕ) (x : V) :
    f (DirectSum.decompose G x n) = (DirectSum.decompose H (f x) (n + d) : W) := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ x
  · simp
  · intro j y
    by_cases hj : j = n
    · subst j
      rw [DirectSum.decompose_of_mem_same G y.2,
        DirectSum.decompose_of_mem_same H (hf n y y.2)]
    · rw [DirectSum.decompose_of_mem_ne G y.2 hj, map_zero,
        DirectSum.decompose_of_mem_ne H (hf j y y.2) (by omega)]
  · intro u v hu hv
    simpa only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      map_add] using congrArg₂ (· + ·) hu hv

theorem raisesDegree_component_of_lt {d j : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) (hj : j < d) (x : V) :
    (DirectSum.decompose H (f x) j : W) = 0 := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ x
  · simp
  · intro n y
    exact DirectSum.decompose_of_mem_ne H (hf n y y.2) (by omega)
  · intro u v hu hv
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, hu, hv, add_zero]

theorem raisesDegree_map_isHomogeneous {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} (hS : S.IsHomogeneous G) :
    (S.map f).IsHomogeneous H := by
  rintro j _ ⟨x, hx, rfl⟩
  by_cases hj : d ≤ j
  · have heq : j - d + d = j := Nat.sub_add_cancel hj
    refine ⟨DirectSum.decompose G x (j - d), hS (j - d) hx, ?_⟩
    rw [raisesDegree_component G H f hf, heq]
  · rw [raisesDegree_component_of_lt G H f hf (by omega)]
    exact (S.map f).zero_mem

theorem raisesDegree_inf_ker_isHomogeneous {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} (hS : S.IsHomogeneous G) :
    (S ⊓ LinearMap.ker f).IsHomogeneous G := by
  intro n x hx
  refine ⟨hS n hx.1, ?_⟩
  change f (DirectSum.decompose G x n) = 0
  rw [raisesDegree_component G H f hf, (show f x = 0 from hx.2), DirectSum.decompose_zero]
  rfl

def shiftPieceMap {d : ℕ} (f : V →ₗ[k] W) (hf : RaisesDegree G H d f)
    (S : Submodule k V) (n : ℕ) : piece G S n →ₗ[k] H (n + d) :=
  ((f.comp (G n).subtype).comp (piece G S n).subtype).codRestrict (H (n + d))
    (fun x => hf n x.1 x.1.2)

theorem range_shiftPieceMap {d : ℕ} (f : V →ₗ[k] W) (hf : RaisesDegree G H d f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) (n : ℕ) :
    LinearMap.range (shiftPieceMap G H f hf S n) = piece H (S.map f) (n + d) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro y ⟨x, hx, hxy⟩
    refine ⟨⟨DirectSum.decompose G x n, hS n hx⟩, ?_⟩
    apply Subtype.ext
    change f (DirectSum.decompose G x n) = (y : W)
    rw [raisesDegree_component G H f hf, hxy]
    exact DirectSum.decompose_of_mem_same H y.2

def kerShiftPieceMapEquiv {d : ℕ} (f : V →ₗ[k] W) (hf : RaisesDegree G H d f)
    (S : Submodule k V) (n : ℕ) :
    LinearMap.ker (shiftPieceMap G H f hf S n) ≃ₗ[k]
      piece G (S ⊓ LinearMap.ker f) n where
  toFun x := ⟨x.1.1, ⟨x.1.2, congrArg (fun y : H (n + d) => (y : W)) x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem piece_image_eq_bot_of_lt {d j : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) (S : Submodule k V) (hj : j < d) :
    piece H (S.map f) j = ⊥ := by
  apply bot_unique
  rintro y ⟨x, hx, hxy⟩
  apply Subtype.ext
  have hz := raisesDegree_component_of_lt G H f hf hj x
  change f x = (y : W) at hxy
  rw [hxy, DirectSum.decompose_of_mem_same H y.2] at hz
  exact hz

/-- The image has no components below the degree shift. Reindexing this
extended-nonnegative sum is valid without any convergence hypothesis. -/
theorem componentMass_image_shifted {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) (S : Submodule k V) :
    componentMass H (S.map f) =
      ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + d) * Module.finrank k (piece H (S.map f) (n + d)) := by
  unfold componentMass
  symm
  have hinj : Function.Injective (fun n : ℕ => n + d) := fun _ _ h => Nat.add_right_cancel h
  refine hinj.tsum_eq
    (f := fun j => (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece H (S.map f) j)) ?_
  intro j hj
  by_contra! hnot
  have hjd : j < d := by
    by_contra! hle
    exact hnot ⟨j - d, Nat.sub_add_cancel hle⟩
  have hz : (2 : ℝ≥0∞)⁻¹ ^ j * Module.finrank k (piece H (S.map f) j) = 0 := by
    rw [piece_image_eq_bot_of_lt G H f hf S hjd, finrank_bot, Nat.cast_zero, mul_zero]
  exact hj hz

variable [∀ n, FiniteDimensional k (G n)]

/-- Rank–nullity with the exact factor `2⁻ᵈ`. Both sides may have infinite
mass; the additive form avoids undefined subtraction of infinities. -/
theorem componentMass_map_shift_add_ker {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} (hS : S.IsHomogeneous G) :
    componentMass H (S.map f) +
        (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G (S ⊓ LinearMap.ker f) =
      (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G S := by
  rw [componentMass_image_shifted G H f hf]
  unfold componentMass
  rw [← shifted_mass, ← shifted_mass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  have hdim := (shiftPieceMap G H f hf S n).finrank_range_add_finrank_ker
  rw [range_shiftPieceMap G H f hf hS n,
    (kerShiftPieceMapEquiv G H f hf S n).finrank_eq] at hdim
  rw [← mul_add, ← Nat.cast_add, hdim]

/-- Injective homogeneous maps of arbitrary degree scale the mass of every
homogeneous subspace, not only a subspace contained in a single component. -/
theorem componentMass_map_shift_of_injective {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) (hinj : Function.Injective f)
    {S : Submodule k V} (hS : S.IsHomogeneous G) :
    componentMass H (S.map f) = (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G S := by
  have h := componentMass_map_shift_add_ker G H f hf hS
  simpa only [LinearMap.ker_eq_bot.mpr hinj, inf_bot_eq, componentMass_bot,
    mul_zero, add_zero] using h

/-- Subtraction is used only after proving the source mass finite. This is
the weighted rank–nullity formula used by the relation-kernel bound. -/
theorem componentMass_map_shift {d : ℕ} (f : V →ₗ[k] W)
    (hf : RaisesDegree G H d f) {S : Submodule k V} [FiniteDimensional k S]
    (hS : S.IsHomogeneous G) :
    componentMass H (S.map f) =
      (2 : ℝ≥0∞)⁻¹ ^ d *
        (componentMass G S - componentMass G (S ⊓ LinearMap.ker f)) := by
  have h := componentMass_map_shift_add_ker G H f hf hS
  have ht : (2 : ℝ≥0∞)⁻¹ ^ d * componentMass G S ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (componentMass_ne_top G S)
  rw [ENNReal.mul_sub (by intros; finiteness)]
  exact ENNReal.eq_sub_of_add_eq' ht h

end

end GradedHilbert
