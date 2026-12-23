/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib

/-! # Means on arbitrary sets

A mean is a positive normalized real linear functional on all bounded real
functions. No topology or countable additivity is imposed on the underlying set.
-/

namespace HopfAmenability

noncomputable section

variable (X : Type*)

/-- The vector space of bounded real functions on a set. -/
def boundedRealFunctions : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hC x) (hD x))⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun x => ?_⟩
    change |c * f x| ≤ |c| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Constant functions belong to the bounded-function space. -/
def boundedRealConstant (c : ℝ) : boundedRealFunctions X :=
  ⟨fun _ => c, |c|, fun _ => le_rfl⟩

/-- Indicators of arbitrary sets are bounded functions. -/
def boundedRealIndicator (s : Set X) : boundedRealFunctions X := by
  classical
  exact ⟨s.indicator (fun _ => 1), 1, fun x => by
    by_cases hx : x ∈ s <;> simp [hx]⟩

variable {X} {Y Z : Type*}

/-- Pullback of bounded functions along any map of sets. -/
def boundedRealPullback (f : X → Y) : boundedRealFunctions Y →ₗ[ℝ] boundedRealFunctions X where
  toFun g := ⟨g.1 ∘ f, by obtain ⟨C, hC⟩ := g.2; exact ⟨C, fun x => hC (f x)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem boundedRealPullback_apply (f : X → Y) (g : boundedRealFunctions Y) (x : X) :
    (boundedRealPullback f g : X → ℝ) x = g.1 (f x) := rfl

@[simp]
theorem boundedRealPullback_constant (f : X → Y) (c : ℝ) :
    boundedRealPullback f (boundedRealConstant Y c) = boundedRealConstant X c := rfl

@[simp]
theorem boundedRealPullback_indicator (f : X → Y) (s : Set Y) :
    boundedRealPullback f (boundedRealIndicator Y s) = boundedRealIndicator X (f ⁻¹' s) := by
  classical
  apply Subtype.ext
  funext x
  by_cases h : f x ∈ s <;> simp [boundedRealPullback, boundedRealIndicator, h]

/-- A finitely additive probability mean, represented by its positive
normalized functional on bounded real functions. -/
structure ProbabilityMean (X : Type*) where
  functional : boundedRealFunctions X →ₗ[ℝ] ℝ
  positive : ∀ f, (∀ x, 0 ≤ f.1 x) → 0 ≤ functional f
  normalized : functional (boundedRealConstant X 1) = 1

namespace ProbabilityMean

variable (m : ProbabilityMean X)

instance : CoeFun (ProbabilityMean X) (fun _ => boundedRealFunctions X → ℝ) :=
  ⟨fun m => m.functional⟩

@[simp]
theorem map_add (f g : boundedRealFunctions X) : m (f + g) = m f + m g :=
  m.functional.map_add f g

@[simp]
theorem map_smul (c : ℝ) (f : boundedRealFunctions X) : m (c • f) = c * m f :=
  m.functional.map_smul c f

@[simp]
theorem map_zero : m 0 = 0 := m.functional.map_zero

@[simp]
theorem map_constant (c : ℝ) : m (boundedRealConstant X c) = c := by
  have h : boundedRealConstant X c = c • boundedRealConstant X 1 := by
    apply Subtype.ext
    funext x
    simp [boundedRealConstant]
  rw [h, map_smul, show m (boundedRealConstant X 1) = 1 from m.normalized, mul_one]

theorem monotone {f g : boundedRealFunctions X} (h : ∀ x, f.1 x ≤ g.1 x) : m f ≤ m g := by
  have hp := m.positive (g - f) (fun x => sub_nonneg.mpr (h x))
  rw [m.functional.map_sub] at hp
  exact sub_nonneg.mp hp

theorem abs_apply_le (f : boundedRealFunctions X) {C : ℝ} (h : ∀ x, |f.1 x| ≤ C) :
    |m f| ≤ C := by
  apply abs_le.mpr
  constructor
  · have := m.monotone (f := boundedRealConstant X (-C)) (g := f)
      (fun x => (abs_le.mp (h x)).1)
    simpa using this
  · have := m.monotone (f := f) (g := boundedRealConstant X C)
      (fun x => (abs_le.mp (h x)).2)
    simpa using this

/-- Pushforward of a mean; all functions are pulled back before evaluation. -/
def pushforward (f : X → Y) : ProbabilityMean Y where
  functional := m.functional.comp (boundedRealPullback f)
  positive _ hg := m.positive _ (fun x => hg (f x))
  normalized := m.normalized

@[simp]
theorem pushforward_apply (f : X → Y) (g : boundedRealFunctions Y) :
    m.pushforward f g = m (boundedRealPullback f g) := rfl

/-- The Dirac mean exists at any point of the set. -/
def dirac (x : X) : ProbabilityMean X where
  functional := (LinearMap.proj x).comp (boundedRealFunctions X).subtype
  positive _ hf := hf x
  normalized := rfl

@[simp]
theorem dirac_apply (x : X) (f : boundedRealFunctions X) : dirac x f = f.1 x := rfl

theorem indicator_nonneg (s : Set X) : 0 ≤ m (boundedRealIndicator X s) := by
  apply m.positive
  intro x
  classical
  by_cases hx : x ∈ s <;> simp [boundedRealIndicator, hx]

theorem indicator_le_one (s : Set X) : m (boundedRealIndicator X s) ≤ 1 := by
  rw [← m.map_constant 1]
  apply m.monotone
  intro x
  classical
  by_cases hx : x ∈ s <;> simp [boundedRealIndicator, boundedRealConstant, hx]

end ProbabilityMean

end

end HopfAmenability
