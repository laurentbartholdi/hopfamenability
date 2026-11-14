/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradingPi
import Amenability.GradedImageMass

/-! # Componentwise maps and preservation of finite-power Hilbert mass -/

namespace GradedVector

noncomputable section

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]

def mapLinear (r : ℕ) (f : V →ₗ[k] W) : (Fin r → V) →ₗ[k] (Fin r → W) :=
  LinearMap.pi (fun i => f.comp (LinearMap.proj i))

@[simp]
theorem mapLinear_apply (r : ℕ) (f : V →ₗ[k] W) (x : Fin r → V) (i : Fin r) :
    mapLinear r f x i = f (x i) := rfl

theorem map_power (r : ℕ) (f : V →ₗ[k] W) (C : Submodule k V) :
    (power C r).map (mapLinear r f) = power (C.map f) r := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_power _ _).mpr (fun i => ⟨x i, (mem_power _ _).mp hx i, rfl⟩)
  · intro y hy
    have h : ∀ i, ∃ x ∈ C, f x = y i := fun i => (mem_power _ _).mp hy i
    choose x hx hxy using h
    exact ⟨x, (mem_power _ _).mpr hx, funext hxy⟩

theorem mapLinear_injOn_power (r : ℕ) (f : V →ₗ[k] W) (C : Submodule k V)
    (hf : Set.InjOn f C) : Set.InjOn (mapLinear r f) (power C r) := by
  intro x hx y hy hxy
  funext i
  exact hf ((mem_power _ _).mp hx i) ((mem_power _ _).mp hy i) (congrFun hxy i)

variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]
variable (H : ℕ → Submodule k W) [DirectSum.Decomposition H]

theorem mapLinear_preservesComponents (r : ℕ) (f : V →ₗ[k] W)
    (hf : GradedHilbert.PreservesComponents G H f) :
    letI := powerDecomposition G r
    letI := powerDecomposition H r
    GradedHilbert.PreservesComponents (powerGrading G r) (powerGrading H r) (mapLinear r f) := by
  intro n x
  funext i
  exact hf n (x i)

variable [∀ n, FiniteDimensional k (G n)] [∀ n, FiniteDimensional k (H n)]

theorem mass_map_of_injOn (r : ℕ) (f : V →ₗ[k] W) (hf : GradedHilbert.PreservesComponents G H f)
    (C : Submodule k V) (hinj : Set.InjOn f C) (Z : Submodule k (Fin r → V))
    (hZC : Z ≤ power C r)
    (hZ : letI := powerDecomposition G r; Z.IsHomogeneous (powerGrading G r)) :
    mass H (Z.map (mapLinear r f)) = mass G Z := by
  let _ := powerDecomposition G r
  let _ := powerDecomposition H r
  rw [mass_eq_componentMass H r, mass_eq_componentMass G r]
  exact GradedHilbert.componentMass_map_of_injOn (powerGrading G r) (powerGrading H r)
    (mapLinear r f) (mapLinear_preservesComponents G H r f hf) hZ
    ((mapLinear_injOn_power r f C hinj).mono hZC)

end

end GradedVector
