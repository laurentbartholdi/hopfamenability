/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertMass
import Mathlib.Algebra.DirectSum.Module

/-! # Homogeneous bases and uniqueness of a grading from homogeneous basis data -/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

def componentProjection (n : ℕ) : V →ₗ[k] V :=
  (G n).subtype.comp ((DirectSum.component k ℕ (fun n => G n) n).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap)

@[simp]
theorem componentProjection_apply (n : ℕ) (x : V) :
    componentProjection G n x = (DirectSum.decompose G x n : V) := rfl

theorem grading_eq_of_basis {ι : Type*} (b : Module.Basis ι k V) (d : ι → ℕ)
    (H : ℕ → Submodule k V) [DirectSum.Decomposition H]
    (hG : ∀ i, b i ∈ G (d i)) (hH : ∀ i, b i ∈ H (d i)) : G = H := by
  classical
  have hp (n : ℕ) : componentProjection G n = componentProjection H n := by
    apply b.ext
    intro i
    simp only [componentProjection_apply]
    by_cases hi : d i = n
    · subst n
      rw [DirectSum.decompose_of_mem_same G (hG i),
        DirectSum.decompose_of_mem_same H (hH i)]
    · rw [DirectSum.decompose_of_mem_ne G (hG i) hi,
        DirectSum.decompose_of_mem_ne H (hH i) hi]
  funext n
  apply le_antisymm
  · intro x hx
    have h := LinearMap.congr_fun (hp n) x
    simp only [componentProjection_apply, DirectSum.decompose_of_mem_same G hx] at h
    rw [h]
    exact (DirectSum.decompose H x n).2
  · intro x hx
    have h := LinearMap.congr_fun (hp n) x
    simp only [componentProjection_apply, DirectSum.decompose_of_mem_same H hx] at h
    rw [← h]
    exact (DirectSum.decompose G x n).2

theorem preservesComponents_of_basis {ι W : Type*} [AddCommGroup W] [Module k W]
    (H : ℕ → Submodule k W) [DirectSum.Decomposition H]
    (b : Module.Basis ι k V) (d : ι → ℕ) (f : V →ₗ[k] W)
    (hb : ∀ i, b i ∈ G (d i)) (hf : ∀ i, f (b i) ∈ H (d i)) :
    PreservesComponents G H f := by
  classical
  intro n x
  have hmap : f.comp (componentProjection G n) = (componentProjection H n).comp f := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, componentProjection_apply]
    by_cases hi : d i = n
    · subst n
      rw [DirectSum.decompose_of_mem_same G (hb i), DirectSum.decompose_of_mem_same H (hf i)]
    · rw [DirectSum.decompose_of_mem_ne G (hb i) hi,
        DirectSum.decompose_of_mem_ne H (hf i) hi, map_zero]
  exact LinearMap.congr_fun hmap x

variable [∀ n, FiniteDimensional k (G n)]

def homogeneousBasisIndex := Σ n, Fin (Module.finrank k (G n))

def homogeneousBasis : Module.Basis (homogeneousBasisIndex G) k V :=
  (DirectSum.Decomposition.isInternal G).collectedBasis (fun n => Module.finBasis k (G n))

theorem homogeneousBasis_mem (i : homogeneousBasisIndex G) :
    homogeneousBasis G i ∈ G i.1 :=
  (DirectSum.Decomposition.isInternal G).collectedBasis_mem _ i

theorem homogeneousBasis_degree_pos (hG : G 0 = ⊥) (i : homogeneousBasisIndex G) :
    0 < i.1 := by
  by_contra h
  have hi : i.1 = 0 := by omega
  have hz := homogeneousBasis_mem G i
  rw [hi, hG] at hz
  exact (homogeneousBasis G).ne_zero i hz

theorem homogeneousBasis_repr_eq_zero {x : V} {n : ℕ} (hx : x ∈ G n)
    (i : homogeneousBasisIndex G) (hi : n ≠ i.1) : (homogeneousBasis G).repr x i = 0 :=
  (DirectSum.Decomposition.isInternal G).collectedBasis_repr_of_mem_ne _ hi hx

variable [FiniteDimensional k V]

def finiteHomogeneousBasisEquiv : homogeneousBasisIndex G ≃ Fin (Module.finrank k V) := by
  let _ := FiniteDimensional.fintypeBasisIndex (homogeneousBasis G)
  exact Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (homogeneousBasis G)).symm

def finiteHomogeneousBasis : Module.Basis (Fin (Module.finrank k V)) k V :=
  (homogeneousBasis G).reindex (finiteHomogeneousBasisEquiv G)

def finiteHomogeneousBasisDegree (i : Fin (Module.finrank k V)) : ℕ :=
  ((finiteHomogeneousBasisEquiv G).symm i).1

theorem finiteHomogeneousBasis_mem (i : Fin (Module.finrank k V)) :
    finiteHomogeneousBasis G i ∈ G (finiteHomogeneousBasisDegree G i) := by
  simpa only [finiteHomogeneousBasis, Module.Basis.reindex_apply,
    finiteHomogeneousBasisDegree] using
    homogeneousBasis_mem G ((finiteHomogeneousBasisEquiv G).symm i)

theorem finiteHomogeneousBasisDegree_pos (hG : G 0 = ⊥) (i : Fin (Module.finrank k V)) :
    0 < finiteHomogeneousBasisDegree G i := homogeneousBasis_degree_pos G hG _

end

end GradedHilbert
