/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Transporting an actual homogeneous decomposition along a linear equivalence -/

namespace DirectSum

noncomputable section

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W] [DecidableEq ι]

def comapPiecesEquiv (e : V ≃ₗ[k] W) (G : ι → Submodule k W) :
    (⨁ j, (G j).comap e.toLinearMap) ≃ₗ[k] ⨁ j, G j :=
  congrLinearEquiv (fun j => LinearEquiv.ofSubmodule' e (G j))

theorem coe_comapPiecesEquiv (e : V ≃ₗ[k] W) (G : ι → Submodule k W)
    (z : ⨁ j, (G j).comap e.toLinearMap) :
    coeLinearMap G (comapPiecesEquiv e G z) =
      e (coeLinearMap (fun j => (G j).comap e.toLinearMap) z) := by
  have h : (coeLinearMap G).comp (comapPiecesEquiv e G).toLinearMap =
      e.toLinearMap.comp (coeLinearMap (fun j => (G j).comap e.toLinearMap)) := by
    rw [comapPiecesEquiv, congrLinearEquiv_toLinearMap]
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, lmap_lof, coeLinearMap_lof]
    rfl
  exact LinearMap.congr_fun h z

/-- Pull back a decomposition without changing its canonical recomposition map. -/
@[instance_reducible]
def comapDecomposition (e : V ≃ₗ[k] W) (G : ι → Submodule k W)
    [Decomposition G] : Decomposition (fun j => (G j).comap e.toLinearMap) where
  decompose' x := (comapPiecesEquiv e G).symm (decompose G (e x))
  left_inv x := by
    change coeLinearMap (fun j => (G j).comap e.toLinearMap)
      ((comapPiecesEquiv e G).symm (decompose G (e x))) = x
    apply e.injective
    rw [← coe_comapPiecesEquiv, LinearEquiv.apply_symm_apply]
    exact Decomposition.left_inv (e x)
  right_inv z := by
    change (comapPiecesEquiv e G).symm
      (decompose G (e (coeLinearMap (fun j => (G j).comap e.toLinearMap) z))) = z
    apply (comapPiecesEquiv e G).injective
    rw [LinearEquiv.apply_symm_apply, ← coe_comapPiecesEquiv]
    exact Decomposition.right_inv (comapPiecesEquiv e G z)

theorem comapDecomposition_component (e : V ≃ₗ[k] W) (G : ι → Submodule k W)
    [Decomposition G] (x : V) (j : ι) :
    letI := comapDecomposition e G
    (decompose (fun j => (G j).comap e.toLinearMap) x j : V) =
      e.symm (decompose G (e x) j) := by
  rfl

end

end DirectSum

namespace GradedAlgebra

noncomputable section

variable {k A B ι : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable [DecidableEq ι] [AddMonoid ι]

/-- Transport a genuine algebra grading along an algebra equivalence. -/
@[instance_reducible]
def comapEquiv (e : A ≃ₐ[k] B) (G : ι → Submodule k B) [GradedAlgebra G] :
    GradedAlgebra (fun n => (G n).comap e.toLinearMap) where
  __ := DirectSum.comapDecomposition e.toLinearEquiv G
  one_mem := by
    change e 1 ∈ G 0
    rw [map_one]
    exact SetLike.one_mem_graded G
  mul_mem := by
    intro i j a b ha hb
    change e (a * b) ∈ G (i + j)
    rw [map_mul]
    exact SetLike.mul_mem_graded ha hb

end

end GradedAlgebra
