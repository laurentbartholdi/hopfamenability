/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul

/-!
# An Engel Lie algebra has no free pair

The nonvanishing of the free Engel words needs only a two-dimensional
solvable matrix representation: `[E₀₀,E₀₁] = E₀₁`. Its use avoids both
an embedding theorem and a characteristic-zero assumption.
This file does not construct the Lie algebra of the manuscript.
-/

namespace FreeLieAlgebra

noncomputable section

variable (k : Type*) [Field k]

attribute [local instance 100] LieRing.ofAssociativeRing

private def engelMatrixU : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 0 1
private def engelMatrixV : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1

private theorem engelMatrix_lie :
    ⁅engelMatrixU k, engelMatrixV k⁆ = engelMatrixV k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [engelMatrixU, engelMatrixV, Ring.lie_def]

private def engelRepresentation :
    FreeLieAlgebra k (Fin 2) →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k :=
  FreeLieAlgebra.lift k (fun i => if i = 0 then engelMatrixU k else engelMatrixV k)

/-- Lie morphisms commute with iterated adjoint actions. -/
theorem map_iterate_ad {L M : Type*} [LieRing L] [LieAlgebra k L]
    [LieRing M] [LieAlgebra k M] (f : L →ₗ⁅k⁆ M) (a b : L) (n : ℕ) :
    f (((fun z => ⁅a, z⁆)^[n]) b) = ((fun z => ⁅f a, z⁆)^[n]) (f b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', LieHom.map_lie, ih]

/-- Every iterated adjoint of the first free generator on the second is
nonzero, including the zeroth iterate, over any field. -/
theorem iterate_ad_of_ne_zero (n : ℕ) :
    ((fun z => ⁅FreeLieAlgebra.of k (0 : Fin 2), z⁆)^[n])
      (FreeLieAlgebra.of k (1 : Fin 2)) ≠ 0 := by
  have himage : engelRepresentation k
      (((fun z => ⁅FreeLieAlgebra.of k (0 : Fin 2), z⁆)^[n])
        (FreeLieAlgebra.of k (1 : Fin 2))) = engelMatrixV k := by
    induction n with
    | zero => simp [engelRepresentation, FreeLieAlgebra.lift_of_apply]
    | succ n ih =>
        rw [Function.iterate_succ_apply', LieHom.map_lie, ih]
        simpa [engelRepresentation, FreeLieAlgebra.lift_of_apply] using engelMatrix_lie k
  intro hz
  rw [hz, map_zero] at himage
  have hentry := congrArg (fun a : Matrix (Fin 2) (Fin 2) k => a 0 1) himage
  simp [engelMatrixV] at hentry

/-- A Lie algebra in which each adjoint action is locally nilpotent admits
no injective morphism from the free Lie algebra on two generators. -/
theorem not_injective_of_ad_locallyNilpotent
    {L : Type*} [LieRing L] [LieAlgebra k L]
    (hL : ∀ a b : L, ∃ n : ℕ, ((fun z => ⁅a, z⁆)^[n]) b = 0)
    (f : FreeLieAlgebra k (Fin 2) →ₗ⁅k⁆ L) : ¬ Function.Injective f := by
  intro hf
  obtain ⟨n, hn⟩ := hL (f (FreeLieAlgebra.of k 0)) (f (FreeLieAlgebra.of k 1))
  apply iterate_ad_of_ne_zero k n
  apply hf
  rw [map_zero, map_iterate_ad, hn]

end

end FreeLieAlgebra
