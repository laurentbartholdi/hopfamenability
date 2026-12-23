/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProduct

/-! # Compatibility of a diagonal tensor action with coefficient multiplication -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w x

variable {k : Type u} {H : Type v} {R : Type w} {N : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R]
variable [AddCommGroup N] [Module k N] [Module H N] [IsScalarTower k H N]

/-- In a cocommutative coalgebra, swapping a finite coproduct representation
represents the same element. -/
def cocommutativeSwapRepr [Coalgebra.IsCocomm k H] {ι : Type*} {a : H}
    (d : Coalgebra.Repr k a ι) : Coalgebra.Repr k a ι where
  index := d.index
  left := d.right
  right := d.left
  eq := by
    have hc := congrArg (TensorProduct.comm k H H) d.eq
    simpa only [map_sum, TensorProduct.comm_tmul, Coalgebra.comm_comul] using hc

theorem diagonalHopfActionBy_one_tmul (a : H) (n : N) :
    diagonalHopfActionBy (k := k) (H := H) a ((1 : R) ⊗ₜ[k] n) =
      (1 : R) ⊗ₜ[k] (a • n) := by
  rw [diagonalHopfActionBy_tmul (ℛ k a)]
  have hc := congrArg
    (TensorProduct.map (Algebra.linearMap k R)
      ((Algebra.lsmul k k N).toLinearMap.flip n))
    (Coalgebra.sum_counit_tmul_eq (ℛ k a))
  simpa only [map_sum, TensorProduct.map_tmul, Algebra.linearMap_apply,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply,
    map_one, IsHopfModuleAlgebra.smul_one (k := k)] using hc

theorem diagonalHopfActionBy_tmul_one (a : H) (n : N) :
    diagonalHopfActionBy (k := k) (H := H) a (n ⊗ₜ[k] (1 : R)) =
      (a • n) ⊗ₜ[k] (1 : R) := by
  rw [diagonalHopfActionBy_tmul (ℛ k a)]
  have hc := congrArg
    (TensorProduct.map ((Algebra.lsmul k k N).toLinearMap.flip n)
      (Algebra.linearMap k R))
    (Coalgebra.sum_tmul_counit_eq (ℛ k a))
  simpa only [map_sum, TensorProduct.map_tmul, Algebra.linearMap_apply,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply,
    map_one, IsHopfModuleAlgebra.smul_one (k := k)] using hc

/-- The coefficient action is a module-algebra action for the diagonal
Hopf action on `R ⊗ N`. -/
theorem diagonalHopfActionBy_coefficient_smul {ι : Type*} {a : H}
    (d : Coalgebra.Repr k a ι) (r : R) (z : R ⊗[k] N) :
    diagonalHopfActionBy (k := k) (H := H) a (r • z) =
      ∑ i ∈ d.index, (d.left i • r) •
        diagonalHopfActionBy (k := k) (H := H) (d.right i) z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [smul_add, map_add, hz, hw, Finset.sum_add_distrib]
  | tmul s n =>
    have hc := congrArg
      (TensorProduct.map (LinearMap.id : R →ₗ[k] R)
        ((Algebra.lsmul k k N).toLinearMap.flip n))
      (coproduct_smul_smul_assoc d r s 1)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply, mul_one] at hc
    rw [smul_tmul', diagonalHopfActionBy_tmul d]
    simp only [smul_eq_mul, hopf_smul_mul (ℛ k _), sum_tmul,
      diagonalHopfActionBy_tmul (ℛ k _), Finset.smul_sum, smul_tmul']
    exact hc

end

end HopfAmenability
