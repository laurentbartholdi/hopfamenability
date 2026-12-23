/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProduct

/-! # The universal property of the smash product -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

universe u v w x

variable {k : Type u} {H : Type v} {R : Type w} {S : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R] [IsHopfModuleAlgebra k H R]
variable [Ring S] [Algebra k S]

/-- The cross relation holds in the constructed smash product. -/
theorem includeRight_mul_includeLeft (a : H) (r : R) :
    includeRight (k := k) a * includeLeft r =
      ∑ i ∈ (ℛ k a).index,
        includeLeft ((ℛ k a).left i • r) * includeRight ((ℛ k a).right i) := by
  apply (tensorEquiv (k := k) (R := R) (H := H)).injective
  simp only [map_sum, includeLeft_mul_includeRight, tensorEquiv_tmul]
  change smashMul ((1 : R) ⊗ₜ[k] a) (r ⊗ₜ[k] (1 : H)) = _
  simp only [smashMul_tmul (ℛ k a), one_mul, mul_one]

/-- The linear map prescribed by maps on the two normal-form factors. -/
def liftLinear (f : R →ₐ[k] S) (g : H →ₐ[k] S) : SmashProduct k R H →ₗ[k] S :=
  (TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap)).comp
    tensorEquiv.toLinearMap

@[simp]
theorem liftLinear_tmul (f : R →ₐ[k] S) (g : H →ₐ[k] S) (r : R) (a : H) :
    liftLinear f g (tmul r a) = f r * g a := rfl

/-- The cross relation needed to extend two algebra maps to a smash product. -/
def SatisfiesCrossRelation (f : R →ₐ[k] S) (g : H →ₐ[k] S) : Prop :=
  ∀ a r, g a * f r = ∑ i ∈ (ℛ k a).index, f ((ℛ k a).left i • r) * g ((ℛ k a).right i)

theorem liftLinear_mul (f : R →ₐ[k] S) (g : H →ₐ[k] S)
    (h : SatisfiesCrossRelation f g) (x y : SmashProduct k R H) :
    liftLinear f g (x * y) = liftLinear f g x * liftLinear f g y := by
  let l : R ⊗[k] H →ₗ[k] S :=
    TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap)
  suffices ∀ x y : R ⊗[k] H, l (smashMul x y) = l x * l y from this x y
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_mul]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | tmul s b =>
      rw [smashMul_tmul (ℛ k a), map_sum]
      change (∑ i ∈ (ℛ k a).index, f (r * ((ℛ k a).left i • s)) *
        g ((ℛ k a).right i * b)) = (f r * g a) * (f s * g b)
      simp only [map_mul]
      calc
        _ = f r * (∑ i ∈ (ℛ k a).index,
              f ((ℛ k a).left i • s) * g ((ℛ k a).right i)) * g b := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by rw [← h a s]; simp only [mul_assoc]

/-- The universal algebra map from an actual smash product. -/
def lift (f : R →ₐ[k] S) (g : H →ₐ[k] S) (h : SatisfiesCrossRelation f g) :
    SmashProduct k R H →ₐ[k] S :=
  AlgHom.ofLinearMap (liftLinear f g)
    (by change f 1 * g 1 = 1; simp) (liftLinear_mul f g h)

@[simp]
theorem lift_tmul (f : R →ₐ[k] S) (g : H →ₐ[k] S) (h : SatisfiesCrossRelation f g)
    (r : R) (a : H) : lift f g h (tmul r a) = f r * g a := rfl

@[simp]
theorem lift_includeLeft (f : R →ₐ[k] S) (g : H →ₐ[k] S)
    (h : SatisfiesCrossRelation f g) (r : R) :
    lift f g h (includeLeft r) = f r := by simp

@[simp]
theorem lift_includeRight (f : R →ₐ[k] S) (g : H →ₐ[k] S)
    (h : SatisfiesCrossRelation f g) (a : H) :
    lift f g h (includeRight a) = g a := by simp

end

end HopfAmenability.SmashProduct
