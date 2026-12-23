/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.HopfModuleAlgebra

/-! # The smash product of a Hopf-module algebra -/

open Coalgebra TensorProduct

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Ring R] [Algebra k R]
variable [Module H R] [IsScalarTower k H R]

/-- Multiplication by a coefficient on the first tensor factor. -/
def smashCoefficientRepresentation : R →ₐ[k] Module.End k (R ⊗[k] H) :=
  (Module.End.rTensorAlgHom k R H).comp (Algebra.lmul k R)

omit [Module H R] [IsScalarTower k H R] in
@[simp]
theorem smashCoefficientRepresentation_tmul (r s : R) (a : H) :
    smashCoefficientRepresentation r (s ⊗ₜ[k] a) = (r * s) ⊗ₜ[k] a := rfl

/-- The bilinear smash multiplication on the underlying tensor space. -/
def smashMul : R ⊗[k] H →ₗ[k] R ⊗[k] H →ₗ[k] R ⊗[k] H :=
  TensorProduct.lift
    (((LinearMap.mul k (Module.End k (R ⊗[k] H))).comp
      (smashCoefficientRepresentation (k := k) (H := H)).toLinearMap).compl₂
        (diagonalHopfRepresentation (k := k) (H := H) (M := R) (Q := H)).toLinearMap)

theorem smashMul_tmul {ι : Type*} {a : H} (d : Coalgebra.Repr k a ι)
    (r s : R) (b : H) :
    smashMul (r ⊗ₜ[k] a) (s ⊗ₜ[k] b) =
      ∑ i ∈ d.index, (r * (d.left i • s)) ⊗ₜ[k] (d.right i * b) := by
  change smashCoefficientRepresentation r
    (diagonalHopfRepresentation a (s ⊗ₜ[k] b)) = _
  rw [diagonalHopfRepresentation_apply, diagonalHopfActionBy_tmul d]
  simp only [map_sum]
  rfl

theorem smashMul_one_left (x : R ⊗[k] H) :
    smashMul ((1 : R) ⊗ₜ[k] (1 : H)) x = x := by
  change smashCoefficientRepresentation (1 : R) (diagonalHopfRepresentation (1 : H) x) = x
  simp

variable [IsHopfModuleAlgebra k H R]

theorem smashMul_one_right (x : R ⊗[k] H) :
    smashMul x ((1 : R) ⊗ₜ[k] (1 : H)) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r a =>
    rw [smashMul_tmul (ℛ k a)]
    have hc := congrArg ((LinearMap.toSpanSingleton k R r).rTensor H)
      (Coalgebra.sum_counit_tmul_eq (ℛ k a))
    simpa only [map_sum, LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply,
      one_smul, mul_one, IsHopfModuleAlgebra.smul_one (k := k),
      Algebra.mul_smul_comm, Algebra.algebraMap_eq_smul_one] using hc

omit [IsHopfModuleAlgebra k H R] in
/-- Coassociativity after acting in two coefficient slots and multiplying
the remaining Hopf slot. -/
theorem coproduct_smul_smul_assoc {ι : Type*} {a : H} (d : Coalgebra.Repr k a ι)
    (s t : R) (b : H) :
    (∑ i ∈ d.index, ∑ j ∈ (ℛ k (d.left i)).index,
      (((ℛ k (d.left i)).left j • s) * ((ℛ k (d.left i)).right j • t)) ⊗ₜ[k]
        (d.right i * b)) =
      ∑ i ∈ d.index, ∑ j ∈ (ℛ k (d.right i)).index,
        ((d.left i • s) * ((ℛ k (d.right i)).left j • t)) ⊗ₜ[k]
          ((ℛ k (d.right i)).right j * b) := by
  let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] R ⊗[k] H :=
    (TensorProduct.map (LinearMap.mul' k R) (LinearMap.mulRight k b)).comp
      ((TensorProduct.assoc k R R H).symm.toLinearMap.comp
        (TensorProduct.map ((Algebra.lsmul k k R).toLinearMap.flip s)
          (TensorProduct.map ((Algebra.lsmul k k R).toLinearMap.flip t) LinearMap.id)))
  have hc := congrArg f (Coalgebra.sum_tmul_tmul_eq d
    (fun i => ℛ k (d.left i)) (fun i => ℛ k (d.right i)))
  simpa only [f, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.mul'_apply, LinearMap.mulRight_apply] using hc

theorem smashMul_assoc_tmul (r s t : R) (a b c : H) :
    smashMul (smashMul (r ⊗ₜ[k] a) (s ⊗ₜ[k] b)) (t ⊗ₜ[k] c) =
      smashMul (r ⊗ₜ[k] a) (smashMul (s ⊗ₜ[k] b) (t ⊗ₜ[k] c)) := by
  let da := ℛ k a
  let db := ℛ k b
  have hl : smashMul (smashMul (r ⊗ₜ[k] a) (s ⊗ₜ[k] b)) (t ⊗ₜ[k] c) =
      ∑ i ∈ da.index, ∑ j ∈ (ℛ k (da.right i)).index, ∑ l ∈ db.index,
        ((r * (da.left i • s)) *
          ((ℛ k (da.right i)).left j • (db.left l • t))) ⊗ₜ[k]
            ((ℛ k (da.right i)).right j * (db.right l * c)) := by
    rw [smashMul_tmul da]
    simp only [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smashMul_tmul ((ℛ k (da.right i)).mul db)]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
      Coalgebra.Repr.mul_right, Finset.sum_product, mul_smul, mul_assoc]
  have hr : smashMul (r ⊗ₜ[k] a) (smashMul (s ⊗ₜ[k] b) (t ⊗ₜ[k] c)) =
      ∑ l ∈ db.index, ∑ i ∈ da.index, ∑ j ∈ (ℛ k (da.left i)).index,
        (r * (((ℛ k (da.left i)).left j • s) *
          ((ℛ k (da.left i)).right j • (db.left l • t)))) ⊗ₜ[k]
            (da.right i * (db.right l * c)) := by
    rw [smashMul_tmul db]
    simp only [map_sum, smashMul_tmul da, hopf_smul_mul (ℛ k _),
      Finset.mul_sum, sum_tmul]
  rw [hl, hr]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hc := congrArg (smashCoefficientRepresentation (k := k) r)
    (coproduct_smul_smul_assoc da s (db.left l • t) (db.right l * c))
  simpa only [map_sum, smashCoefficientRepresentation_tmul, mul_assoc] using hc.symm

theorem smashMul_assoc (x y z : R ⊗[k] H) :
    smashMul (smashMul x y) z = smashMul x (smashMul y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul s b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul t c => exact smashMul_assoc_tmul r s t a b c

/-- The smash product has the tensor product as its underlying vector space;
the type synonym keeps its multiplication separate from the tensor algebra. -/
def SmashProduct (k : Type u) (R : Type w) (H : Type v)
    [Field k] [Ring R] [Algebra k R] [Ring H] [HopfAlgebra k H] := R ⊗[k] H

namespace SmashProduct

instance : AddCommGroup (SmashProduct k R H) :=
  inferInstanceAs (AddCommGroup (R ⊗[k] H))

instance : Module k (SmashProduct k R H) :=
  inferInstanceAs (Module k (R ⊗[k] H))

instance : Ring (SmashProduct k R H) where
  __ := (inferInstance : AddCommGroup (SmashProduct k R H))
  one := (1 : R) ⊗ₜ[k] (1 : H)
  mul := fun x y => smashMul x y
  mul_assoc := smashMul_assoc
  one_mul := smashMul_one_left
  mul_one := smashMul_one_right
  left_distrib x y z := (smashMul x).map_add y z
  right_distrib x y z := congrArg (fun f : R ⊗[k] H →ₗ[k] R ⊗[k] H => f z)
    ((smashMul (k := k) (H := H) (R := R)).map_add x y)
  zero_mul x := congrArg (fun f : R ⊗[k] H →ₗ[k] R ⊗[k] H => f x)
    (smashMul (k := k) (H := H) (R := R)).map_zero
  mul_zero x := (smashMul x).map_zero

instance : Algebra k (SmashProduct k R H) :=
  Algebra.ofModule
    (fun c x y => congrArg (fun f : R ⊗[k] H →ₗ[k] R ⊗[k] H => f y)
      ((smashMul (k := k) (H := H) (R := R)).map_smul c x))
    (fun c x y => (smashMul x).map_smul c y)

/-- The normal-form vector-space identification of the smash product. -/
def tensorEquiv : SmashProduct k R H ≃ₗ[k] R ⊗[k] H := LinearEquiv.refl k _

/-- A pure tensor in the smash product. -/
def tmul (r : R) (h : H) : SmashProduct k R H := r ⊗ₜ[k] h

@[simp]
theorem tensorEquiv_tmul (r : R) (h : H) :
    tensorEquiv (tmul (k := k) r h) = r ⊗ₜ[k] h := rfl

/-- The concrete smash action is `(r # a) s = r * (a • s)`. -/
def actionTensorLinear : R ⊗[k] H →ₗ[k] Module.End k R :=
  TensorProduct.lift
    (((LinearMap.mul k (Module.End k R)).comp (Algebra.lmul k R).toLinearMap).compl₂
      (Algebra.lsmul k k R : H →ₐ[k] Module.End k R).toLinearMap)

omit [IsHopfModuleAlgebra k H R] in
@[simp]
theorem actionTensorLinear_tmul (r s : R) (h : H) :
    actionTensorLinear (r ⊗ₜ[k] h) s = r * (h • s) := rfl

/-- The action in smash-product coordinates. -/
def actionLinear : SmashProduct k R H →ₗ[k] Module.End k R :=
  actionTensorLinear.comp tensorEquiv.toLinearMap

@[simp]
theorem actionLinear_tmul (r s : R) (h : H) :
    actionLinear (tmul (k := k) r h) s = r * (h • s) := rfl

theorem actionLinear_one :
    actionLinear (1 : SmashProduct k R H) = 1 := by
  apply LinearMap.ext
  intro r
  change (1 : R) * ((1 : H) • r) = r
  simp

theorem actionLinear_mul (x y : SmashProduct k R H) :
    actionLinear (x * y) = actionLinear x * actionLinear y := by
  suffices h : ∀ x y : R ⊗[k] H,
      actionTensorLinear (smashMul x y) = actionTensorLinear x * actionTensorLinear y from
    h x y
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
    | tmul s b =>
      apply LinearMap.ext
      intro t
      rw [smashMul_tmul (ℛ k a)]
      change actionTensorLinear (∑ i ∈ (ℛ k a).index,
        (r * ((ℛ k a).left i • s)) ⊗ₜ[k] ((ℛ k a).right i * b)) t =
          r * (a • (s * (b • t)))
      simp only [map_sum, LinearMap.sum_apply, actionTensorLinear_tmul,
        hopf_smul_mul (ℛ k a), Finset.mul_sum, mul_smul, mul_assoc]

/-- The smash action, bundled with its actual algebra laws. -/
def action : SmashProduct k R H →ₐ[k] Module.End k R :=
  AlgHom.ofLinearMap actionLinear actionLinear_one actionLinear_mul

/-- The canonical module acted on by its smash product. -/
@[instance_reducible]
def module : Module (SmashProduct k R H) R := Module.compHom R
  (action (k := k) (H := H) (R := R)).toRingHom

scoped[SmashProductAction] attribute [instance] HopfAmenability.SmashProduct.module

open scoped SmashProductAction

instance : IsScalarTower k (SmashProduct k R H) R :=
  IsScalarTower.of_algebraMap_smul (fun c r => by
    change action (algebraMap k (SmashProduct k R H) c) r = c • r
    rw [AlgHom.commutes, Module.algebraMap_end_apply])

@[simp]
theorem tmul_smul (r s : R) (h : H) :
    tmul (k := k) r h • s = r * (h • s) := rfl

/-- The coefficient-algebra embedding into the smash product. -/
def includeLeft : R →ₐ[k] SmashProduct k R H :=
  AlgHom.ofLinearMap
    (tensorEquiv.symm.toLinearMap.comp ((TensorProduct.mk k R H).flip 1)) rfl
    (fun r s => by
      change (r * s) ⊗ₜ[k] (1 : H) =
        smashCoefficientRepresentation r
          (diagonalHopfRepresentation (1 : H) (s ⊗ₜ[k] (1 : H)))
      rw [map_one]
      rfl)

@[simp]
theorem includeLeft_apply (r : R) : includeLeft (k := k) (H := H) r = tmul r 1 := rfl

/-- The acting-Hopf-algebra embedding into the smash product. -/
def includeRight : H →ₐ[k] SmashProduct k R H :=
  AlgHom.ofLinearMap
    (tensorEquiv.symm.toLinearMap.comp (TensorProduct.mk k R H 1)) rfl
    (fun a b => by
      change (1 : R) ⊗ₜ[k] (a * b) =
        smashMul ((1 : R) ⊗ₜ[k] a) ((1 : R) ⊗ₜ[k] b)
      rw [smashMul_tmul (ℛ k a)]
      have hc := congrArg
        (TensorProduct.map (Algebra.linearMap k R) (LinearMap.mulRight k b))
        (Coalgebra.sum_counit_tmul_eq (ℛ k a))
      simpa only [map_sum, TensorProduct.map_tmul, Algebra.linearMap_apply,
        LinearMap.mulRight_apply, map_one, one_mul,
        IsHopfModuleAlgebra.smul_one (k := k)] using hc.symm)

@[simp]
theorem includeRight_apply (a : H) : includeRight (k := k) (R := R) a = tmul 1 a := rfl

@[simp]
theorem includeLeft_smul (r s : R) : includeLeft (k := k) (H := H) r • s = r * s := by
  rw [includeLeft_apply, tmul_smul, one_smul]

@[simp]
theorem includeRight_smul (a : H) (r : R) :
    includeRight (k := k) (R := R) a • r = a • r := by
  rw [includeRight_apply, tmul_smul, one_mul]

theorem includeLeft_mul_includeRight (r : R) (a : H) :
    includeLeft (k := k) r * includeRight a = tmul r a := by
  change smashCoefficientRepresentation r
    (diagonalHopfRepresentation (1 : H) ((1 : R) ⊗ₜ[k] a)) = r ⊗ₜ[k] a
  rw [map_one]
  change (r * 1) ⊗ₜ[k] a = r ⊗ₜ[k] a
  rw [mul_one]

end SmashProduct

end

end HopfAmenability
