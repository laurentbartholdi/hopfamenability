/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricHopfAlgebra
public import ExtensiveAmenability.HopfModuleAlgebra
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib

/-!
# Extending a cocommutative Hopf action to the symmetric algebra

The universal property is applied to the commutative convolution algebra
of linear maps from the acting Hopf algebra. This construction works in
arbitrary characteristic and does not choose a basis.
-/

@[expose] public section

namespace HopfAmenability

open Coalgebra TensorProduct

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

local notation "R" => SymmetricAlgebra k M

/-- The action on generators, valued in the convolution algebra. -/
def symmetricActionGenerator : M →ₗ[k] WithConv (A →ₗ[k] R) where
  toFun m := WithConv.toConv {
    toFun := fun a => SymmetricAlgebra.ι k M (a • m)
    map_add' := by intros; simp [add_smul]
    map_smul' := by intros; simp [smul_assoc] }
  map_add' := by
    intro m n
    apply WithConv.ext
    ext a
    simp [smul_add]
  map_smul' := by
    intro c m
    apply WithConv.ext
    ext a
    simp [smul_comm a c]

/-- The multiplicative extension into the convolution algebra. -/
def symmetricActionHom : R →ₐ[k] WithConv (A →ₗ[k] R) :=
  SymmetricAlgebra.lift (symmetricActionGenerator (k := k) (A := A) (M := M))

/-- The induced bilinear action, before packaging its module laws. -/
def symmetricAction : A →ₗ[k] R →ₗ[k] R :=
  ((WithConv.linearEquiv k (A →ₗ[k] R)).toLinearMap.comp
    (symmetricActionHom (k := k) (A := A) (M := M)).toLinearMap).flip

theorem symmetricAction_apply (a : A) (r : R) :
    symmetricAction a r = symmetricActionHom (k := k) (A := A) r a := rfl

@[simp]
theorem symmetricAction_ι (a : A) (m : M) :
    symmetricAction a (SymmetricAlgebra.ι k M m) =
      SymmetricAlgebra.ι k M (a • m) := by
  rw [symmetricAction_apply, symmetricActionHom, SymmetricAlgebra.lift_ι_apply]
  rfl

@[simp]
theorem symmetricAction_algebraMap (a : A) (c : k) :
    symmetricAction a (algebraMap k R c) =
      algebraMap k R (c * Coalgebra.counit a) := by
  rw [symmetricAction_apply, AlgHom.commutes, LinearMap.convAlgebraMap_apply]
  simp [Algebra.smul_def]

@[simp]
theorem symmetricAction_one (a : A) :
    symmetricAction (k := k) (M := M) a 1 =
      algebraMap k R (Coalgebra.counit a) := by
  rw [symmetricAction_apply, map_one, LinearMap.convOne_apply]

/-- The module-algebra identity in a finite coproduct representation. -/
theorem symmetricAction_mul_repr {ι : Type*} {a : A}
    (d : Coalgebra.Repr k a ι) (r s : R) :
    symmetricAction a (r * s) =
      ∑ i ∈ d.index, symmetricAction (d.left i) r * symmetricAction (d.right i) s := by
  simp only [symmetricAction_apply, map_mul, d.convMul_apply]

theorem symmetricAction_one_left (r : R) :
    symmetricAction (1 : A) r = r := by
  induction r using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι m => simp
  | add r s hr hs => simp [hr, hs]
  | mul r s hr hs =>
    rw [symmetricAction_apply, map_mul, LinearMap.convMul_apply]
    simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact congrArg₂ (· * ·) hr hs

/-- A coproduct representation for a product, retaining the two indices. -/
def coproductProductRepr {ι κ : Type*} {a b : A}
    (da : Coalgebra.Repr k a ι) (db : Coalgebra.Repr k b κ) :
    Coalgebra.Repr k (a * b) (ι × κ) where
  index := da.index ×ˢ db.index
  left i := da.left i.1 * db.left i.2
  right i := da.right i.1 * db.right i.2
  eq := by
    rw [Bialgebra.comul_mul, ← da.eq, ← db.eq]
    simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact Finset.sum_comm

/-- Associativity of the induced action. -/
theorem symmetricAction_mul (a b : A) (r : R) :
    symmetricAction (a * b) r = symmetricAction a (symmetricAction b r) := by
  induction r using SymmetricAlgebra.induction generalizing a b with
  | algebraMap c =>
    rw [symmetricAction_algebraMap, symmetricAction_algebraMap,
      symmetricAction_algebraMap, Bialgebra.counit_mul]
    congr 1
    ring
  | ι m => simp [mul_smul]
  | add r s hr hs => simp [hr, hs]
  | mul r s hr hs =>
    let da := ℛ k a
    let db := ℛ k b
    rw [symmetricAction_mul_repr (coproductProductRepr da db)]
    rw [symmetricAction_mul_repr db]
    simp only [coproductProductRepr, Finset.sum_product, map_sum,
      symmetricAction_mul_repr da, hr, hs]
    exact Finset.sum_comm

/-- The actual induced module structure, kept explicit to avoid scalar-action diamonds. -/
@[instance_reducible]
def symmetricModule : Module A R where
  smul := fun a r => symmetricAction a r
  one_smul := symmetricAction_one_left
  mul_smul := symmetricAction_mul
  smul_zero a := (symmetricAction a).map_zero
  smul_add a r s := (symmetricAction a).map_add r s
  add_smul a b r := congrArg (fun f : R →ₗ[k] R => f r)
    ((symmetricAction (k := k) (M := M)).map_add a b)
  zero_smul r := congrArg (fun f : R →ₗ[k] R => f r)
    (symmetricAction (k := k) (A := A) (M := M)).map_zero

scoped[SymmetricHopfAction] attribute [instance 50] HopfAmenability.symmetricModule

open scoped SymmetricHopfAction

instance symmetricModule_isScalarTower : IsScalarTower k A R where
  smul_assoc c a r := congrArg (fun f : R →ₗ[k] R => f r)
    ((symmetricAction (k := k) (M := M)).map_smul c a)

@[simp]
theorem symmetric_smul_ι (a : A) (m : M) :
    a • SymmetricAlgebra.ι k M m = SymmetricAlgebra.ι k M (a • m) :=
  symmetricAction_ι a m

instance symmetricModule_isHopfModuleAlgebra : IsHopfModuleAlgebra k A R where
  smul_one := symmetricAction_one
  smul_mul a r s := by
    change symmetricAction a (r * s) = _
    rw [symmetricAction_mul_repr (ℛ k a), diagonalHopfActionBy_tmul (ℛ k a)]
    simp only [map_sum, LinearMap.mul'_apply]
    rfl

end

end HopfAmenability
