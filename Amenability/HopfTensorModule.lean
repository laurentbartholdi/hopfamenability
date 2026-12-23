/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.HopfModuleCoalgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Diagonal tensor products of ordinary Hopf modules -/

namespace HopfAmenability

open Coalgebra TensorProduct

noncomputable section

universe u v w x

variable {k : Type u} {H : Type v} {M : Type w} {Q : Type x}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
variable [AddCommGroup Q] [Module k Q] [Module H Q] [IsScalarTower k H Q]

/-- The diagonal action of `H` on a tensor product of two `H`-modules. -/
def diagonalHopfAction : H ⊗[k] (M ⊗[k] Q) →ₗ[k] M ⊗[k] Q :=
  TensorProduct.map
      (hopfModuleAction (k := k) (H := H) (M := M))
      (hopfModuleAction (k := k) (H := H) (M := Q)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H M Q).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := H)).rTensor (M ⊗[k] Q)

/-- The diagonal action by a fixed element of `H`. -/
def diagonalHopfActionBy (h : H) : M ⊗[k] Q →ₗ[k] M ⊗[k] Q :=
  diagonalHopfAction ∘ₗ TensorProduct.mk k H (M ⊗[k] Q) h

theorem diagonalHopfActionBy_apply (h : H) (z : M ⊗[k] Q) :
    diagonalHopfActionBy (k := k) (H := H) h z =
      TensorProduct.map
          (hopfModuleAction (k := k) (H := H) (M := M))
          (hopfModuleAction (k := k) (H := H) (M := Q))
        (TensorProduct.tensorTensorTensorComm k H H M Q
          (Coalgebra.comul (R := k) (A := H) h ⊗ₜ[k] z)) := by
  rfl

@[simp]
theorem diagonalHopfActionBy_tmul_of_groupLike
    {g : H} (hg : IsGroupLikeElem k g) (m : M) (q : Q) :
    diagonalHopfActionBy (k := k) (H := H) g (m ⊗ₜ[k] q) =
      (g • m) ⊗ₜ[k] (g • q) := by
  rw [diagonalHopfActionBy_apply, hg.comul_eq_tmul_self]
  rfl

/-- A finite-sum formula for the diagonal action on a pure tensor. -/
theorem diagonalHopfActionBy_tmul {ι : Type*} {h : H} (d : Coalgebra.Repr k h ι)
    (m : M) (q : Q) :
    diagonalHopfActionBy (k := k) (H := H) h (m ⊗ₜ[k] q) =
      ∑ i ∈ d.index, (d.left i • m) ⊗ₜ[k] (d.right i • q) := by
  simp [diagonalHopfActionBy_apply, ← d.eq, sum_tmul]

/-- The two commuting tensor-factor representations. -/
def tensorActionRepresentation : H ⊗[k] H →ₐ[k] Module.End k (M ⊗[k] Q) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k M Q).comp (Algebra.lsmul k k M))
    ((Module.End.lTensorAlgHom k Q M).comp (Algebra.lsmul k k Q))
    (fun a b => by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul m q => rfl)

/-- The diagonal representation is the tensor representation pulled back by the coproduct. -/
def diagonalHopfRepresentation : H →ₐ[k] Module.End k (M ⊗[k] Q) :=
  tensorActionRepresentation.comp (Bialgebra.comulAlgHom k H)

theorem diagonalHopfRepresentation_apply (h : H) (z : M ⊗[k] Q) :
    diagonalHopfRepresentation h z = diagonalHopfActionBy (k := k) (H := H) h z := by
  rw [diagonalHopfActionBy_apply]
  change tensorActionRepresentation (Coalgebra.comul (R := k) h) z = _
  generalize Coalgebra.comul (R := k) h = d
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add d e hd he => simp only [map_add, LinearMap.add_apply, add_tmul, hd, he]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
    | tmul m q => rfl

/-- The diagonal module, opt-in because tensors also have a first-factor action. -/
@[instance_reducible]
def diagonalHopfModule : Module H (M ⊗[k] Q) :=
  Module.compHom (M ⊗[k] Q)
    (diagonalHopfRepresentation (k := k) (H := H) (M := M) (Q := Q)).toRingHom

theorem diagonalHopfModule_smul (h : H) (z : M ⊗[k] Q) :
    @SMul.smul H (M ⊗[k] Q)
        (diagonalHopfModule (k := k) (H := H) (M := M) (Q := Q)).toSMul h z =
      diagonalHopfActionBy (k := k) (H := H) h z :=
  diagonalHopfRepresentation_apply h z

theorem diagonalHopfModule_scalarTower :
    @IsScalarTower k H (M ⊗[k] Q) inferInstance
      (diagonalHopfModule (k := k) (H := H) (M := M) (Q := Q)).toSMul
      inferInstance := by
  refine @IsScalarTower.mk k H (M ⊗[k] Q) inferInstance
    (diagonalHopfModule (k := k) (H := H) (M := M) (Q := Q)).toSMul
    inferInstance ?_
  intro c h z
  change diagonalHopfRepresentation (c • h) z =
    c • diagonalHopfRepresentation h z
  exact congrArg (fun f : Module.End k (M ⊗[k] Q) => f z)
    ((diagonalHopfRepresentation (k := k) (H := H) (M := M) (Q := Q)).toLinearMap.map_smul c h)

end

end HopfAmenability
