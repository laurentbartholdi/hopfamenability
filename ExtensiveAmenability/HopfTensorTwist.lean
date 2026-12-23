/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.HopfTensorModule
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Untwisting the diagonal action on a free Hopf module -/

@[expose] public section

open Coalgebra TensorProduct WithConv

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M]

/-- A linear convolution operator acting on the cofree tensor factor. -/
def hopfTensorTwist (f : H →ₗ[k] Module.End k M) : H ⊗[k] M →ₗ[k] H ⊗[k] M :=
  (TensorProduct.lift f).lTensor H ∘ₗ (TensorProduct.assoc k H H M).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := H)).rTensor M

theorem hopfTensorTwist_tmul {ι : Type*} {h : H} (d : Coalgebra.Repr k h ι)
    (f : H →ₗ[k] Module.End k M) (m : M) :
    hopfTensorTwist f (h ⊗ₜ[k] m) =
      ∑ i ∈ d.index, d.left i ⊗ₜ[k] f (d.right i) m := by
  simp [hopfTensorTwist, ← d.eq, sum_tmul]

theorem hopfTensorTwist_convMul (f g : WithConv (H →ₗ[k] Module.End k M)) :
    (hopfTensorTwist f.ofConv).comp (hopfTensorTwist g.ofConv) =
      hopfTensorTwist (f * g).ofConv := by
  ext h m
  let d := ℛ k h
  let eval : H ⊗[k] H →ₗ[k] M :=
    (LinearMap.applyₗ m).comp
      ((LinearMap.mul' k (Module.End k M)).comp (TensorProduct.map f.ofConv g.ofConv))
  have hco := congrArg (TensorProduct.map (LinearMap.id : H →ₗ[k] H) eval)
    (Coalgebra.sum_tmul_tmul_eq d (fun i => ℛ k (d.left i))
      (fun i => ℛ k (d.right i)))
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply] at hco
  change hopfTensorTwist f.ofConv (hopfTensorTwist g.ofConv (h ⊗ₜ[k] m)) =
    hopfTensorTwist (f * g).ofConv (h ⊗ₜ[k] m)
  rw [hopfTensorTwist_tmul d, hopfTensorTwist_tmul d]
  simp only [map_sum, hopfTensorTwist_tmul (ℛ k _), (ℛ k _).convMul_apply,
    LinearMap.sum_apply, Module.End.mul_apply, tmul_sum]
  exact hco

theorem hopfTensorTwist_convOne :
    hopfTensorTwist (1 : WithConv (H →ₗ[k] Module.End k M)).ofConv = LinearMap.id := by
  ext h m
  change hopfTensorTwist (1 : WithConv (H →ₗ[k] Module.End k M)).ofConv
    (h ⊗ₜ[k] m) = h ⊗ₜ[k] m
  rw [hopfTensorTwist_tmul (ℛ k h)]
  have hc := congrArg
    ((LinearMap.toSpanSingleton k M m).lTensor H)
    (Coalgebra.sum_tmul_counit_eq (ℛ k h))
  change ∑ i ∈ (ℛ k h).index, (ℛ k h).left i ⊗ₜ[k]
    (Coalgebra.counit (R := k) ((ℛ k h).right i) • m) = h ⊗ₜ[k] m
  simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
    one_smul] using hc

variable [Module H M] [IsScalarTower k H M]

/-- The usual Hopf tensor untwisting operator. -/
def diagonalTensorTwist : H ⊗[k] M →ₗ[k] H ⊗[k] M :=
  hopfTensorTwist (Algebra.lsmul k k M).toLinearMap

/-- The inverse operator uses the antipode in the second coproduct factor. -/
def diagonalTensorUntwist : H ⊗[k] M →ₗ[k] H ⊗[k] M :=
  hopfTensorTwist ((Algebra.lsmul k k M).toLinearMap.comp (HopfAlgebra.antipode k))

theorem diagonalTensorUntwist_comp_twist :
    (diagonalTensorUntwist (k := k) (H := H) (M := M)).comp diagonalTensorTwist =
      LinearMap.id := by
  have hi : toConv ((Algebra.lsmul k k M).toLinearMap.comp (HopfAlgebra.antipode k)) *
      toConv (Algebra.lsmul k k M : H →ₐ[k] Module.End k M).toLinearMap = 1 := by
    apply WithConv.ofConv_injective
    have h := LinearMap.algHom_comp_convMul_distrib (Algebra.lsmul k k M)
      (toConv (HopfAlgebra.antipode k (A := H)))
      (toConv (LinearMap.id : H →ₗ[k] H))
    have hc : (Algebra.lsmul k k M : H →ₐ[k] Module.End k M).toLinearMap.comp
        (1 : WithConv (H →ₗ[k] H)).ofConv =
          (1 : WithConv (H →ₗ[k] Module.End k M)).ofConv := by
      ext h m
      simp
    simpa [hc] using h.symm
  rw [diagonalTensorUntwist, diagonalTensorTwist,
    hopfTensorTwist_convMul (toConv _) (toConv _), hi, hopfTensorTwist_convOne]

theorem diagonalTensorTwist_comp_untwist :
    (diagonalTensorTwist (k := k) (H := H) (M := M)).comp diagonalTensorUntwist =
      LinearMap.id := by
  have hi : toConv (Algebra.lsmul k k M : H →ₐ[k] Module.End k M).toLinearMap *
      toConv ((Algebra.lsmul k k M).toLinearMap.comp (HopfAlgebra.antipode k)) = 1 := by
    apply WithConv.ofConv_injective
    have h := LinearMap.algHom_comp_convMul_distrib (Algebra.lsmul k k M)
      (toConv (LinearMap.id : H →ₗ[k] H))
      (toConv (HopfAlgebra.antipode k (A := H)))
    have hc : (Algebra.lsmul k k M : H →ₐ[k] Module.End k M).toLinearMap.comp
        (1 : WithConv (H →ₗ[k] H)).ofConv =
          (1 : WithConv (H →ₗ[k] Module.End k M)).ofConv := by
      ext h m
      simp
    simpa [hc] using h.symm
  rw [diagonalTensorUntwist, diagonalTensorTwist,
    hopfTensorTwist_convMul (toConv _) (toConv _), hi, hopfTensorTwist_convOne]

/-- The linear equivalence between first-factor and diagonal free modules. -/
def diagonalTensorEquiv : H ⊗[k] M ≃ₗ[k] H ⊗[k] M :=
  LinearEquiv.ofLinearMap diagonalTensorTwist diagonalTensorUntwist
    diagonalTensorTwist_comp_untwist diagonalTensorUntwist_comp_twist

theorem diagonalTensorTwist_equivariant (a b : H) (m : M) :
    diagonalTensorTwist ((a * b) ⊗ₜ[k] m) =
      diagonalHopfActionBy (k := k) (H := H) a
        (diagonalTensorTwist (b ⊗ₜ[k] m)) := by
  let da := ℛ k a
  let db := ℛ k b
  rw [diagonalTensorTwist, hopfTensorTwist_tmul (da.mul db), hopfTensorTwist_tmul db]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
    Coalgebra.Repr.mul_right, Finset.sum_product, AlgHom.toLinearMap_apply,
    Algebra.lsmul_apply,
    map_sum, diagonalHopfActionBy_tmul da, mul_smul, smul_eq_mul]
  exact Finset.sum_comm

end

end HopfAmenability
