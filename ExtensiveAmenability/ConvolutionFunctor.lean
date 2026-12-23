/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Mathlib.RingTheory.Coalgebra.Convolution

/-! # Functoriality of convolution under algebra homomorphisms -/

@[expose] public section

open WithConv

namespace HopfAmenability

noncomputable section

universe u v w x

variable {k : Type u} {C : Type v} {R : Type w} {S : Type x}
variable [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [Ring R] [Algebra k R] [Ring S] [Algebra k S]

/-- Postcomposition with an algebra homomorphism preserves convolution. -/
def convolutionPostAlgHom (f : R →ₐ[k] S) :
    WithConv (C →ₗ[k] R) →ₐ[k] WithConv (C →ₗ[k] S) where
  toFun g := toConv (f.toLinearMap.comp g.ofConv)
  map_zero' := by apply WithConv.ext; ext c; simp
  map_add' g h := by apply WithConv.ext; ext c; simp
  map_one' := by apply WithConv.ext; ext c; simp
  map_mul' g h := WithConv.ext (LinearMap.algHom_comp_convMul_distrib f g h)
  commutes' c := by apply WithConv.ext; ext a; simp

@[simp]
theorem convolutionPostAlgHom_apply (f : R →ₐ[k] S)
    (g : WithConv (C →ₗ[k] R)) (c : C) :
    convolutionPostAlgHom f g c = f (g c) := rfl

variable {D : Type*} [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- Precomposition with a coalgebra homomorphism preserves convolution. -/
def convolutionPreAlgHom (f : D →ₗc[k] C) :
    WithConv (C →ₗ[k] R) →ₐ[k] WithConv (D →ₗ[k] R) where
  toFun g := toConv (g.ofConv.comp f.toLinearMap)
  map_zero' := by apply WithConv.ext; ext d; simp
  map_add' g h := by apply WithConv.ext; ext d; simp
  map_one' := by apply WithConv.ext; ext d; simp
  map_mul' g h := WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib g h f)
  commutes' c := by apply WithConv.ext; ext d; simp

@[simp]
theorem convolutionPreAlgHom_apply (f : D →ₗc[k] C)
    (g : WithConv (C →ₗ[k] R)) (d : D) :
    convolutionPreAlgHom f g d = g (f d) := rfl

end

end HopfAmenability
