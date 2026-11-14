/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.TensorSquareIntersection
import Mathlib.RingTheory.Bialgebra.Primitive

/-!
# Subcoalgebra kernels for primitive multiplication

The quotient by `V` is only a quotient of vector spaces. Its use here
requires no quotient coalgebra structure and no finite-dimensionality.
-/

open TensorProduct

namespace HopfAmenability

noncomputable section

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- Left multiplication followed by the vector-space quotient by `V`. -/
def primitiveQuotientMap (x : H) (V : Submodule k H) : H →ₗ[k] H ⧸ V :=
  V.mkQ.comp (LinearMap.mulLeft k x)

/-- The ambient copy of `ker(C → H/V, c ↦ xc + V)`. -/
def primitiveKernel (x : H) (C V : Submodule k H) : Submodule k H :=
  C ⊓ LinearMap.ker (primitiveQuotientMap x V)

@[simp]
theorem mem_primitiveKernel (x : H) (C V : Submodule k H) (c : H) :
    c ∈ primitiveKernel x C V ↔ c ∈ C ∧ x * c ∈ V := by
  simp only [primitiveKernel, Submodule.mem_inf, LinearMap.mem_ker,
    primitiveQuotientMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Once the quotient kills `C`, only one of the two primitive terms in
the coproduct survives. -/
theorem primitiveQuotient_comul (x : H) (hx : Bialgebra.IsPrimitiveElem k x)
    (C V : Submodule k H) (hCV : C ≤ V) (hC : IsSubcoalgebra C)
    {c : H} (hc : c ∈ C) :
    (V.mkQ.rTensor H) (Coalgebra.comul (R := k) (x * c)) =
      ((primitiveQuotientMap x V).rTensor H) (Coalgebra.comul (R := k) c) := by
  obtain ⟨z, hz⟩ := hC hc
  rw [Bialgebra.comul_mul, hx.comul_eq_tmul_add_tmul, ← hz]
  have hformula (z : C ⊗[k] C) :
      (V.mkQ.rTensor H)
        ((1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) * TensorProduct.mapIncl C C z) =
      ((primitiveQuotientMap x V).rTensor H) (TensorProduct.mapIncl C C z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
    | tmul u v =>
      have hu : V.mkQ (u : H) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr (hCV u.2)
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
        add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        map_add, LinearMap.rTensor_tmul, hu, zero_tmul, zero_add,
        primitiveQuotientMap, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  exact hformula z

/-- The primitive kernel is a right coideal, before using cocommutativity. -/
theorem primitiveKernel_comul_mem_right (x : H) (hx : Bialgebra.IsPrimitiveElem k x)
    (C V : Submodule k H) (hCV : C ≤ V) (hC : IsSubcoalgebra C)
    (hV : IsSubcoalgebra V) {c : H} (hc : c ∈ primitiveKernel x C V) :
    Coalgebra.comul (R := k) c ∈
      LinearMap.range ((primitiveKernel x C V).subtype.rTensor H) := by
  obtain ⟨hcC, hxcV⟩ := (mem_primitiveKernel x C V c).mp hc
  have hzero : (V.mkQ.rTensor H) (Coalgebra.comul (R := k) (x * c)) = 0 := by
    obtain ⟨z, hz⟩ := hV hxcV
    rw [← hz]
    have hkill (z : V ⊗[k] V) :
        (V.mkQ.rTensor H) (TensorProduct.mapIncl V V z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv, add_zero]
      | tmul u v =>
        have hu : V.mkQ (u : H) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr u.2
        simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
          LinearMap.rTensor_tmul, hu, zero_tmul]
    exact hkill z
  rw [primitiveQuotient_comul x hx C V hCV hC hcC] at hzero
  have hex := Module.Flat.rTensor_exact H
    (LinearMap.exact_subtype_ker_map (primitiveQuotientMap x V))
  have hrange := (LinearMap.exact_iff.mp hex).symm
  change Coalgebra.comul (R := k) c ∈
    LinearMap.range ((C ⊓ LinearMap.ker (primitiveQuotientMap x V)).subtype.rTensor H)
  rw [range_rTensor_inf C (LinearMap.ker (primitiveQuotientMap x V))]
  refine ⟨?_, ?_⟩
  · have hcc := hC hcC
    rw [range_mapIncl_self_eq_inf C] at hcc
    exact hcc.1
  · rw [hrange]
    exact hzero

/-- The kernel in the primitive transfer argument is a subcoalgebra.
Only the ambient bialgebra is required to be cocommutative. -/
theorem primitiveKernel_isSubcoalgebra [Coalgebra.IsCocomm k H]
    (x : H) (hx : Bialgebra.IsPrimitiveElem k x)
    (C V : Submodule k H) (hCV : C ≤ V)
    (hC : IsSubcoalgebra C) (hV : IsSubcoalgebra V) :
    IsSubcoalgebra (primitiveKernel x C V) := by
  intro c hc
  rw [range_mapIncl_self_eq_inf]
  have hright := primitiveKernel_comul_mem_right x hx C V hCV hC hV hc
  refine ⟨hright, ?_⟩
  obtain ⟨z, hz⟩ := hright
  refine ⟨TensorProduct.comm k (primitiveKernel x C V) H z, ?_⟩
  calc
    _ = TensorProduct.comm k H H
        (((primitiveKernel x C V).subtype.rTensor H) z) := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => rfl
    _ = _ := by rw [hz, Coalgebra.comm_comul]

/-- Adjoining `xC` to a subcoalgebra containing `C` again gives a
subcoalgebra when `x` is primitive. No cocommutativity is needed here. -/
theorem IsSubcoalgebra.sup_mulLeft_of_primitive
    (x : H) (hx : Bialgebra.IsPrimitiveElem k x) (C V : Submodule k H)
    (hC : IsSubcoalgebra C) (hV : IsSubcoalgebra V) (hCV : C ≤ V) :
    IsSubcoalgebra (V ⊔ C.map (LinearMap.mulLeft k x)) := by
  let S := V ⊔ C.map (LinearMap.mulLeft k x)
  let i : C →ₗ[k] S := C.subtype.codRestrict S (fun c => Submodule.mem_sup_left (hCV c.2))
  let a : C →ₗ[k] S := ((LinearMap.mulLeft k x).comp C.subtype).codRestrict S
    (fun c => Submodule.mem_sup_right ⟨c, c.2, rfl⟩)
  have hformula (z : C ⊗[k] C) :
      TensorProduct.mapIncl S S (TensorProduct.map i a z + TensorProduct.map a i z) =
        (1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) * TensorProduct.mapIncl C C z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
        simp only [map_add, mul_add]
        rw [← hu, ← hv]
        simp only [map_add]
        abel
    | tmul u v =>
        simp only [TensorProduct.map_tmul, TensorProduct.mapIncl, map_add,
          add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
  let Q : Submodule k H := (LinearMap.range (TensorProduct.mapIncl S S)).comap
    (Coalgebra.comul (R := k))
  have hVQ : V ≤ Q := by
    intro v hv
    exact TensorProduct.range_mapIncl_mono le_sup_left le_sup_left (hV hv)
  have hCQ : C.map (LinearMap.mulLeft k x) ≤ Q := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨z, hz⟩ := hC hc
    refine ⟨TensorProduct.map i a z + TensorProduct.map a i z, ?_⟩
    change TensorProduct.mapIncl S S _ = Coalgebra.comul (R := k) (x * c)
    rw [hformula, Bialgebra.comul_mul, hx.comul_eq_tmul_add_tmul, hz]
  exact fun _ hy => (sup_le hVQ hCQ) hy

end

end HopfAmenability
