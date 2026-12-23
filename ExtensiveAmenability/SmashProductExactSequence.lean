/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductHopf
public import ExtensiveAmenability.SmashProductUniversal
public import Amenability.HopfExactSequence

/-! # The split cleft extension associated to a smash product -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

universe u v w

variable {k : Type u} {H : Type v} {R : Type w}
variable [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable [Ring R] [HopfAlgebra k R]
variable [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]

/-- The coefficient embedding as a coalgebra map. -/
def includeLeftCoalgHom : R →ₗc[k] SmashProduct k R H :=
  tensorCoalgEquiv.symm.toCoalgHom.comp
    (((Bialgebra.unitBialgHom k H).toCoalgHom.lTensor R).comp
      (Coalgebra.TensorProduct.rid k k R).symm.toCoalgHom)

/-- The actor embedding is the coalgebra section of the quotient. -/
def includeRightCoalgHom : H →ₗc[k] SmashProduct k R H :=
  tensorCoalgEquiv.symm.toCoalgHom.comp
    (((Bialgebra.unitBialgHom k R).toCoalgHom.rTensor H).comp
      (Coalgebra.TensorProduct.lid k H).symm.toCoalgHom)

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
@[simp]
theorem includeLeftCoalgHom_apply (r : R) :
    includeLeftCoalgHom (k := k) (H := H) r = includeLeft r := by
  change tmul r (algebraMap k H 1) = tmul r 1
  rw [map_one]

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
@[simp]
theorem includeRightCoalgHom_apply (a : H) :
    includeRightCoalgHom (k := k) (R := R) a = includeRight a := by
  change tmul (algebraMap k R 1) a = tmul 1 a
  rw [map_one]

/-- The coefficient embedding as an actual Hopf morphism. -/
def includeLeftHopfHom : HopfAlgebraHom (k := k) (H := R) (SmashProduct k R H) where
  toAlgHom := includeLeft
  map_counit := by
    ext r
    change (Coalgebra.counit : SmashProduct k R H →ₗ[k] k)
      (includeLeft (k := k) (H := H) r) = Coalgebra.counit (R := k) r
    rw [← includeLeftCoalgHom_apply, CoalgHomClass.counit_comp_apply]
  map_comul := by
    have h : (includeLeft (k := k) (R := R) (H := H)).toLinearMap =
        includeLeftCoalgHom.toLinearMap := by ext r; simp
    rw [h]
    exact CoalgHomClass.map_comp_comul (includeLeftCoalgHom (k := k) (R := R) (H := H))

omit [Coalgebra.IsCocomm k H] [IsHopfModuleAlgebra k H R] in
theorem actorProjection_cross : SatisfiesCrossRelation
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k R)) (AlgHom.id k H) := by
  intro a r
  change a * algebraMap k H (Coalgebra.counit r) =
    ∑ i ∈ (ℛ k a).index,
      algebraMap k H (Coalgebra.counit ((ℛ k a).left i • r)) * (ℛ k a).right i
  have h := congrArg (fun b : H => Coalgebra.counit (R := k) r • b)
    (Coalgebra.sum_counit_smul (ℛ k a))
  rw [← Algebra.commutes (Coalgebra.counit (R := k) r) a]
  simp only [counit_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simpa only [Finset.smul_sum, smul_smul, mul_comm] using h.symm

/-- The quotient homomorphism `r # a ↦ ε(r) a`. -/
def actorProjectionAlgHom : SmashProduct k R H →ₐ[k] H :=
  lift ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k R)) (AlgHom.id k H)
    actorProjection_cross

omit [Coalgebra.IsCocomm k H] in
@[simp]
theorem actorProjectionAlgHom_tmul (r : R) (a : H) :
    actorProjectionAlgHom (tmul (k := k) r a) = Coalgebra.counit (R := k) r • a := by
  simp [actorProjectionAlgHom, Algebra.smul_def]

omit [Coalgebra.IsCocomm k H] in
theorem actorProjectionAlgHom_toLinearMap :
    (actorProjectionAlgHom (k := k) (R := R) (H := H)).toLinearMap =
      actorProjectionCoalgHom.toLinearMap := by
  apply LinearMap.ext
  intro x
  suffices ∀ z : R ⊗[k] H,
      actorProjectionAlgHom (tensorEquiv.symm z) = actorProjectionCoalgHom (tensorEquiv.symm z)
      from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul r a => exact actorProjectionAlgHom_tmul r a

/-- The projection as an actual Hopf morphism. -/
def actorProjectionHopfHom : HopfAlgebraHom (k := k) (H := SmashProduct k R H) H where
  toAlgHom := actorProjectionAlgHom
  map_counit := by
    rw [actorProjectionAlgHom_toLinearMap]
    exact CoalgHomClass.counit_comp (actorProjectionCoalgHom (k := k) (R := R) (H := H))
  map_comul := by
    rw [actorProjectionAlgHom_toLinearMap]
    exact CoalgHomClass.map_comp_comul (actorProjectionCoalgHom (k := k) (R := R) (H := H))

omit [Coalgebra.IsCocomm k H] in
@[simp]
theorem actorProjectionAlgHom_includeLeft (r : R) :
    actorProjectionAlgHom (includeLeft (k := k) (H := H) r) =
      algebraMap k H (Coalgebra.counit r) := by
  simp [Algebra.algebraMap_eq_smul_one]

omit [Coalgebra.IsCocomm k H] in
@[simp]
theorem actorProjectionAlgHom_includeRight (a : H) :
    actorProjectionAlgHom (includeRight (k := k) (R := R) a) = a := by simp

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
@[simp]
theorem coefficientProjectionCoalgHom_includeLeft (r : R) :
    coefficientProjectionCoalgHom (includeLeft (k := k) (H := H) r) = r := by simp

omit [Coalgebra.IsCocomm k H] [IsHopfModuleCoalgebra k H R] in
/-- The tensor coordinates are recovered from the two coalgebra projections. -/
theorem projections_comul (x : SmashProduct k R H) :
    TensorProduct.map coefficientProjectionCoalgHom.toLinearMap actorProjectionCoalgHom.toLinearMap
      (Coalgebra.comul (R := k) x) = tensorEquiv x := by
  let f : SmashProduct k R H →ₗ[k] SmashProduct k R H :=
    (includeLeft (k := k) (R := R) (H := H)).toLinearMap.comp
      coefficientProjectionCoalgHom.toLinearMap
  let g : SmashProduct k R H →ₗ[k] SmashProduct k R H :=
    (includeRight (k := k) (R := R) (H := H)).toLinearMap.comp actorProjectionCoalgHom.toLinearMap
  have h : (LinearMap.mul' k (SmashProduct k R H))
      (TensorProduct.map f g (Coalgebra.comul (R := k) x)) = x :=
    congrArg (fun q : WithConv (SmashProduct k R H →ₗ[k] SmashProduct k R H) => q x)
      (identityConvolutionUnit_val (k := k) (R := R) (H := H))
  have hf (z : SmashProduct k R H ⊗[k] SmashProduct k R H) :
      tensorEquiv ((LinearMap.mul' k (SmashProduct k R H)) (TensorProduct.map f g z)) =
        TensorProduct.map coefficientProjectionCoalgHom.toLinearMap
          actorProjectionCoalgHom.toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul y z =>
      change (tensorEquiv (k := k) (R := R) (H := H))
        (includeLeft (k := k) (H := H) (coefficientProjectionCoalgHom y) *
          includeRight (k := k) (R := R) (actorProjectionCoalgHom z)) = _
      rw [includeLeft_mul_includeRight]
      rfl
  simpa only [hf] using congrArg (tensorEquiv (k := k) (R := R) (H := H)) h

theorem includeLeft_mem_coinvariants (r : R) :
    includeLeft (k := k) (H := H) r ∈ rightCoinvariants actorProjectionHopfHom := by
  change TensorProduct.map LinearMap.id actorProjectionAlgHom.toLinearMap
    (Coalgebra.comul (R := k) (includeLeft r)) - includeLeft r ⊗ₜ[k] (1 : H) = 0
  apply sub_eq_zero.mpr
  have hc := congrArg (fun l : R →ₗ[k] SmashProduct k R H ⊗[k] SmashProduct k R H => l r)
    (includeLeftHopfHom (k := k) (R := R) (H := H)).map_comul
  change TensorProduct.map includeLeft.toLinearMap includeLeft.toLinearMap
    (Coalgebra.comul (R := k) r) = Coalgebra.comul (R := k) (includeLeft r) at hc
  rw [← hc, ← (ℛ k r).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    actorProjectionAlgHom_includeLeft]
  have h := congrArg
    (TensorProduct.map (includeLeft (k := k) (H := H)).toLinearMap (Algebra.linearMap k H))
    (Coalgebra.sum_tmul_counit_eq (ℛ k r))
  simpa only [map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    Algebra.linearMap_apply, map_one] using h

theorem coinvariants_eq_range :
    rightCoinvariants (actorProjectionHopfHom (k := k) (R := R) (H := H)) =
      LinearMap.range (includeLeft (k := k) (R := R) (H := H)).toLinearMap := by
  apply le_antisymm
  · intro x hx
    change TensorProduct.map LinearMap.id actorProjectionAlgHom.toLinearMap
      (Coalgebra.comul (R := k) x) - x ⊗ₜ[k] (1 : H) = 0 at hx
    have heq := sub_eq_zero.mp hx
    have h := congrArg
      (TensorProduct.map coefficientProjectionCoalgHom.toLinearMap
        (LinearMap.id : H →ₗ[k] H)) heq
    rw [actorProjectionAlgHom_toLinearMap, TensorProduct.map_map] at h
    simp only [LinearMap.comp_id, LinearMap.id_comp, projections_comul,
      TensorProduct.map_tmul, LinearMap.id_apply] at h
    refine ⟨coefficientProjectionCoalgHom x, ?_⟩
    apply (tensorEquiv (k := k) (R := R) (H := H)).injective
    exact h.symm
  · rintro x ⟨r, rfl⟩
    exact includeLeft_mem_coinvariants r

/-- The canonical split cleft sequence `R → R # H → H`, with no proof
of amenability included in its structural data. -/
def cleftExactSequence [Coalgebra.IsCocomm k R] :
    CleftExactSequence (k := k) R (SmashProduct k R H) H where
  inclusion := includeLeftHopfHom
  projection := actorProjectionHopfHom
  inclusion_injective := by
    intro r s hrs
    have h := congrArg (coefficientProjectionCoalgHom (k := k) (R := R) (H := H)) hrs
    simpa only [includeLeftHopfHom, coefficientProjectionCoalgHom_includeLeft] using h
  projection_surjective a := ⟨includeRight a, actorProjectionAlgHom_includeRight a⟩
  projection_inclusion := actorProjectionAlgHom_includeLeft
  coalgebraSection := includeRightCoalgHom
  projection_section := by ext a; simp [actorProjectionHopfHom]
  section_one := by rw [includeRightCoalgHom_apply, map_one]
  coinvariants := coinvariants_eq_range.symm

end

end HopfAmenability.SmashProduct
