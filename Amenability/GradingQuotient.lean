/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertShift
import Amenability.GradingTransport
import Mathlib.Algebra.Lie.Graded

/-! # Actual quotient gradings by homogeneous subspaces -/

namespace GradedHilbert

noncomputable section

open scoped DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G] (S : Submodule k V)

def quotientGrading (n : ℕ) : Submodule k (V ⧸ S) := (G n).map S.mkQ

def quotientPieceMap (n : ℕ) : G n →ₗ[k] quotientGrading G S n :=
  (S.mkQ.comp (G n).subtype).codRestrict _ (fun x => ⟨x, x.2, rfl⟩)

def quotientDecomposeMap : V →ₗ[k] ⨁ n, quotientGrading G S n :=
  (DirectSum.lmap (quotientPieceMap G S)).comp (DirectSum.decomposeLinearEquiv G).toLinearMap

theorem quotientDecomposeMap_coe (n : ℕ) (x : G n) :
    quotientDecomposeMap G S x = DirectSum.lof k ℕ (fun j => quotientGrading G S j) n
      (quotientPieceMap G S n x) := by
  change DirectSum.lmap (quotientPieceMap G S) (DirectSum.decompose G (x : V)) = _
  rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of k, DirectSum.lmap_lof]

theorem quotientDecomposeMap_ker (hS : S.IsHomogeneous G) : S ≤ (quotientDecomposeMap G S).ker := by
  intro x hx
  apply DirectSum.ext_component k
  intro n
  apply Subtype.ext
  change S.mkQ (DirectSum.decompose G x n) = 0
  exact (Submodule.Quotient.mk_eq_zero S).mpr (hS n hx)

def quotientDecompose (hS : S.IsHomogeneous G) : (V ⧸ S) →ₗ[k] ⨁ n, quotientGrading G S n :=
  S.liftQ (quotientDecomposeMap G S) (quotientDecomposeMap_ker G S hS)

theorem coe_quotientDecomposeMap (x : V) :
    DirectSum.coeLinearMap (quotientGrading G S) (quotientDecomposeMap G S x) = S.mkQ x := by
  refine DirectSum.Decomposition.inductionOn G ?_ ?_ ?_ x
  · simp
  · intro n y
    rw [quotientDecomposeMap_coe, DirectSum.coeLinearMap_lof]
    rfl
  · intro u v hu hv
    simpa only [map_add] using congrArg₂ (· + ·) hu hv

/-- Quotienting an actual decomposition by a homogeneous subspace preserves
an actual decomposition; this is not merely a filtration. -/
@[instance_reducible]
def quotientDecomposition (hS : S.IsHomogeneous G) :
    DirectSum.Decomposition (quotientGrading G S) where
  decompose' := quotientDecompose G S hS
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact coe_quotientDecomposeMap G S x
  right_inv z := by
    have h : (quotientDecompose G S hS).comp (DirectSum.coeLinearMap (quotientGrading G S)) =
        LinearMap.id := by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      obtain ⟨x, hx, hxy⟩ := y.2
      rw [← hxy]
      change quotientDecomposeMap G S x = _
      change quotientDecomposeMap G S (⟨x, hx⟩ : G n) = _
      rw [quotientDecomposeMap_coe]
      congr 1
      exact Subtype.ext hxy
    exact LinearMap.congr_fun h z

theorem quotientMkQ_preservesComponents (hS : S.IsHomogeneous G) :
    letI := quotientDecomposition G S hS
    PreservesComponents G (quotientGrading G S) S.mkQ := by
  let := quotientDecomposition G S hS
  have hdegree : RaisesDegree G (quotientGrading G S) 0 S.mkQ := by
    intro n x hx
    change S.mkQ x ∈ (G (n + 0)).map S.mkQ
    rw [Nat.add_zero]
    exact ⟨x, hx, rfl⟩
  intro n x
  simpa only [Nat.add_zero] using raisesDegree_component G (quotientGrading G S) S.mkQ hdegree n x

instance finiteDimensional_quotientGrading (n : ℕ) [FiniteDimensional k (G n)] :
    FiniteDimensional k (quotientGrading G S n) := by
  unfold quotientGrading
  infer_instance

section Surjective

variable {W : Type*} [AddCommGroup W] [Module k W]

def rangeGrading (f : V →ₗ[k] W) (n : ℕ) : Submodule k W := (G n).map f

omit [DirectSum.Decomposition G] in
theorem quotientGrading_comap_equiv (f : V →ₗ[k] W) (hf : Function.Surjective f) (n : ℕ) :
    (quotientGrading G f.ker n).comap (f.quotKerEquivOfSurjective hf).symm.toLinearMap =
      rangeGrading G f n := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    have h := congrArg (f.quotKerEquivOfSurjective hf) hxy
    change (f.quotKerEquivOfSurjective hf) (Submodule.Quotient.mk x) =
      (f.quotKerEquivOfSurjective hf) ((f.quotKerEquivOfSurjective hf).symm y) at h
    simpa only [LinearMap.quotKerEquivOfSurjective_apply_mk, LinearEquiv.apply_symm_apply] using h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (LinearMap.quotKerEquivOfSurjective_symm_apply f hf x).symm⟩

/-- Transport the actual quotient grading to any surjective image with a
homogeneous kernel. -/
@[instance_reducible]
def rangeDecomposition (f : V →ₗ[k] W) (hf : Function.Surjective f)
    (hker : f.ker.IsHomogeneous G) : DirectSum.Decomposition (rangeGrading G f) := by
  letI := quotientDecomposition G f.ker hker
  let e := f.quotKerEquivOfSurjective hf
  have hgrade : (fun n => (quotientGrading G f.ker n).comap e.symm.toLinearMap) =
      rangeGrading G f := funext (quotientGrading_comap_equiv G f hf)
  exact hgrade ▸ DirectSum.comapDecomposition e.symm (quotientGrading G f.ker)

theorem range_preservesComponents (f : V →ₗ[k] W) (hf : Function.Surjective f)
    (hker : f.ker.IsHomogeneous G) :
    letI := rangeDecomposition G f hf hker
    PreservesComponents G (rangeGrading G f) f := by
  let := rangeDecomposition G f hf hker
  have hdegree : RaisesDegree G (rangeGrading G f) 0 f := by
    intro n x hx
    change f x ∈ (G (n + 0)).map f
    rw [Nat.add_zero]
    exact ⟨x, hx, rfl⟩
  intro n x
  simpa only [Nat.add_zero] using raisesDegree_component G (rangeGrading G f) f hdegree n x

end Surjective

end

end GradedHilbert

namespace GradedAlgebra

noncomputable section

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable (G : ℕ → Submodule k A) [GradedAlgebra G]

/-- A surjective algebra map with homogeneous kernel induces an actual
algebra grading on its codomain. -/
@[instance_reducible]
def range (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (hker : f.toLinearMap.ker.IsHomogeneous G) :
    GradedAlgebra (GradedHilbert.rangeGrading G f.toLinearMap) where
  __ := GradedHilbert.rangeDecomposition G f.toLinearMap hf hker
  one_mem := ⟨1, SetLike.one_mem_graded G, f.map_one⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, f.map_mul a b⟩

end

end GradedAlgebra

namespace GradedLieAlgebra

noncomputable section

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing M] [LieAlgebra k M]
variable (G : ℕ → Submodule k L) [GradedLieAlgebra G]

/-- A genuine grading on the surjective image of a graded Lie algebra. -/
@[instance_reducible]
def range (f : L →ₗ⁅k⁆ M) (hf : Function.Surjective f)
    (hker : f.toLinearMap.ker.IsHomogeneous G) :
    GradedLieAlgebra (GradedHilbert.rangeGrading G f.toLinearMap) where
  __ := GradedHilbert.rangeDecomposition G f.toLinearMap hf hker
  bracket_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨⁅a, b⁆, SetLike.GradedBracket.bracket_mem ha hb, f.map_lie a b⟩

end

end GradedLieAlgebra
