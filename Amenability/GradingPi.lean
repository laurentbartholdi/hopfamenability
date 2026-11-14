/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedVectorMass
import Amenability.GradingBasis

/-! # Actual componentwise grading on a finite coordinate power -/

namespace GradedVector

noncomputable section

open scoped DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G] (r : ℕ)

def powerGrading (n : ℕ) : Submodule k (Fin r → V) := power (G n) r

def powerDecompose (v : Fin r → V) : ⨁ n, powerGrading G r n := by
  classical
  refine ⟨fun n => ⟨fun i => DirectSum.decompose G (v i) n,
    (mem_power _ _).mpr (fun i => (DirectSum.decompose G (v i) n).2)⟩,
    Trunc.mk ⟨(Finset.univ.biUnion (fun i => (DirectSum.decompose G (v i)).support)).val, ?_⟩⟩
  intro n
  by_cases hn : n ∈ Finset.univ.biUnion (fun i => (DirectSum.decompose G (v i)).support)
  · exact Or.inl hn
  · right
    apply Subtype.ext
    funext i
    have hi : n ∉ (DirectSum.decompose G (v i)).support := by
      intro hi
      exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hz : DirectSum.decompose G (v i) n = 0 := DFinsupp.notMem_support_iff.mp hi
    exact congrArg (fun t : G n => (t : V)) hz

@[simp]
theorem powerDecompose_apply (v : Fin r → V) (n : ℕ) (i : Fin r) :
    (powerDecompose G r v n : Fin r → V) i = (DirectSum.decompose G (v i) n : V) := rfl

def powerDecomposeLinear : (Fin r → V) →ₗ[k] ⨁ n, powerGrading G r n where
  toFun := powerDecompose G r
  map_add' x y := by
    ext n i
    simp
  map_smul' a x := by
    ext n i
    simp [DirectSum.smul_apply]

theorem powerDecomposeLinear_injective : Function.Injective (powerDecomposeLinear G r) := by
  intro x y hxy
  funext i
  apply (DirectSum.decompose G).injective
  ext n
  exact congrArg (fun z : ⨁ n, powerGrading G r n => (z n : Fin r → V) i) hxy

theorem powerDecomposeLinear_comp_coe :
    (powerDecomposeLinear G r).comp (DirectSum.coeLinearMap (powerGrading G r)) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  apply DFinsupp.ext
  intro m
  apply Subtype.ext
  funext i
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  change (DirectSum.decompose G (x.val i) m : V) =
    ((DirectSum.lof k ℕ (fun n => powerGrading G r n) n x) m : Fin r → V) i
  have hx : x.val i ∈ G n := (mem_power _ _).mp x.2 i
  by_cases hnm : n = m
  · subst m
    simp [DirectSum.decompose_of_mem_same G hx]
  · simp [DirectSum.decompose_of_mem_ne G hx hnm, DirectSum.lof_eq_of k,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnm)]

@[instance_reducible]
def powerDecomposition : DirectSum.Decomposition (powerGrading G r) where
  decompose' := (powerDecomposeLinear G r).toAddMonoidHom
  left_inv x := by
    apply powerDecomposeLinear_injective G r
    exact LinearMap.congr_fun (powerDecomposeLinear_comp_coe G r)
      (powerDecomposeLinear G r x)
  right_inv x := LinearMap.congr_fun (powerDecomposeLinear_comp_coe G r) x

theorem powerDecomposition_component (x : Fin r → V) (n : ℕ) (i : Fin r) :
    letI := powerDecomposition G r
    (DirectSum.decompose (powerGrading G r) x n : Fin r → V) i =
      (DirectSum.decompose G (x i) n : V) := rfl

omit [DirectSum.Decomposition G] in
def powerGradingEquiv (n : ℕ) : powerGrading G r n ≃ₗ[k] (Fin r → G n) where
  toFun x := fun i => ⟨x.val i, (mem_power _ _).mp x.2 i⟩
  invFun x := ⟨fun i => x i, (mem_power _ _).mpr (fun i => (x i).2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DirectSum.Decomposition G] in
instance finiteDimensional_powerGrading [∀ n, FiniteDimensional k (G n)] (n : ℕ) :
    FiniteDimensional k (powerGrading G r n) :=
  FiniteDimensional.of_injective (powerGradingEquiv G r n).toLinearMap
    (powerGradingEquiv G r n).injective

omit [DirectSum.Decomposition G] in
def nativePieceEquiv (D : Submodule k (Fin r → V)) (n : ℕ) :
    piece G D n ≃ₗ[k] GradedHilbert.piece (powerGrading G r) D n where
  toFun x := ⟨(powerGradingEquiv G r n).symm x.1, x.2⟩
  invFun x := ⟨powerGradingEquiv G r n x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DirectSum.Decomposition G] in
theorem mass_eq_componentMass [∀ n, FiniteDimensional k (G n)]
    (D : Submodule k (Fin r → V)) :
    mass G D = GradedHilbert.componentMass (powerGrading G r) D := by
  unfold mass GradedHilbert.componentMass
  apply tsum_congr
  intro n
  rw [(nativePieceEquiv G r D n).finrank_eq]

theorem isHomogeneous_power_iff (D : Submodule k (Fin r → V)) :
    letI := powerDecomposition G r
    D.IsHomogeneous (powerGrading G r) ↔
      ComponentsClosed (GradedHilbert.componentProjection G) D := by
  rfl

omit [DirectSum.Decomposition G] in
instance finiteDimensional_power (C : Submodule k V) [FiniteDimensional k C] :
    FiniteDimensional k (power C r) :=
  FiniteDimensional.of_injective
    (powerGradingEquiv (fun _ : ℕ => C) r 0).toLinearMap
    (powerGradingEquiv (fun _ : ℕ => C) r 0).injective

theorem power_isHomogeneous (C : Submodule k V) (hC : C.IsHomogeneous G) :
    letI := powerDecomposition G r
    (power C r).IsHomogeneous (powerGrading G r) := by
  intro n x hx
  apply (mem_power _ _).mpr
  intro i
  exact hC n ((mem_power _ _).mp hx i)

end

end GradedVector
