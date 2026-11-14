/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Amenability.GradedHilbertShift
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Restricting an actual homogeneous decomposition to a homogeneous subspace -/

namespace GradedHilbert

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (G : ℕ → Submodule k V) [DirectSum.Decomposition G]

def subspaceGrading (A : Submodule k V) (n : ℕ) : Submodule k A :=
  (G n).comap A.subtype

theorem subspaceGrading_isInternal (A : Submodule k V) (hA : A.IsHomogeneous G) :
    DirectSum.IsInternal (subspaceGrading G A) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have hi : iSupIndep (fun n => A ⊓ G n) :=
      (DirectSum.Decomposition.isInternal G).submodule_iSupIndep.mono (fun _ => inf_le_right)
    let e : Submodule k A ≃o Set.Iic A := A.mapIic
    have heq : (e ∘ subspaceGrading G A) =
        fun n => (⟨A ⊓ G n, show A ⊓ G n ≤ A from inf_le_left⟩ : Set.Iic A) := by
      funext n
      apply Subtype.ext
      change ((G n).comap A.subtype).map A.subtype = A ⊓ G n
      exact Submodule.map_comap_subtype A (G n)
    rw [← iSupIndep_map_orderIso_iff e, heq]
    exact .of_coe_Iic_comp hi
  · classical
    apply top_unique
    intro x _
    let part : ℕ → A := fun n => ⟨DirectSum.decompose G (x : V) n, hA n x.2⟩
    have hsum : ∑ n ∈ (DirectSum.decompose G (x : V)).support, part n = x := by
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      exact DirectSum.sum_support_decompose G (x : V)
    rw [← hsum]
    apply Submodule.sum_mem
    intro n _
    exact Submodule.mem_iSup_of_mem n (DirectSum.decompose G (x : V) n).2

/-- A homogeneous subspace inherits its actual direct-sum decomposition. -/
@[instance_reducible]
def subspaceDecomposition (A : Submodule k V) (hA : A.IsHomogeneous G) :
    DirectSum.Decomposition (subspaceGrading G A) :=
  (subspaceGrading_isInternal G A hA).chooseDecomposition

theorem subspaceSubtype_preservesComponents (A : Submodule k V) (hA : A.IsHomogeneous G) :
    letI := subspaceDecomposition G A hA
    PreservesComponents (subspaceGrading G A) G A.subtype := by
  let := subspaceDecomposition G A hA
  have hdegree : RaisesDegree (subspaceGrading G A) G 0 A.subtype := by
    intro n x hx
    change (x : V) ∈ G n at hx
    change (x : V) ∈ G (n + 0)
    rw [Nat.add_zero]
    exact hx
  intro n x
  simpa only [Nat.add_zero] using
    raisesDegree_component (subspaceGrading G A) G A.subtype hdegree n x

theorem subspaceMap_isHomogeneous_iff (A : Submodule k V) (hA : A.IsHomogeneous G)
    (S : Submodule k A) :
    letI := subspaceDecomposition G A hA
    (S.map A.subtype).IsHomogeneous G ↔ S.IsHomogeneous (subspaceGrading G A) := by
  let := subspaceDecomposition G A hA
  constructor
  · intro hS n x hx
    obtain ⟨y, hy, hyeq⟩ := hS n (show (x : V) ∈ S.map A.subtype from ⟨x, hx, rfl⟩)
    have hp := subspaceSubtype_preservesComponents G A hA n x
    have heq : y = (DirectSum.decompose (subspaceGrading G A) x n : A) :=
      A.injective_subtype (hyeq.trans hp.symm)
    rwa [← heq]
  · exact map_isHomogeneous (subspaceGrading G A) G A.subtype
      (subspaceSubtype_preservesComponents G A hA)

theorem subspaceComap_isHomogeneous (A : Submodule k V) (hA : A.IsHomogeneous G)
    (E : Submodule k V) (hEA : E ≤ A) (hE : E.IsHomogeneous G) :
    letI := subspaceDecomposition G A hA
    (E.comap A.subtype).IsHomogeneous (subspaceGrading G A) := by
  let := subspaceDecomposition G A hA
  apply (subspaceMap_isHomogeneous_iff G A hA _).mp
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hEA]
  exact hE

variable [∀ n, FiniteDimensional k (G n)]

omit [DirectSum.Decomposition G] in
theorem finiteDimensional_subspaceGrading (A : Submodule k V) (n : ℕ) :
    FiniteDimensional k (subspaceGrading G A n) := by
  let f : subspaceGrading G A n →ₗ[k] G n :=
    (A.subtype.comp (subspaceGrading G A n).subtype).codRestrict (G n) (fun x => x.2)
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : G n => (z : V)) h))
  exact FiniteDimensional.of_injective f hinj

theorem componentMass_subspace_map (A : Submodule k V) (hA : A.IsHomogeneous G)
    (S : Submodule k A) :
    letI := subspaceDecomposition G A hA
    S.IsHomogeneous (subspaceGrading G A) →
      componentMass G (S.map A.subtype) = componentMass (subspaceGrading G A) S := by
  let := subspaceDecomposition G A hA
  have : ∀ n, FiniteDimensional k (subspaceGrading G A n) := finiteDimensional_subspaceGrading G A
  intro hS
  exact componentMass_map_of_injective (subspaceGrading G A) G A.subtype
    (subspaceSubtype_preservesComponents G A hA) A.injective_subtype hS

end

end GradedHilbert
