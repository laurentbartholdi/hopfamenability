/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.SubmoduleFinrank
public import Mathlib

/-! # Locally finite ordinary algebra modules -/

@[expose] public section

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Invariance of a vector subspace under the entire acting algebra. -/
def IsInvariantSubspace (P : Submodule k M) : Prop :=
  ∀ (a : A) (x : M), x ∈ P → a • x ∈ P

/-- Local finiteness means finite vector subspaces have finite invariant hulls. -/
def IsLocallyFiniteModule : Prop :=
  ∀ P : Submodule k M, FiniteDimensional k P →
    ∃ V : Submodule k M, FiniteDimensional k V ∧ P ≤ V ∧
      IsInvariantSubspace (A := A) V

omit [Algebra k A] [IsScalarTower k A M] in
theorem IsInvariantSubspace.sup {P Q : Submodule k M}
    (hP : IsInvariantSubspace (A := A) P) (hQ : IsInvariantSubspace (A := A) Q) :
    IsInvariantSubspace (A := A) (P ⊔ Q) := by
  intro a x hx
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
  rw [smul_add]
  exact Submodule.add_mem_sup (hP a p hp) (hQ a q hq)

theorem IsInvariantSubspace.iSup {ι : Sort*} (P : ι → Submodule k M)
    (hP : ∀ i, IsInvariantSubspace (A := A) (P i)) :
    IsInvariantSubspace (A := A) (iSup P) := by
  intro a x hx
  have hmap : (⨆ i, P i).map (Algebra.lsmul k k M a) ≤ ⨆ i, P i := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    rw [Submodule.map_le_iff_le_comap]
    intro y hy
    exact (le_iSup P i) (hP i a y hy)
  exact hmap (Submodule.mem_map_of_mem hx)

/-- Vectorwise finite invariant hulls suffice for local finiteness. -/
theorem isLocallyFiniteModule_of_vectorwise
    (h : ∀ x : M, ∃ V : Submodule k M,
      FiniteDimensional k V ∧ x ∈ V ∧ IsInvariantSubspace (A := A) V) :
    IsLocallyFiniteModule (k := k) (A := A) (M := M) := by
  classical
  intro P hP
  let : FiniteDimensional k P := hP
  let b := Module.finBasis k P
  choose V hfd hmem hinv using fun i => h (b i : M)
  let _ : ∀ i, FiniteDimensional k (V i) := hfd
  refine ⟨iSup V, inferInstance, ?_, IsInvariantSubspace.iSup V hinv⟩
  intro x hx
  have heq : x = ∑ i, (b.repr ⟨x, hx⟩) i • (b i : M) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm
  rw [heq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ((le_iSup V i) (hmem i))

omit [Algebra k A] [IsScalarTower k A M] in
theorem IsLocallyFiniteModule.vectorwise
    (h : IsLocallyFiniteModule (k := k) (A := A) (M := M)) (x : M) :
    ∃ V : Submodule k M, FiniteDimensional k V ∧ x ∈ V ∧
      IsInvariantSubspace (A := A) V := by
  obtain ⟨V, hfd, hle, hinv⟩ := h (k ∙ x) inferInstance
  exact ⟨V, hfd, hle (Submodule.mem_span_singleton_self x), hinv⟩

omit [Algebra k A] [IsScalarTower k A M] in
theorem isLocallyFiniteModule_of_finiteDimensional [FiniteDimensional k M] :
    IsLocallyFiniteModule (k := k) (A := A) (M := M) :=
  fun _ _ => ⟨⊤, inferInstance, le_top, fun _ _ _ => Submodule.mem_top⟩

end

end HopfAmenability
