/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.LocallyFiniteModuleAlgebra

/-! # Locally finite modules are extensively amenable

Proposition `prop:locally-finite` of the extensive-amenability manuscript.
The symmetric algebra is locally finite under the induced action. Its
commutative multiplication then gives Følner spaces for the smash action.
-/

@[expose] public section

namespace HopfAmenability

open scoped SymmetricHopfAction SmashProductAction

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Local finiteness is preserved by the induced symmetric-algebra action. -/
theorem isLocallyFiniteModule_symmetricAlgebra
    (hM : IsLocallyFiniteModule (k := k) (A := A) (M := M)) :
    IsLocallyFiniteModule (k := k) (A := A) (M := SymmetricAlgebra k M) := by
  apply isLocallyFiniteModule_of_vectorwise
  intro r
  induction r using SymmetricAlgebra.induction with
  | algebraMap c =>
    refine ⟨k ∙ (1 : SymmetricAlgebra k M), inferInstance, ?_,
      isInvariantSubspace_span_one⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  | ι m =>
    obtain ⟨V, hfd, hm, hinv⟩ := hM.vectorwise m
    let := hfd
    refine ⟨V.map (SymmetricAlgebra.ι k M), inferInstance,
      Submodule.mem_map_of_mem hm, ?_⟩
    rintro a _ ⟨x, hx, rfl⟩
    rw [symmetric_smul_ι]
    exact Submodule.mem_map_of_mem (hinv a x hx)
  | add r s hr hs =>
    obtain ⟨P, hPfd, hr, hP⟩ := hr
    obtain ⟨Q, hQfd, hs, hQ⟩ := hs
    let := hPfd
    let := hQfd
    exact ⟨P ⊔ Q, inferInstance, Submodule.add_mem_sup hr hs, hP.sup hQ⟩
  | mul r s hr hs =>
    obtain ⟨P, hPfd, hr, hP⟩ := hr
    obtain ⟨Q, hQfd, hs, hQ⟩ := hs
    let := hPfd
    let := hQfd
    have hfd : FiniteDimensional k (P * Q) := by
      rw [Submodule.mul_eq_map₂, TensorProduct.map₂_eq_range_lift_comp_mapIncl]
      exact Module.Finite.range _
    exact ⟨P * Q, hfd, Submodule.mul_mem_mul hr hs, hP.mul hQ⟩

/-- **Proposition B.** Every locally finite module is extensively amenable. -/
theorem isExtensivelyAmenable_of_locallyFinite
    (hM : IsLocallyFiniteModule (k := k) (A := A) (M := M)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) :=
  isAlgebraicallyAmenableSmashModule_of_locallyFinite
    (isLocallyFiniteModule_symmetricAlgebra hM)

/-- Every finite-dimensional module is extensively amenable, including zero. -/
theorem isExtensivelyAmenable_of_finiteDimensional [FiniteDimensional k M] :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) :=
  isExtensivelyAmenable_of_locallyFinite isLocallyFiniteModule_of_finiteDimensional

end

end HopfAmenability
