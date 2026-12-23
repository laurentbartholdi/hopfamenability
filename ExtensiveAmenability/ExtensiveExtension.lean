/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.LinearExactSplitting
public import ExtensiveAmenability.SymmetricTensorDecomposition
public import ExtensiveAmenability.SymmetricModuleCoalgebra
public import ExtensiveAmenability.SmashProductRelativeAmenability

/-! # Extensive amenability is preserved by nonsplit extensions

The polynomial normal form uses a ground-field-linear section. It is not
assumed to be a module map; the coalgebra induction theorem handles its defect.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

open scoped SymmetricHopfAction SmashProductAction

variable {k A M N P : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- The extension direction of Theorem E. The exact sequence is arbitrary:
no equivariant section, finite-dimensionality, or characteristic restriction
is imposed. -/
theorem isExtensivelyAmenable_of_shortExact
    (i : M →ₗ[k] N) (p : N →ₗ[k] P)
    (hiA : ∀ (a : A) m, i (a • m) = a • i m)
    (hpA : ∀ (a : A) n, p (a • n) = a • p n)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    (hM : IsExtensivelyAmenableModule (k := k) (A := A) (M := M))
    (hP : IsExtensivelyAmenableModule (k := k) (A := A) (M := P)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := N) := by
  obtain ⟨s, hs, e, he⟩ := exists_linearEquiv_of_shortExact i p hi hp hexact
  have hpi : p.comp i = 0 := by
    ext m
    change p (i m) = 0
    apply LinearMap.mem_ker.mp
    rw [← hexact]
    exact LinearMap.mem_range_self i m
  have hpf : ∀ r, symmetricMap p (symmetricMap i r) =
      algebraMap k (SymmetricAlgebra k P) (Coalgebra.counit (R := k) r) := by
    intro r
    have h : (symmetricMap p).comp (symmetricMap i) =
        (Algebra.ofId k (SymmetricAlgebra k P)).comp
          (Bialgebra.counitAlgHom k (SymmetricAlgebra k M)) := by
      rw [← symmetricMap_comp, hpi, symmetricMap_zero]
    exact DFunLike.congr_fun h r
  have hps : ∀ t, symmetricMap p (symmetricMap s t) = t := by
    intro t
    have h : (symmetricMap p).comp (symmetricMap s) =
        AlgHom.id k (SymmetricAlgebra k P) := by
      rw [← symmetricMap_comp, hs, symmetricMap_id]
    exact DFunLike.congr_fun h t
  exact SmashProduct.isAlgebraicallyAmenableModule_of_relativeNormalForm
    (symmetricMapHopfHom i) (symmetricMap_smul i hiA)
    (symmetricMapHopfHom p) (symmetricMap_smul p hpA)
    (symmetricMapHopfHom s) hpf hps (symmetricSplitEquiv e).toLinearEquiv
    (symmetricSplitEquiv_tmul e s i he) hM hP

end

end HopfAmenability
