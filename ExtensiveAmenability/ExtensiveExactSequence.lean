/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveExtension
public import ExtensiveAmenability.ExtensiveQuotient
public import ExtensiveAmenability.SymmetricFilteredSplitting
public import ExtensiveAmenability.SymmetricPolynomialTransfer

/-! # Theorem E: extensive amenability and arbitrary short exact sequences -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k A M N P : Type*} [Field k]
variable [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]

/-- Submodule and quotient descent in a short exact sequence. The filtration
is the separated relative degree filtration, not the absolute augmentation
filtration, and no equivariant splitting is assumed. -/
theorem isExtensivelyAmenable_shortExact_components
    (i : M →ₗ[k] N) (p : N →ₗ[k] P)
    (hiA : ∀ (a : A) m, i (a • m) = a • i m)
    (hpA : ∀ (a : A) n, p (a • n) = a • p n)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    (hN : IsExtensivelyAmenableModule (k := k) (A := A) (M := N)) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := M) ∧
      IsExtensivelyAmenableModule (k := k) (A := A) (M := P) := by
  obtain ⟨s, hs, e, he⟩ := exists_linearEquiv_of_shortExact i p hi hp hexact
  have hpi (m : M) : p (i m) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hexact]
    exact LinearMap.mem_range_self i m
  have hpe (v : P × M) : p (e v) = v.1 := by
    rw [he, map_add, hpi, add_zero]
    exact LinearMap.congr_fun hs v.1
  have hep (n : N) : (e.symm n).1 = p n := by
    simpa using (hpe (e.symm n)).symm
  have hfirst (a : A) (v : P × M) : (e.symm (a • e v)).1 = a • v.1 := by
    rw [hep, hpA, hpe]
  have hkernel (a : A) (m : M) : e (0, a • m) = a • e (0, m) := by
    rw [he, he, map_zero, zero_add, zero_add, hiA]
  let bP := Module.Free.chooseBasis k P
  let bM := Module.Free.chooseBasis k M
  let coordinates := symmetricProductCoordinates bP bM
  have hsplit : IsExtensivelyAmenableModule (k := k) (A := A) (M := P × M) :=
    isExtensivelyAmenable_of_polynomial_leading
      ((symmetricEquiv e).symm.trans coordinates) coordinates relativePolynomialWeight
      (symmetricMeasuringCoordinates_split_leading e hfirst hkernel bP bM) hN
  refine ⟨?_, hN.of_surjective p hpA hp⟩
  exact hsplit.of_surjective (LinearMap.snd k P M) (fun _ _ => rfl)
    (fun m => ⟨(0, m), rfl⟩)

/-- **Theorem E of the extensive-amenability article.** In every short exact
sequence, the middle module is extensively amenable exactly when both the
submodule and the quotient are. This holds over every field. -/
theorem isExtensivelyAmenable_exact_iff
    (i : M →ₗ[k] N) (p : N →ₗ[k] P)
    (hiA : ∀ (a : A) m, i (a • m) = a • i m)
    (hpA : ∀ (a : A) n, p (a • n) = a • p n)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p) :
    IsExtensivelyAmenableModule (k := k) (A := A) (M := N) ↔
      IsExtensivelyAmenableModule (k := k) (A := A) (M := M) ∧
        IsExtensivelyAmenableModule (k := k) (A := A) (M := P) :=
  ⟨isExtensivelyAmenable_shortExact_components i p hiA hpA hi hp hexact,
    fun h => isExtensivelyAmenable_of_shortExact i p hiA hpA hi hp hexact h.1 h.2⟩

end

end HopfAmenability
