/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SmashProductRelativeNormalForm
public import ExtensiveAmenability.SmashProductHopfFunctor
public import ExtensiveAmenability.SmashProductExactSequence
public import ExtensiveAmenability.NormalBasisModule

/-! # Coalgebra normal bases for relative smash products -/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAmenability.SmashProduct

noncomputable section

variable {k H R S T : Type*} [Field k]
variable [Ring H] [HopfAlgebra k H] [IsCocomm k H]
variable [Ring R] [HopfAlgebra k R] [Module H R] [IsScalarTower k H R]
variable [IsHopfModuleAlgebra k H R] [IsHopfModuleCoalgebra k H R]
variable [Ring S] [HopfAlgebra k S] [Module H S] [IsScalarTower k H S]
variable [IsHopfModuleAlgebra k H S] [IsHopfModuleCoalgebra k H S]
variable [Ring T] [HopfAlgebra k T] [Module H T] [IsScalarTower k H T]
variable [IsHopfModuleAlgebra k H T] [IsHopfModuleCoalgebra k H T]

/-- The relative quotient applies the coefficient quotient and kills the actor
by its counit. It is a coalgebra map, not generally an algebra map. -/
def relativeQuotientCoalgHom (p : HopfAlgebraHom (k := k) (H := S) T) :
    SmashProduct k S H →ₗc[k] T :=
  p.toCoalgHom.comp coefficientProjectionCoalgHom

omit [IsCocomm k H] [IsHopfModuleCoalgebra k H S]
  [IsHopfModuleAlgebra k H T] [IsHopfModuleCoalgebra k H T]
  [Module H T] [IsScalarTower k H T] in
@[simp]
theorem relativeQuotientCoalgHom_tmul (p : HopfAlgebraHom (k := k) (H := S) T)
    (r : S) (a : H) :
    relativeQuotientCoalgHom p (tmul (k := k) r a) = Coalgebra.counit (R := k) a • p r :=
  _root_.map_smul p.toAlgHom _ _

omit [IsCocomm k H] [IsHopfModuleCoalgebra k H R] [IsHopfModuleCoalgebra k H S]
  [IsHopfModuleAlgebra k H T] [IsHopfModuleCoalgebra k H T]
  [Module H T] [IsScalarTower k H T] in
/-- Its value on normal-form coordinates is the counit on the kernel factor. -/
theorem relativeQuotientCoalgHom_normalForm
    (f : HopfAlgebraHom (k := k) (H := R) S)
    (p : HopfAlgebraHom (k := k) (H := S) T)
    (s : HopfAlgebraHom (k := k) (H := T) S)
    (hpf : ∀ r, p (f r) = algebraMap k T (Coalgebra.counit (R := k) r))
    (hps : ∀ t, p (s t) = t) (e : T ⊗[k] R ≃ₗ[k] S)
    (he : ∀ t r, e (t ⊗ₜ[k] r) = s t * f r)
    (t : T) (x : SmashProduct k R H) :
    relativeQuotientCoalgHom p (relativeNormalEquiv e (t ⊗ₜ[k] x)) =
      Coalgebra.counit (R := k) x • t := by
  suffices ∀ z : R ⊗[k] H,
      relativeQuotientCoalgHom p (relativeNormalEquiv e (t ⊗ₜ[k] tensorEquiv.symm z)) =
        Coalgebra.counit (R := k) (tensorEquiv.symm z : SmashProduct k R H) • t
      from this (tensorEquiv x)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, tmul_add, add_smul, hz, hw]
  | tmul r a =>
    change relativeQuotientCoalgHom p
      (relativeNormalEquiv e (t ⊗ₜ[k] tmul (k := k) r a)) =
        (Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) r) • t
    rw [relativeNormalEquiv_tmul_tmul, he, relativeQuotientCoalgHom_tmul]
    rw [map_mul, hps, hpf, ← Algebra.commutes,
      ← Algebra.smul_def, smul_smul]

open scoped SmashProductAction

section QuotientAction

variable [Module (SmashProduct k S H) T] [IsScalarTower k (SmashProduct k S H) T]

omit [IsCocomm k H] [IsHopfModuleCoalgebra k H S]
  [IsHopfModuleCoalgebra k H T] [IsScalarTower k (SmashProduct k S H) T] in
/-- The relative quotient is the orbit map of the unit in the quotient action. -/
theorem relativeQuotientCoalgHom_eq_smul_one
    (p : HopfAlgebraHom (k := k) (H := S) T)
    (hp : ∀ (a : H) r, p (a • r) = a • p r)
    (hact : ∀ (b : SmashProduct k S H) (t : T), b • t = map p.toAlgHom hp b • t)
    (b : SmashProduct k S H) : relativeQuotientCoalgHom p b = b • (1 : T) := by
  rw [hact]
  suffices ∀ z : S ⊗[k] H, relativeQuotientCoalgHom p (tensorEquiv.symm z) =
      map p.toAlgHom hp (tensorEquiv.symm z) • (1 : T) from this (tensorEquiv b)
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, add_smul, hz, hw]
  | tmul r a =>
    change relativeQuotientCoalgHom p (tmul (k := k) r a) =
      map p.toAlgHom hp (tmul r a) • (1 : T)
    rw [relativeQuotientCoalgHom_tmul, map_tmul, tmul_smul,
      IsHopfModuleAlgebra.smul_one (k := k), ← Algebra.commutes, ← Algebra.smul_def]

/-- The relative normal basis is obtained from the actual tensor coordinates,
coalgebra section, and inclusion. No amenability conclusion is stored here. -/
def relativeCoalgebraNormalBasis
    (f : HopfAlgebraHom (k := k) (H := R) S)
    (hf : ∀ (a : H) r, f (a • r) = a • f r)
    (p : HopfAlgebraHom (k := k) (H := S) T)
    (hp : ∀ (a : H) r, p (a • r) = a • p r)
    (s : HopfAlgebraHom (k := k) (H := T) S)
    (hpf : ∀ r, p (f r) = algebraMap k T (Coalgebra.counit (R := k) r))
    (hps : ∀ t, p (s t) = t) (e : T ⊗[k] R ≃ₗ[k] S)
    (he : ∀ t r, e (t ⊗ₜ[k] r) = s t * f r)
    (hact : ∀ (b : SmashProduct k S H) (t : T), b • t = map p.toAlgHom hp b • t) :
    CoalgebraNormalBasis k (SmashProduct k R H) (SmashProduct k S H) T where
  inclusion := map f.toAlgHom hf
  quotient := relativeQuotientCoalgHom p
  quotient_equivariant := by
    intro b c
    change relativeQuotientCoalgHom p (b * c) = b • relativeQuotientCoalgHom p c
    rw [relativeQuotientCoalgHom_eq_smul_one p hp hact,
      relativeQuotientCoalgHom_eq_smul_one p hp hact, mul_smul]
  sectionMap := (includeLeftCoalgHom (H := H)).comp s.toCoalgHom
  section_rightInverse := by
    intro t
    change relativeQuotientCoalgHom p (includeLeftCoalgHom (H := H) (s t)) = t
    rw [includeLeftCoalgHom_apply, includeLeft_apply, relativeQuotientCoalgHom_tmul]
    simp [hps]
  equiv := relativeNormalEquiv e
  equiv_tmul := by
    intro t x
    simpa using relativeNormalEquiv_tmul e f.toAlgHom hf s.toAlgHom he t x
  coaction_equiv := by
    apply quotientCoalgebraCoaction_normalBasis_tmul
      (relativeQuotientCoalgHom p) ((includeLeftCoalgHom (H := H)).comp s.toCoalgHom)
      (mapHopfHom f hf) (relativeNormalEquiv e)
    · intro t x
      simpa [mapHopfHom] using relativeNormalEquiv_tmul e f.toAlgHom hf s.toAlgHom he t x
    · intro t x
      change relativeQuotientCoalgHom p
        (includeLeftCoalgHom (k := k) (H := H) (s.toCoalgHom t) * map f.toAlgHom hf x) = _
      rw [HopfAlgebraHom.toCoalgHom_apply, includeLeftCoalgHom_apply]
      rw [← relativeNormalEquiv_tmul e f.toAlgHom hf s.toAlgHom he]
      exact relativeQuotientCoalgHom_normalForm f p s hpf hps e he t x

end QuotientAction

end

end HopfAmenability.SmashProduct
