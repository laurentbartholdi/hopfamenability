/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.SubmoduleFinrank
public import Mathlib

/-!
# Amenability of modules over associative algebras

This is the common, coalgebra-free predicate used by the symmetric and
exterior constructions. The nonzero witness is necessary with the non-strict
inequality; the equivalent strict formulation does not need that condition.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {Q : Type w}
variable [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]

/-- The algebraic expansion, without any coalgebraic assumptions. -/
def algebraModuleExpansion (F : Submodule k A) (E : Submodule k Q) :
    Submodule k Q :=
  E ⊔ Submodule.map₂ (Algebra.lsmul k k Q).toLinearMap F E

/-- Elek amenability for a module over an arbitrary associative algebra. -/
def IsAlgebraicallyAmenableModule : Prop :=
  ∀ (F : Submodule k A), FiniteDimensional k F →
    ∀ ε : ℚ, 0 < ε →
      ∃ E : Submodule k Q,
        E ≠ ⊥ ∧ FiniteDimensional k E ∧
          (sfinrank k (algebraModuleExpansion F E) : ℚ) ≤
            (1 + ε) * sfinrank k E

@[simp]
theorem algebraModuleExpansion_bot (F : Submodule k A) :
    algebraModuleExpansion F (⊥ : Submodule k Q) = ⊥ := by
  simp [algebraModuleExpansion]

@[simp]
theorem algebraModuleExpansion_top (F : Submodule k A) :
    algebraModuleExpansion F (⊤ : Submodule k Q) = ⊤ := by
  simp [algebraModuleExpansion]

theorem le_algebraModuleExpansion (F : Submodule k A) (E : Submodule k Q) :
    E ≤ algebraModuleExpansion F E :=
  le_sup_left

theorem algebraModuleExpansion_mono_left {F G : Submodule k A}
    (h : F ≤ G) (E : Submodule k Q) :
    algebraModuleExpansion F E ≤ algebraModuleExpansion G E :=
  sup_le_sup_left (Submodule.map₂_le_map₂_left h) E

theorem algebraModuleExpansion_mono_right (F : Submodule k A)
    {E D : Submodule k Q} (h : E ≤ D) :
    algebraModuleExpansion F E ≤ algebraModuleExpansion F D :=
  sup_le_sup h (Submodule.map₂_le_map₂_right h)

instance finiteDimensional_algebraModuleExpansion
    (F : Submodule k A) (E : Submodule k Q)
    [FiniteDimensional k F] [FiniteDimensional k E] :
    FiniteDimensional k (algebraModuleExpansion F E) := by
  have : FiniteDimensional k
      (Submodule.map₂ (Algebra.lsmul k k Q).toLinearMap F E) := by
    rw [TensorProduct.map₂_eq_range_lift_comp_mapIncl]
    infer_instance
  unfold algebraModuleExpansion
  infer_instance

/-- Nonzero finite-dimensional modules are amenable, for any acting algebra. -/
theorem isAlgebraicallyAmenableModule_of_finiteDimensional
    [Nontrivial Q] [FiniteDimensional k Q] :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) := by
  intro F _ ε hε
  refine ⟨⊤, top_ne_bot, inferInstance, ?_⟩
  rw [algebraModuleExpansion_top]
  have hdim : (0 : ℚ) ≤ sfinrank k (⊤ : Submodule k Q) := by positivity
  nlinarith

/-- The zero module is not ordinarily amenable. -/
theorem not_isAlgebraicallyAmenableModule_of_subsingleton [Subsingleton Q] :
    ¬ IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) := by
  intro h
  obtain ⟨E, hE, _, _⟩ := h ⊥ inferInstance 1 (by norm_num)
  apply hE
  ext x
  simp [Subsingleton.elim x 0]

/-- Strict Følner inequalities automatically exclude the zero witness. -/
theorem isAlgebraicallyAmenableModule_iff_strict :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) ↔
      ∀ (F : Submodule k A), FiniteDimensional k F →
        ∀ ε : ℚ, 0 < ε →
          ∃ E : Submodule k Q, FiniteDimensional k E ∧
            (sfinrank k (algebraModuleExpansion F E) : ℚ) <
              (1 + ε) * sfinrank k E := by
  constructor
  · intro h F hF ε hε
    obtain ⟨E, hE, hfd, hbound⟩ := h F hF (ε / 2) (by positivity)
    let := hfd
    let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
    have hdim : (0 : ℚ) < sfinrank k E := by
      exact_mod_cast Module.finrank_pos (R := k) (M := E)
    exact ⟨E, hfd, by nlinarith⟩
  · intro h F hF ε hε
    obtain ⟨E, hfd, hbound⟩ := h F hF ε hε
    refine ⟨E, ?_, hfd, hbound.le⟩
    intro hE
    simp [hE] at hbound

/-- The strict boundary-dimension formulation used in the article. -/
theorem isAlgebraicallyAmenableModule_iff_boundary :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) ↔
      ∀ (F : Submodule k A), FiniteDimensional k F →
        ∀ ε : ℚ, 0 < ε →
          ∃ E : Submodule k Q, FiniteDimensional k E ∧
            (sfinrank k (algebraModuleExpansion F E) : ℚ) - sfinrank k E <
              ε * sfinrank k E := by
  rw [isAlgebraicallyAmenableModule_iff_strict]
  apply forall_congr'
  intro F
  apply forall_congr'
  intro hF
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro hε
  apply exists_congr
  intro E
  constructor <;> rintro ⟨hfd, h⟩ <;> exact ⟨hfd, by nlinarith⟩

section Transport

variable {P : Type*} [AddCommGroup P] [Module k P] [Module A P]
variable [IsScalarTower k A P]

/-- Expansion commutes with an equivariant linear map. -/
theorem algebraModuleExpansion_map
    (f : Q →ₗ[k] P) (hf : ∀ (a : A) x, f (a • x) = a • f x)
    (F : Submodule k A) (E : Submodule k Q) :
    (algebraModuleExpansion F E).map f = algebraModuleExpansion F (E.map f) := by
  unfold algebraModuleExpansion
  rw [Submodule.map_sup]
  congr 1
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
    intro a ha x hx
    change f (a • x) ∈
      Submodule.map₂ (Algebra.lsmul k k P).toLinearMap F (E.map f)
    rw [hf]
    exact Submodule.apply_mem_map₂ _ ha (Submodule.mem_map_of_mem hx)
  · rw [Submodule.map₂_le]
    rintro a ha _ ⟨x, hx, rfl⟩
    exact ⟨a • x, Submodule.apply_mem_map₂ _ ha hx, hf a x⟩

/-- An equivariant injection transports Følner spaces to the target.
This direction does not assert permanence under arbitrary quotients. -/
theorem IsAlgebraicallyAmenableModule.of_injective_map
    (hQ : IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q))
    (f : Q →ₗ[k] P) (hf : ∀ (a : A) x, f (a • x) = a • f x)
    (hinj : Function.Injective f) :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := P) := by
  intro F hF ε hε
  obtain ⟨E, hE, hfd, hbound⟩ := hQ F hF ε hε
  let := hfd
  have hmap : E.map f ≠ ⊥ := by
    intro hbot
    apply hE
    apply le_antisymm ?_ bot_le
    intro x hx
    have hfx : f x ∈ E.map f := Submodule.mem_map_of_mem hx
    rw [hbot, Submodule.mem_bot] at hfx
    exact hinj (hfx.trans (map_zero f).symm)
  have hdim (D : Submodule k Q) :
      sfinrank k (D.map f) = sfinrank k D := by
    rw [sfinrank, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hinj.comp D.injective_subtype)
  refine ⟨E.map f, hmap, inferInstance, ?_⟩
  rw [← algebraModuleExpansion_map f hf, hdim, hdim]
  exact hbound

/-- Ordinary amenability is invariant under equivariant linear equivalence. -/
theorem isAlgebraicallyAmenableModule_iff_of_equiv
    (e : Q ≃ₗ[k] P) (he : ∀ (a : A) x, e (a • x) = a • e x) :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) ↔
      IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := P) := by
  constructor
  · intro h
    exact h.of_injective_map e.toLinearMap he e.injective
  · intro h
    apply h.of_injective_map e.symm.toLinearMap ?_ e.symm.injective
    intro a x
    apply e.injective
    simp [he]

end Transport

section ChangeAlgebra

variable {B : Type*} [Ring B] [Algebra k B]
variable [Module B Q] [IsScalarTower k B Q]

/-- Factoring the action through an algebra map does not change expansion
when the coefficient space is mapped to the new acting algebra. -/
theorem algebraModuleExpansion_map_algebra
    (f : A →ₐ[k] B) (hf : ∀ (a : A) (x : Q), f a • x = a • x)
    (F : Submodule k A) (E : Submodule k Q) :
    algebraModuleExpansion (F.map f.toLinearMap) E = algebraModuleExpansion F E := by
  unfold algebraModuleExpansion
  congr 1
  apply le_antisymm
  · rw [Submodule.map₂_le]
    rintro _ ⟨a, ha, rfl⟩ x hx
    change f a • x ∈ Submodule.map₂ (Algebra.lsmul k k Q : A →ₐ[k] _).toLinearMap F E
    rw [hf]
    exact Submodule.apply_mem_map₂ _ ha hx
  · rw [Submodule.map₂_le]
    intro a ha x hx
    change a • x ∈ Submodule.map₂ (Algebra.lsmul k k Q : B →ₐ[k] _).toLinearMap
      (F.map f.toLinearMap) E
    rw [← hf]
    exact Submodule.apply_mem_map₂ _ (Submodule.mem_map_of_mem ha) hx

/-- Amenability is preserved by restricting the acting algebra. -/
theorem IsAlgebraicallyAmenableModule.restrict_algebra
    (hQ : IsAlgebraicallyAmenableModule (k := k) (A := B) (Q := Q))
    (f : A →ₐ[k] B) (hf : ∀ (a : A) (x : Q), f a • x = a • x) :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) := by
  intro F hF ε hε
  let := hF
  obtain ⟨E, hE, hfd, hbound⟩ := hQ (F.map f.toLinearMap) inferInstance ε hε
  refine ⟨E, hE, hfd, ?_⟩
  rwa [algebraModuleExpansion_map_algebra f hf] at hbound

/-- If the action factors through a surjective algebra map, amenability
also passes to the quotient acting algebra. -/
theorem IsAlgebraicallyAmenableModule.descend_algebra
    (hQ : IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q))
    (f : A →ₐ[k] B) (hf : ∀ (a : A) (x : Q), f a • x = a • x)
    (hsurj : Function.Surjective f) :
    IsAlgebraicallyAmenableModule (k := k) (A := B) (Q := Q) := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  intro F hF ε hε
  let : FiniteDimensional k F := hF
  obtain ⟨E, hE, hfd, hbound⟩ := hQ (F.map g) inferInstance ε hε
  have hmap : (F.map g).map f.toLinearMap = F := by
    rw [← Submodule.map_comp, hg, Submodule.map_id]
  refine ⟨E, hE, hfd, ?_⟩
  rwa [← algebraModuleExpansion_map_algebra f hf, hmap] at hbound

theorem isAlgebraicallyAmenableModule_iff_of_surjective_algebra
    (f : A →ₐ[k] B) (hf : ∀ (a : A) (x : Q), f a • x = a • x)
    (hsurj : Function.Surjective f) :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Q) ↔
      IsAlgebraicallyAmenableModule (k := k) (A := B) (Q := Q) :=
  ⟨fun h => h.descend_algebra f hf hsurj, fun h => h.restrict_algebra f hf⟩

end ChangeAlgebra

end

end HopfAmenability
