/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.ExtensiveAmenability
public import ExtensiveAmenability.SymmetricDifferential
public import ExtensiveAmenability.TensorFactorAmenability

/-! # Nonzero extensively amenable modules are amenable

Theorem `thm:ext=>amen` of the extensive-amenability article.
-/

@[expose] public section

open TensorProduct
open scoped SymmetricHopfAction SmashProductAction

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

local notation "R" => SymmetricAlgebra k M
local notation "Ω" => R ⊗[k] M
local notation "B" => SymmetricSmashProduct (k := k) (A := A) (M := M)

/-- **Theorem C.** A nonzero symmetrically extensively amenable module is
ordinarily amenable, in arbitrary characteristic. -/
theorem IsExtensivelyAmenableModule.isAmenable [Nontrivial M]
    (hM : IsExtensivelyAmenableModule (k := k) (A := A) (M := M)) :
    IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := M) := by
  let tensorModule := diagonalHopfModule (k := k) (H := A) (M := R) (Q := M)
  let : SMul A Ω := tensorModule.toSMul
  let : Module A Ω := tensorModule
  let : IsScalarTower k A Ω :=
    diagonalHopfModule_scalarTower (k := k) (H := A) (M := R) (Q := M)
  let d : R →ₗ[k] Ω := symmetricDifferential.toLinearMap
  have hd (a : A) (r : R) : d (a • r) = a • d r := by
    change symmetricDifferential (symmetricAction a r) = a • symmetricDifferential r
    exact (symmetricDifferential_action a r).trans
      (diagonalHopfRepresentation_apply a _).symm
  have htensor : IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := Ω) := by
    intro F hF ε hε
    let : FiniteDimensional k F := hF
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    let opm : B := SmashProduct.includeLeft (SymmetricAlgebra.ι k M m)
    let Fi : Submodule k B := F.map SmashProduct.includeRight.toLinearMap
    let Ft : Submodule k B := Fi ⊔ Fi.map (LinearMap.mulRight k opm) ⊔ k ∙ opm
    have hFtfd : FiniteDimensional k Ft := by dsimp [Ft, Fi]; infer_instance
    obtain ⟨E, hE, hEfd, hEB⟩ := hM Ft hFtfd (ε / 2) (by positivity)
    let : FiniteDimensional k E := hEfd
    let Z : Submodule k R := algebraModuleExpansion Ft E
    let : FiniteDimensional k Z := by dsimp [Z]; let := hFtfd; infer_instance
    let Em : Submodule k R := E ⊔ E.map (LinearMap.mulLeft k (SymmetricAlgebra.ι k M m))
    let V : Submodule k Ω := Em.map d
    let : FiniteDimensional k Em := by dsimp [Em]; infer_instance
    let : FiniteDimensional k V := by dsimp [V]; infer_instance
    have hact (b : B) (hb : b ∈ Ft) (r : R) (hr : r ∈ E) : b • r ∈ Z :=
      (le_sup_right : Submodule.map₂ (Algebra.lsmul k k R : B →ₐ[k] _).toLinearMap Ft E ≤ Z)
        (Submodule.apply_mem_map₂ _ hb hr)
    have hopm : opm ∈ Ft := (le_sup_right : k ∙ opm ≤ Ft)
      (Submodule.mem_span_singleton_self opm)
    have hi (a : A) (ha : a ∈ F) : SmashProduct.includeRight a ∈ Ft :=
      (le_sup_left : Fi ⊔ Fi.map (LinearMap.mulRight k opm) ≤ Ft)
        ((le_sup_left : Fi ≤ Fi ⊔ Fi.map (LinearMap.mulRight k opm))
          (Submodule.mem_map_of_mem ha))
    have him (a : A) (ha : a ∈ F) : SmashProduct.includeRight a * opm ∈ Ft :=
      (le_sup_left : Fi ⊔ Fi.map (LinearMap.mulRight k opm) ≤ Ft)
        ((le_sup_right : Fi.map (LinearMap.mulRight k opm) ≤
          Fi ⊔ Fi.map (LinearMap.mulRight k opm))
          (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ha)))
    have hEmZ : Em ≤ Z := by
      refine sup_le (le_algebraModuleExpansion Ft E) ?_
      rintro _ ⟨r, hr, rfl⟩
      simpa only [opm, SmashProduct.includeLeft_smul, LinearMap.mulLeft_apply]
        using hact opm hopm r hr
    have hFEmZ : algebraModuleExpansion F Em ≤ Z := by
      refine sup_le hEmZ ?_
      rw [Submodule.map₂_le]
      intro a ha x hx
      obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨t, ht, rfl⟩ := hs
      change a • (r + SymmetricAlgebra.ι k M m * t) ∈ Z
      rw [smul_add]
      apply Z.add_mem
      · simpa only [SmashProduct.includeRight_smul] using hact _ (hi a ha) r hr
      · have h := hact _ (him a ha) t ht
        simpa only [mul_smul, opm, SmashProduct.includeLeft_smul,
          SmashProduct.includeRight_smul] using h
    have hFV : algebraModuleExpansion F V ≤ Z.map d := by
      rw [← algebraModuleExpansion_map d hd]
      exact Submodule.map_mono hFEmZ
    have hhalf : sfinrank k E ≤ 2 * sfinrank k V :=
      symmetricDifferential_half_dimension hm E
    have hV : V ≠ ⊥ := by
      intro hV
      rw [hV] at hhalf
      have hEpos : 0 < sfinrank k E := by
        let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
        exact Module.finrank_pos
      have hz : sfinrank k E ≤ 0 := by simpa [sfinrank] using hhalf
      omega
    have hdim := sfinrank_image_increment_le d hEmZ
    have hmono := Submodule.finrank_mono hFV
    have hEE : sfinrank k E ≤ sfinrank k Em := Submodule.finrank_mono le_sup_left
    have hdimQ : (sfinrank k (Z.map d) : ℚ) + sfinrank k Em ≤
        sfinrank k Z + sfinrank k V := by exact_mod_cast hdim
    have hmonoQ : (sfinrank k (algebraModuleExpansion F V) : ℚ) ≤
        sfinrank k (Z.map d) := by exact_mod_cast hmono
    have hEEQ : (sfinrank k E : ℚ) ≤ sfinrank k Em := by exact_mod_cast hEE
    have hhalfQ : (sfinrank k E : ℚ) ≤ 2 * sfinrank k V := by exact_mod_cast hhalf
    change (sfinrank k Z : ℚ) ≤ (1 + ε / 2) * sfinrank k E at hEB
    refine ⟨V, hV, inferInstance, ?_⟩
    nlinarith
  apply htensor.tensorFactor (LinearMap.id : Ω →ₗ[k] Ω) Function.injective_id
  intro a x
  exact diagonalHopfModule_smul a x

end

end HopfAmenability
