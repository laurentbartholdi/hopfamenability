/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.SubmoduleFinrank
public import Mathlib

/-! # Dimension estimates for finite linear images -/

@[expose] public section

namespace HopfAmenability

noncomputable section

universe u v w

variable {k : Type u} {V : Type v} {W : Type w}
variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem sfinrank_map_add_inf_ker (f : V →ₗ[k] W) (E : Submodule k V)
    [FiniteDimensional k E] :
    sfinrank k (E.map f) + sfinrank k (E ⊓ LinearMap.ker f) = sfinrank k E := by
  have h := (f.domRestrict E).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq E,
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at h
  exact h

/-- Taking a linear image cannot increase a finite-dimensional increment. -/
theorem sfinrank_image_increment_le (f : V →ₗ[k] W)
    {E F : Submodule k V} [FiniteDimensional k F] (hEF : E ≤ F) :
    sfinrank k (F.map f) + sfinrank k E ≤
      sfinrank k F + sfinrank k (E.map f) := by
  let : FiniteDimensional k E := Submodule.finiteDimensional_of_le hEF
  have he := sfinrank_map_add_inf_ker f E
  have hf := sfinrank_map_add_inf_ker f F
  have hk : sfinrank k (E ⊓ LinearMap.ker f) ≤ sfinrank k (F ⊓ LinearMap.ker f) :=
    Submodule.finrank_mono (inf_le_inf_right _ hEF)
  omega

/-- A differential retaining an injective image of its kernel on a second
copy of a space loses at most half its dimension. -/
theorem sfinrank_le_two_mul_image_sup
    (d : V →ₗ[k] W) (t : V →ₗ[k] V) (τ : V →ₗ[k] W)
    (hτ : Function.Injective τ)
    (hdt : ∀ x : V, d x = 0 → d (t x) = τ x)
    (E : Submodule k V) [FiniteDimensional k E] :
    sfinrank k E ≤ 2 * sfinrank k ((E ⊔ E.map t).map d) := by
  let D := (E ⊔ E.map t).map d
  let K := E ⊓ LinearMap.ker d
  have hDfd : FiniteDimensional k D := by dsimp [D]; infer_instance
  let := hDfd
  have hE : E.map d ≤ D := Submodule.map_mono le_sup_left
  have hK : K.map τ ≤ D := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨t x, (le_sup_right : E.map t ≤ E ⊔ E.map t)
      (Submodule.mem_map_of_mem hx.1), ?_⟩
    exact hdt x hx.2
  have hKdim : sfinrank k (K.map τ) = sfinrank k K := by
    rw [sfinrank, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hτ.comp K.injective_subtype)
  have he := Submodule.finrank_mono hE
  have hk := Submodule.finrank_mono hK
  have hr := sfinrank_map_add_inf_ker d E
  change sfinrank k (E.map d) ≤ sfinrank k D at he
  change sfinrank k (K.map τ) ≤ sfinrank k D at hk
  rw [hKdim] at hk
  change sfinrank k (E.map d) + sfinrank k K = sfinrank k E at hr
  change sfinrank k E ≤ 2 * sfinrank k D
  omega

end

end HopfAmenability
