/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.AlgebraicModuleAmenability

/-! # Local finite-test transport of module Følner spaces -/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k A B M N : Type*} [Field k]
variable [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

/-- A finite test contained in the image of an algebra map can use a Følner
space from an equivariantly embedded module for the source algebra. -/
theorem exists_algebraModuleExpansion_ratio_of_embedding
    (f : A →ₐ[k] B) (g : M →ₗ[k] N)
    (hg : ∀ (a : A) m, g (a • m) = f a • g m) (hinj : Function.Injective g)
    (hM : IsAlgebraicallyAmenableModule (k := k) (A := A) (Q := M))
    (F : Submodule k B) [FiniteDimensional k F]
    (hF : F ≤ LinearMap.range f.toLinearMap) (ε : ℚ) (hε : 0 < ε) :
    ∃ E : Submodule k N, E ≠ ⊥ ∧ FiniteDimensional k E ∧
      (sfinrank k (algebraModuleExpansion F E) : ℚ) ≤ (1 + ε) * sfinrank k E := by
  obtain ⟨r, hr⟩ := f.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict _))
  let l : F →ₗ[k] A := r.comp (F.subtype.codRestrict _ (fun v => hF v.2))
  have hl (v : F) : f (l v) = v := by
    exact congrArg (fun z : LinearMap.range f.toLinearMap => (z : B))
      (DFunLike.congr_fun hr ⟨v, hF v.2⟩)
  let F₀ := LinearMap.range l
  have hcover : F ≤ F₀.map f.toLinearMap := by
    intro v hv
    exact ⟨l ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hl ⟨v, hv⟩⟩
  obtain ⟨E, hE, hfd, hbound⟩ := hM F₀ (Module.Finite.range l) ε hε
  let := hfd
  have hexp : algebraModuleExpansion F (E.map g) ≤
      (algebraModuleExpansion F₀ E).map g := by
    apply sup_le
    · exact Submodule.map_mono le_sup_left
    · apply Submodule.map₂_le.mpr
      rintro b hb _ ⟨m, hm, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hcover hb
      exact ⟨a • m, Submodule.mem_sup_right
        (Submodule.apply_mem_map₂ _ ha hm), hg a m⟩
  have hdim (D : Submodule k M) : sfinrank k (D.map g) = sfinrank k D := by
    rw [sfinrank, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hinj.comp D.injective_subtype)
  refine ⟨E.map g, ?_, inferInstance, ?_⟩
  · intro hbot
    apply hE
    apply le_antisymm ?_ bot_le
    intro x hx
    have h := Submodule.mem_map_of_mem (f := g) hx
    rw [hbot, Submodule.mem_bot] at h
    exact hinj (h.trans (map_zero g).symm)
  · have hle := Submodule.finrank_mono hexp
    change sfinrank k (algebraModuleExpansion F (E.map g)) ≤
      sfinrank k ((algebraModuleExpansion F₀ E).map g) at hle
    rw [hdim] at hle
    rw [hdim]
    apply le_trans ?_ hbound
    exact_mod_cast hle

omit [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Module A M]
  [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module B N]
  [IsScalarTower k B N] in
/-- A finite-dimensional subspace in a directed union is contained in one term. -/
theorem exists_le_of_directed_submodule_cover {ι : Type*} [Nonempty ι]
    (V : ι → Submodule k M) (hdir : Directed (· ≤ ·) V)
    (hcover : ∀ m, ∃ i, m ∈ V i) (F : Submodule k M) [FiniteDimensional k F] :
    ∃ i, F ≤ V i := by
  have htop : ⨆ i, V i = ⊤ := by
    apply top_unique
    intro m _
    obtain ⟨i, hi⟩ := hcover m
    exact Submodule.mem_iSup_of_mem i hi
  have hcompact := (Submodule.fg_iff_compact F).mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hcompact (Set.range V) (⨆ i, V i)
    (Set.range_nonempty V) hdir.directedOn_range isLUB_iSup (by rw [htop]; exact le_top)
  exact ⟨i, hi⟩

end

end HopfAmenability
