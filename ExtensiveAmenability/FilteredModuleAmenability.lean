/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.FilteredActionModel

/-! # Amenability transfer for separated descending filtered modules

The argument reuses the repository's induced-filtration dimension theorem.
Neither the algebra nor the module needs a coalgebra structure.
-/

@[expose] public section

namespace HopfAmenability

noncomputable section

variable {k R R' V V' : Type*} [Field k]
variable [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
variable [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable [AddCommGroup V'] [Module k V'] [Module R' V'] [IsScalarTower k R' V']

local instance (W : ℕ → Submodule k V) : AddCommGroup (FiltrationGraded W) :=
  inferInstanceAs (AddCommGroup (Π₀ n, FiltrationPiece W n))

namespace DescendingActionModel

variable (d : DescendingActionModel k R R' V V')

/-- Initial forms, transported to the concrete target module. -/
def initial (E : Submodule k V) : Submodule k V' :=
  (initialSubspace d.moduleFiltration E).map d.moduleEquiv.toLinearMap

/-- Lift every homogeneous coordinate of a finite testing space. -/
def coefficientLift (F : Submodule k R') : Submodule k R :=
  liftHomogeneousSubspace d.coefficientFiltration (F.map d.coefficientEquiv.symm.toLinearMap)

/-- The leading action cannot increase the expansion dimension. -/
theorem expansion_initial_le (F : Submodule k R') (E : Submodule k V) :
    algebraModuleExpansion F (d.initial E) ≤
      d.initial (algebraModuleExpansion (d.coefficientLift F) E) := by
  apply sup_le
  · exact Submodule.map_mono (initialSubspace_mono _ le_sup_left)
  · apply Submodule.map₂_le.mpr
    rintro f hf _ ⟨v, hv, rfl⟩
    classical
    let g := d.coefficientEquiv.symm f
    have hg : g ∈ F.map d.coefficientEquiv.symm.toLinearMap := ⟨f, hf, rfl⟩
    have hsum : f = ∑ i ∈ g.support,
        filtrationSymbol d.coefficientEquiv i
          (filtrationPieceSection d.coefficientFiltration i (g i)) := by
      calc
        f = d.coefficientEquiv g := (d.coefficientEquiv.apply_symm_apply f).symm
        _ = d.coefficientEquiv (∑ i ∈ g.support, DirectSum.of _ i (g i)) := by
          rw [DirectSum.sum_support_of]
        _ = _ := by
          simp only [map_sum, filtrationSymbol, LinearMap.comp_apply,
            LinearEquiv.coe_coe, Submodule.mkQ_apply, filtrationPiece_mk_section]
          rfl
    change f • d.moduleEquiv v ∈ _
    rw [hsum, Finset.sum_smul]
    apply Submodule.sum_mem
    intro i _
    let r := filtrationPieceSection d.coefficientFiltration i (g i)
    have hr : (r : R) ∈ d.coefficientLift F := by
      apply Submodule.mem_iSup_of_mem i
      exact ⟨g, hg, rfl⟩
    induction hv using Submodule.iSup_induction' with
    | mem j v hv =>
      obtain ⟨x, rfl⟩ := hv
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        change filtrationSymbol d.coefficientEquiv i r •
          filtrationSymbol d.moduleEquiv j (⟨x.1.1, x.2⟩ : d.moduleFiltration j) ∈ _
        rw [d.leading_action]
        apply filtrationSymbol_mem_initial
        exact Submodule.mem_sup_right
          (Submodule.apply_mem_map₂ (Algebra.lsmul k k V).toLinearMap hr x.1.2)
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [map_add, smul_add] using Submodule.add_mem _ hx hy

end DescendingActionModel

/-- The dimension argument for initial forms needs only finite coefficient
lifts with the proved expansion inclusion. This separates linear algebra from
the particular presentation of the homogeneous acting operators. -/
theorem isAlgebraicallyAmenableModule_of_initial_expansion
    (W : ℕ → Submodule k V) (hW : Antitone W) (hzero : W 0 = ⊤)
    (hsep : ⨅ n, W n = ⊥) (e : FiltrationGraded W ≃ₗ[k] V')
    (hlift : ∀ F : Submodule k R', FiniteDimensional k F →
      ∃ F₀ : Submodule k R, FiniteDimensional k F₀ ∧ ∀ E : Submodule k V,
        algebraModuleExpansion F ((initialSubspace W E).map e.toLinearMap) ≤
          (initialSubspace W (algebraModuleExpansion F₀ E)).map e.toLinearMap)
    (hV : IsAlgebraicallyAmenableModule (k := k) (A := R) (Q := V)) :
    IsAlgebraicallyAmenableModule (k := k) (A := R') (Q := V') := by
  intro F hF ε hε
  obtain ⟨F₀, hF₀, hexp⟩ := hlift F hF
  let : FiniteDimensional k F₀ := hF₀
  obtain ⟨E, hE, hEfd, hratio⟩ := hV F₀ hF₀ ε hε
  let : FiniteDimensional k E := hEfd
  let Eplus := algebraModuleExpansion F₀ E
  let initial := fun E : Submodule k V => (initialSubspace W E).map e.toLinearMap
  let : FiniteDimensional k Eplus := finiteDimensional_algebraModuleExpansion _ _
  obtain ⟨n, hn⟩ := exists_inf_filtration_eq_bot W hW hsep E
  obtain ⟨m, hm⟩ := exists_inf_filtration_eq_bot W hW hsep Eplus
  let : FiniteDimensional k (initialSubspace W E) :=
    finiteDimensional_initialSubspace W hW E n hn
  let : FiniteDimensional k (initialSubspace W Eplus) :=
    finiteDimensional_initialSubspace W hW Eplus m hm
  let : FiniteDimensional k (initial E) := Module.Finite.map _ e.toLinearMap
  let : FiniteDimensional k (initial Eplus) := Module.Finite.map _ e.toLinearMap
  have hdimE : sfinrank k (initial E) = sfinrank k E :=
    (e.finrank_map_eq _).trans (finrank_initialSubspace W hW hzero E n hn)
  have hdimEplus : sfinrank k (initial Eplus) = sfinrank k Eplus :=
    (e.finrank_map_eq _).trans (finrank_initialSubspace W hW hzero Eplus m hm)
  have hnonzero : initial E ≠ ⊥ := by
    intro hbot
    have hzero : sfinrank k E = 0 := by rw [← hdimE, hbot]; exact finrank_bot k V'
    have hpos : 0 < sfinrank k E := by
      let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
      exact Module.finrank_pos
    omega
  refine ⟨initial E, hnonzero, inferInstance, ?_⟩
  calc
    (sfinrank k (algebraModuleExpansion F (initial E)) : ℚ) ≤
        sfinrank k (initial Eplus) := by
      exact_mod_cast Submodule.finrank_mono (hexp E)
    _ = sfinrank k Eplus := by rw [hdimEplus]
    _ ≤ (1 + ε) * sfinrank k E := hratio
    _ = (1 + ε) * sfinrank k (initial E) := by rw [hdimE]

/-- Amenability passes to the concrete associated-graded module of a
separated descending filtration. -/
theorem DescendingActionModel.isAlgebraicallyAmenableModule
    (d : DescendingActionModel k R R' V V')
    (hV : IsAlgebraicallyAmenableModule (k := k) (A := R) (Q := V)) :
    IsAlgebraicallyAmenableModule (k := k) (A := R') (Q := V') := by
  apply isAlgebraicallyAmenableModule_of_initial_expansion
    d.moduleFiltration d.antitone_module d.module_zero d.module_separated d.moduleEquiv ?_ hV
  intro F hF
  let : FiniteDimensional k F := hF
  exact ⟨d.coefficientLift F, finiteDimensional_liftHomogeneousSubspace _ _,
    d.expansion_initial_le F⟩

end

end HopfAmenability
