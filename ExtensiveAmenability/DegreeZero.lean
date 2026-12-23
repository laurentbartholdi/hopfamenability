/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.TensorFactorAmenability
public import ExtensiveAmenability.AlgebraicModuleLocality
public import ExtensiveAmenability.FiniteImageDimension

/-! # Extracting a Følner space in degree zero -/

@[expose] public section

open HopfAmenability Module TensorProduct Coalgebra

namespace ExtensiveAmenability.DegreeZero

noncomputable section

variable {k H Q M V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup Q] [Module k Q] [Module H Q] [IsScalarTower k H Q]
variable [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
variable [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]

/-- A test space for a single finite subcoalgebra. -/
def Good (A : FiniteSubcoalgebra k H) (c : ℚ) (E : Submodule k Q) : Prop :=
  E ≠ ⊥ ∧ FiniteDimensional k E ∧
  (sfinrank k (actionSubspace A.carrier E) : ℚ) ≤ c * finrank k E

variable {A : FiniteSubcoalgebra k H} {c : ℚ} {E : Submodule k Q}

theorem minimal (h : Good A c E) :
    ∃ D : Submodule k Q, Good A c D ∧
      ∀ U : Submodule k Q, U < D → ¬Good A c U := by
  classical
  let P (n : ℕ) := ∃ U : Submodule k Q, Good A c U ∧ finrank k U = n
  have hp : ∃ n, P n := ⟨_, E, h, rfl⟩
  obtain ⟨D, hd, he⟩ := Nat.find_spec hp
  let : FiniteDimensional k D := hd.2.1
  refine ⟨D,hd,fun U hu hU => ?_⟩
  exact Nat.find_min hp ((Submodule.finrank_lt_finrank_of_lt hu).trans_eq he) ⟨U,hU,rfl⟩

/-- Every nonzero equivariant image of a dimension-minimal test space
satisfies the same estimate. This avoids choosing a splitting of the layers. -/
theorem minimal_image (h : Good A c E) (hmin : ∀ U : Submodule k Q, U < E → ¬Good A c U)
    (f : Q →ₗ[k] M) (hf : IsHopfModuleMap (H := H) f) (hne : E.map f ≠ ⊥) :
    Good A c (E.map f) := by
  obtain ⟨_,hfd,hb⟩ := h
  let D := E ⊓ LinearMap.ker f
  have hd : D < E := by
    apply lt_of_le_not_ge inf_le_left
    intro hED
    apply hne
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (hED hx).2
  have hdf : FiniteDimensional k D := Submodule.finiteDimensional_of_le hd.le
  have hl : c * finrank k D ≤ (sfinrank k (actionSubspace A.carrier D) : ℚ) := by
    by_cases heq : D = ⊥
    · rw [heq]; simp
    · exact le_of_not_ge fun hbad => hmin D hd ⟨heq,hdf,hbad⟩
  have hle : actionSubspace A.carrier D ≤ actionSubspace A.carrier E ⊓ LinearMap.ker f := by
    refine le_inf (actionSubspace_mono_right _ hd.le) ?_
    rw [actionSubspace_eq_map₂,Submodule.map₂_le]
    intro a _ x hx
    change f (a • x) = 0
    rw [hf, show f x = 0 from hx.2, smul_zero]
  refine ⟨hne,inferInstance,?_⟩
  rw [← hf.map_actionSubspace]
  have ht := sfinrank_map_add_inf_ker f E
  have ht' := sfinrank_map_add_inf_ker f (actionSubspace A.carrier E)
  have hu := Submodule.finrank_mono hle
  change sfinrank k (E.map f) + sfinrank k D = finrank k E at ht
  rw [← ht, Nat.cast_add, mul_add] at hb
  rw [← ht', Nat.cast_add] at hb
  have hu' : (sfinrank k (actionSubspace A.carrier D) : ℚ) ≤
      sfinrank k (actionSubspace A.carrier E ⊓ LinearMap.ker f) := Nat.cast_le.mpr hu
  change _ ≤ c * (sfinrank k (E.map f) : ℚ)
  linarith

theorem good_preimage (f : M →ₗ[k] Q) (hf : IsHopfModuleMap (H := H) f)
    (hi : Function.Injective f) (h : Good A c E) (hle : E ≤ LinearMap.range f) :
    Good A c (E.comap f) := by
  have he := Submodule.map_comap_eq_self hle
  have hd (D : Submodule k M) : finrank k D = finrank k (D.map f) :=
    (Submodule.equivMapOfInjective f hi D).finrank_eq
  refine ⟨fun h0 => h.1 ?_, ?_, ?_⟩
  · rw [← he, h0, Submodule.map_bot]
  · have : FiniteDimensional k ((E.comap f).map f) := he.symm ▸ h.2.1
    exact (Submodule.equivMapOfInjective f hi (E.comap f)).symm.finiteDimensional
  · unfold sfinrank
    rw [hd (actionSubspace _ _), hd (E.comap f), hf.map_actionSubspace, he]
    exact h.2.2

theorem diagonal_map {W : Type*} [AddCommGroup W] [Module k W] [Module H W]
    [IsScalarTower k H W] (f : Q →ₗ[k] M) (g : V →ₗ[k] W)
    (hf : IsHopfModuleMap (H := H) f) (hg : IsHopfModuleMap (H := H) g)
    (a : H) (z : Q ⊗[k] V) :
    TensorProduct.map f g (diagonalHopfActionBy (k := k) a z) =
      diagonalHopfActionBy (k := k) a (TensorProduct.map f g z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [diagonalHopfActionBy_tmul (ℛ k a), TensorProduct.map_tmul,
      diagonalHopfActionBy_tmul (ℛ k a),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.map_tmul, hf, hg]

variable [Coalgebra k Q] [IsHopfModuleCoalgebra k H Q]

def projected (π : Q →ₗ[k] M) : Q →ₗ[k] M ⊗[k] Q :=
  (π.rTensor Q).comp (Coalgebra.comul (R := k))

theorem projected_smul (π : Q →ₗ[k] M) (hπ : IsHopfModuleMap (H := H) π)
    (a : H) (x : Q) :
    projected π (a • x) = diagonalHopfActionBy (k := k) a (projected π x) := by
  have he : Coalgebra.comul (R := k) (a • x) =
      diagonalHopfActionBy (k := k) a (Coalgebra.comul x) := by
    rw [comul_smul, TensorProduct.comul_tmul, diagonalHopfActionBy_apply]
    rfl
  unfold projected
  rw [LinearMap.comp_apply, he]
  exact diagonal_map π LinearMap.id hπ (fun _ _ => rfl) a _

omit [HopfAlgebra k H] [Module H Q] [IsScalarTower k H Q]
  [Module H M] [IsScalarTower k H M] [IsHopfModuleCoalgebra k H Q] in
theorem projected_ne (π : Q →ₗ[k] M) (hne : ¬E ≤ LinearMap.ker π) :
    E.map (projected π) ≠ ⊥ := by
  intro he
  apply hne
  intro x hx
  have hz : projected π x = 0 := by
    have h : projected π x ∈ E.map (projected π) := ⟨x,hx,rfl⟩
    rwa [he, Submodule.mem_bot] at h
  have ht := congrArg ((Coalgebra.counit (R := k) (A := Q)).lTensor M) hz
  rw [map_zero, projected, LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
    LinearMap.rTensor_tmul] at ht
  have h := congrArg (TensorProduct.rid k M) ht
  simpa using h

variable [Coalgebra.IsCocomm k H]

theorem extract (h : Good A c E) (hmin : ∀ U : Submodule k Q, U < E → ¬Good A c U)
    (π : Q →ₗ[k] M) (hπ : IsHopfModuleMap (H := H) π)
    (j : V →ₗ[k] Q) (hj : IsHopfModuleMap (H := H) j) (hinj : Function.Injective j)
    (hne : ¬ E ≤ LinearMap.ker π)
    (hsub : E.map (projected π) ≤ LinearMap.range (j.lTensor M)) :
    ∃ D : Submodule k V, Good A c D := by
  let modQ := diagonalHopfModule (k := k) (H := H) (M := M) (Q := Q)
  let : SMul H (M ⊗[k] Q) := modQ.toSMul
  let : Module H (M ⊗[k] Q) := modQ
  let : IsScalarTower k H (M ⊗[k] Q) := diagonalHopfModule_scalarTower
  let modV := diagonalHopfModule (k := k) (H := H) (M := M) (Q := V)
  let : SMul H (M ⊗[k] V) := modV.toSMul
  let : Module H (M ⊗[k] V) := modV
  let : IsScalarTower k H (M ⊗[k] V) := diagonalHopfModule_scalarTower
  have hproj : IsHopfModuleMap (H := H) (projected π) := by
    intro a x
    exact (projected_smul π hπ a x).trans (diagonalHopfModule_smul a _).symm
  have hj' : IsHopfModuleMap (H := H) (j.lTensor M) := by
    intro a x
    exact (congrArg (j.lTensor M) (diagonalHopfModule_smul a x)).trans
      ((diagonal_map LinearMap.id j (fun _ _ => rfl) hj a x).trans
        (diagonalHopfModule_smul a _).symm)
  obtain ⟨hD, hfd, hb⟩ := good_preimage _ hj'
    (Module.Flat.lTensor_preserves_injective_linearMap j hinj)
    (minimal_image h hmin _ hproj (projected_ne π hne)) hsub
  let D := (E.map (projected π)).comap (j.lTensor M)
  obtain ⟨W,hw,hfw,hr⟩ := exists_action_ratio_le_of_injective_diagonalMap A
    (LinearMap.id : M ⊗[k] V →ₗ[k] M ⊗[k] V) Function.injective_id
    (fun a x => diagonalHopfModule_smul a x) D hD
  let : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hD
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hdpos : (0 : ℚ) < sfinrank k D := by exact_mod_cast Module.finrank_pos (R := k) (M := D)
  have hwpos : (0 : ℚ) < sfinrank k W := by exact_mod_cast Module.finrank_pos (R := k) (M := W)
  exact ⟨W,hw,hfw,(div_le_iff₀ hwpos).mp (hr.trans ((div_le_iff₀ hdpos).mpr hb))⟩

/-- Degree-zero extraction. Index the filtration with zero in position zero.
Only the projected coproduct condition on consecutive terms is needed. -/
theorem amenable (hQ : HasActionFolnerSubspaces (k := k) (H := H) (M := Q))
    (j : V →ₗ[k] Q) (hj : IsHopfModuleMap (H := H) j) (hi : Function.Injective j)
    (W : ℕ → Submodule H Q) (h0 : W 0 = ⊥) (hm : Monotone W)
    (hex : ∀ x, ∃ n, x ∈ W n)
    (hΔ : ∀ n, ∀ x ∈ W (n + 1),
      projected ((W n).mkQ.restrictScalars k) x ∈ LinearMap.range (j.lTensor (Q ⧸ W n))) :
    HasActionFolnerSubspaces (k := k) (H := H) (M := V) := by
  classical
  intro F hF ε hε
  let F1 : Submodule k H := F ⊔ Submodule.span k {1}
  have : FiniteDimensional k F1 := by unfold F1; infer_instance
  obtain ⟨B,hB⟩ := Coalgebra.exists_finiteSubcoalgebra_containing_submodule F1
  have hFB : F ≤ B.carrier := le_sup_left.trans hB
  have h1 : (1 : H) ∈ B.carrier :=
    hB (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton 1)))
  obtain ⟨D,hd,hfd,hb⟩ := hQ B.carrier inferInstance ε hε
  rw [actionExpansion_eq_actionSubspace_of_one_mem h1] at hb
  obtain ⟨E,hE,hmin⟩ := minimal (show Good B (1+ε) D from ⟨hd,hfd,hb⟩)
  have hfe := hE.2.1
  have hx := exists_le_of_directed_submodule_cover (fun n => (W n).restrictScalars k)
    (show Directed (· ≤ ·) (fun n => (W n).restrictScalars k) from hm.directed_le) hex E
  have hpos : Nat.find hx ≠ 0 := by
    intro heq
    have hg := Nat.find_spec hx
    rw [heq, h0] at hg
    exact hE.1 (bot_unique hg)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have he := Nat.find_spec hx
  rw [hn] at he
  let π := (W n).mkQ.restrictScalars k
  have hne : ¬ E ≤ LinearMap.ker π := by
    intro heq
    apply Nat.find_min hx (show n < Nat.find hx by omega)
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero (W n)).mp (heq hx)
  have hs : E.map (projected π) ≤ LinearMap.range (j.lTensor (Q ⧸ W n)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hΔ n x (he hx)
  obtain ⟨U, hu, hfu, hud⟩ := extract hE hmin π (fun a x => (W n).mkQ.map_smul a x)
    j hj hi hne hs
  have hmono : actionExpansion F U ≤ actionSubspace B.carrier U := by
    rw [← actionExpansion_eq_actionSubspace_of_one_mem h1]
    exact actionExpansion_mono_left hFB U
  exact ⟨U,hu,hfu,(Nat.cast_le.mpr (Submodule.finrank_mono hmono)).trans hud⟩

end

end ExtensiveAmenability.DegreeZero
