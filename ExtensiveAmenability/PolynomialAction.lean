/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.SymmetricAction
public import ExtensiveAmenability.GeneratorTest
public import Amenability.GroupAmenability
public import Amenability.AlgebraicModuleAmenability
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Monomial coordinates for the permutation smash action -/

@[expose] public section

open Module TensorProduct HopfAmenability

namespace ExtensiveAmenability.PolynomialAction

noncomputable section

variable (k : Type*) [Field k] {G X : Type*} [Group G] [MulAction G X]

local notation "SymX" => SymmetricAlgebra k (MonoidAlgebra k X)
local notation "A" => MonoidAlgebra k G
local notation "N" => (X →₀ ℕ)

def mon (X : Type*) := (MonoidAlgebra.basis X k).symmetricAlgebra

theorem mon_apply (d : N) :
    mon k X d = (SymmetricAlgebra.equivMvPolynomial (MonoidAlgebra.basis X k)).symm
      (MvPolynomial.monomial d 1) := by
  simp [mon, Basis.symmetricAlgebra, MvPolynomial.coe_basisMonomials]

@[simp] theorem mon_zero : mon k X 0 = 1 := by
  simp [mon_apply, ← MvPolynomial.C_apply]

theorem mon_add (d e : N) : mon k X (d + e) = mon k X d * mon k X e := by
  simp only [mon_apply, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]

theorem mon_single (x : X) : mon k X (Finsupp.single x 1) =
    SymmetricAlgebra.ι k _ (MonoidAlgebra.basis X k x) := by
  rw [mon_apply, ← SymmetricAlgebra.equivMvPolynomial_symm_X]
  rfl

def induced (G X : Type*) [Group G] [MulAction G X] :=
  symAction (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap

theorem induced_mul (g : G) (s t : SymX) :
    induced k G X (groupBasis g) (s*t) =
      induced k G X (groupBasis g) s * induced k G X (groupBasis g) t := by
  unfold induced
  rw [symAction_mul]
  have he : Coalgebra.comul (R := k) (groupBasis (k := k) g) =
      groupBasis g ⊗ₜ[k] groupBasis g := by simp [groupBasis]
  rw [he, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

theorem induced_mon (g : G) (d : N) :
    induced k G X (groupBasis g) (mon k X d) = mon k X (d.mapDomain (g • ·)) := by
  have h0 : induced k G X (groupBasis g) (mon k X 0) = mon k X (0 : N) := by
    simp [induced, groupBasis]
  induction d using Finsupp.induction_linear with
  | zero => simpa using h0
  | add d e hd he => rw [mon_add, induced_mul, hd, he, Finsupp.mapDomain_add, mon_add]
  | single x a =>
    induction a with
    | zero => simpa using h0
    | succ a ih =>
      rw [Finsupp.single_add, mon_add, induced_mul, ih, Finsupp.mapDomain_add, mon_add,
        Finsupp.mapDomain_single (a := x) (b := 1), mon_single, mon_single]
      simp [induced, groupBasis, Representation.asAlgebraHom_single,
        Representation.ofMulAction_single]

def test (s : N × G) : SymX ⊗[k] A := mon k X s.1 ⊗ₜ[k] groupBasis s.2

theorem act_test (s : N × G) (d : N) :
    smashAction (induced k G X) (test k s) (mon k X d) =
      mon k X (s.1 + d.mapDomain (s.2 • ·)) := by
  rw [test, smashAction_tmul, induced_mon, mon_add]

omit [Group G] [MulAction G X] in
theorem span_test : Submodule.span k (Set.range (test k (G := G) (X := X))) = ⊤ := by
  have h := ((mon k X).tensorProduct (MonoidAlgebra.basis G k)).span_eq
  have he : ⇑((mon k X).tensorProduct (MonoidAlgebra.basis G k)) = test k := by
    funext s
    rw [Basis.tensorProduct_apply, MonoidAlgebra.basis_apply]
    rfl
  rwa [he] at h


def shift (X : Type*) (d : X →₀ ℕ) : X →₀ ℤ :=
  d.mapRange (fun a : ℕ => (a : ℤ)) rfl

theorem shift_add (d e : N) : shift X (d+e) = shift X d + shift X e := by
  ext; simp [shift]

theorem shift_dom (d : N) (g : G) :
    shift X (d.mapDomain (g • ·)) = (shift X d).mapDomain (g • ·) :=
  (Finsupp.mapDomain_mapRange _ d Int.ofNat rfl (by intros; simp)).symm

local notation "Z" => (X →₀ ℤ)

def embed (t : Z) : SymX →ₗ[k] MonoidAlgebra k Z :=
  (mon k X).constr k fun d => MonoidAlgebra.basis Z k (t + shift X d)

theorem embed_injective (t : Z) : Function.Injective (embed k t) := by
  apply Basis.injective_constr_of_linearIndependent
  apply (MonoidAlgebra.basis Z k).linearIndependent.comp (fun d => t + shift X d)
  intro d e h
  exact Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective (add_left_cancel (a := t) h)

theorem embed_mon (t : Z) (d : N) :
    embed k t (mon k X d) = MonoidAlgebra.single (t + shift X d) 1 := by
  rw [embed, Basis.constr_basis, MonoidAlgebra.basis_apply]

/-- Clearing the negative powers simultaneously for a finite family of Laurent monomials. -/
theorem clear_shifts (S : Finset Z) :
    ∃ w : Z, ∀ t ∈ S, ∃ d : N, w + shift X d = t := by
  classical
  let T := insert (0 : Z) S
  let w := T.inf' (Finset.insert_nonempty _ _) id
  refine ⟨w, fun t ht => ?_⟩
  have hwt : w ≤ t := Finset.inf'_le id (Finset.mem_insert_of_mem ht)
  refine ⟨(t-w).mapRange Int.toNat rfl, ?_⟩
  ext x
  have hx := hwt x
  simp [shift]
  omega

def affine (s : Z × G) : Equiv.Perm Z :=
  (Finsupp.domCongr (MulAction.toPerm s.2 : Equiv.Perm X)).toEquiv.trans (Equiv.addLeft s.1)

theorem affine_apply (s : Z × G) (y : Z) : affine s y = s.1 + y.mapDomain (s.2 • ·) := by
  change s.1 + (Finsupp.domCongr (MulAction.toPerm s.2 : Equiv.Perm X)) y = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rfl

theorem affine_one : affine ((0 : Z), (1 : G)) = 1 := by
  ext y : 1
  rw [affine_apply]
  simp only [zero_add, one_smul]
  exact Finsupp.mapDomain_id

local notation "P" => Equiv.Perm Z
local notation "K" => MonoidAlgebra k Z

local instance : Module (MonoidAlgebra k P) K := groupAlgebraModule
local instance : IsScalarTower k (MonoidAlgebra k P) K :=
  IsScalarTower.of_algebraMap_smul (fun r m => by
    change (groupActionRepresentation (G := P)).asAlgebraHom
      (algebraMap k (MonoidAlgebra k P) r) m = r • m
    rw [AlgHom.commutes]
    rfl)

theorem intertwine (s : Z × G) (w : Z) (d : N) (h : w + shift X d = s.1) (r : SymX) :
    groupBasis (k := k) (affine s) • embed k 0 r =
      embed k w (smashAction (induced k G X) (test k (d, s.2)) r) := by
  let f : K →ₗ[k] K := Algebra.lsmul k k K (groupBasis (k := k) (affine s))
  suffices f.comp (embed k 0) =
      (embed k w).comp (smashAction (induced k G X) (test k (d, s.2))) from
    DFunLike.congr_fun this r
  apply (mon k X).ext
  intro y
  simp only [LinearMap.comp_apply, act_test, embed_mon, zero_add, shift_add, shift_dom]
  change MonoidAlgebra.single (affine s) (1 : k) • MonoidAlgebra.single (shift X y) (1 : k) = _
  rw [group_single_smul_single, Equiv.Perm.smul_def, affine_apply, one_mul, ← add_assoc, h]

/-- Linear Følner spaces give Følner sets for all simultaneous affine tests. -/
theorem affine_of_extensive
    (h : ExtAmenableAct (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap) :
    AffineLampAmenable G X := by
  classical
  intro S ε hε
  let T := insert ((0 : Z), (1 : G)) S
  obtain ⟨w, hw⟩ := clear_shifts (T.image Prod.fst)
  have hs (s : T) : ∃ d : N, w + shift X d = s.val.1 :=
    hw _ (Finset.mem_image_of_mem _ s.property)
  choose d hd using hs
  let F := Submodule.span k (Set.range (fun s : T => test k (d s, s.val.2)))
  have hF : FiniteDimensional k F := FiniteDimensional.span_of_finite k (Set.finite_range _)
  obtain ⟨E, hE, he⟩ := h F hF ε hε
  let D := E ⊔ Submodule.map₂ (smashAction (induced k G X)) F E
  change (finrank k D : ℚ) < (1 + ε) * finrank k E at he
  have hD : FiniteDimensional k D := by
    have : FiniteDimensional k (Submodule.map₂ (smashAction (induced k G X)) F E) := by
      rw [TensorProduct.map₂_eq_range_lift_comp_mapIncl]
      infer_instance
    unfold D
    infer_instance
  let V := E.map (embed k (0 : Z))
  have hv : finrank k V = finrank k E :=
    (Submodule.equivMapOfInjective _ (embed_injective k 0) E).finrank_eq.symm
  have hp : (0 : ℚ) < finrank k V := by
    rw [hv]
    by_contra! hz
    exact (not_lt_of_ge (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)
      (Nat.cast_nonneg _))) he
  have hv0 : V ≠ ⊥ := by intro heq; rw [heq] at hp; simp at hp
  let U := S.image affine
  have hsub : actionSubspace (groupActingSubcoalgebra (k := k) U).carrier V ≤
      D.map (embed k w) := by
    rw [actionSubspace_eq_map₂, groupActingSubcoalgebra_carrier]
    apply Submodule.map₂_le.mpr
    rintro a ha _ ⟨r, hr, rfl⟩
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      have hu' : ∃ s : T, affine s.val = u := by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, affine_one⟩
        obtain ⟨s, hst, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨⟨_, Finset.mem_insert_of_mem hst⟩, rfl⟩
      obtain ⟨s,rfl⟩ := hu'
      refine ⟨_, Submodule.mem_sup_right (Submodule.apply_mem_map₂ _
        (Submodule.subset_span (Set.mem_range_self s)) hr), ?_⟩
      exact (intertwine k s.val w (d s) (hd s) r).symm
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using
        (D.map (embed k w)).add_mem ha hb
    | smul a b _ hb => simpa only [map_smul, LinearMap.smul_apply] using
        (D.map (embed k w)).smul_mem a hb
  have hdim : (sfinrank k (actionSubspace
      (groupActingSubcoalgebra (k := k) U).carrier V) : ℚ) ≤ (1+ε) * finrank k V := by
    rw [hv]
    exact (Nat.cast_le.mpr ((Submodule.finrank_mono hsub).trans
      (Submodule.finrank_map_le _ D))).trans he.le
  have hvfd : FiniteDimensional k V := by unfold V; infer_instance
  obtain ⟨Y, hy, hy'⟩ := exists_finset_group_ratio_le U V hv0
  have hpos : (0 : ℚ) < Y.card := by exact_mod_cast Finset.card_pos.mpr hy
  have hratio := (div_le_iff₀ hpos).mp (hy'.trans ((div_le_iff₀ hp).mpr hdim))
  refine ⟨Y, hy, fun s hst => ?_⟩
  have hY : Y ⊆ groupSetExpansion U Y := by
    intro y hy
    exact Finset.mem_image.mpr ⟨(1,y), Finset.mem_product.mpr
      ⟨Finset.mem_insert_self _ _,hy⟩,one_smul _ _⟩
  have hle : Y.image (fun y => s.1 + y.mapDomain (s.2 • ·)) ⊆ groupSetExpansion U Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(affine s,x), Finset.mem_product.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hst),hx⟩,affine_apply s x⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset_sdiff hle (Finset.Subset.refl Y))))
  rw [Finset.card_sdiff_of_subset hY, Nat.cast_sub (Finset.card_le_card hY)]
  linarith

end

end ExtensiveAmenability.PolynomialAction
