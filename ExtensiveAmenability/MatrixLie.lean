/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.MatrixUnits
public import Amenability.ElementaryLieAlgebra

/-! # Simplicity of the projective elementary Lie algebra in every characteristic -/

@[expose] public section

namespace ExtensiveAmenability.MatrixLie
noncomputable section

open Matrix HopfAmenability LieSubalgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k R : Type*) [Field k] [Ring R] [Algebra k R]

def sl : LieSubalgebra k (Mat R) :=
  lieSpan k (Mat R) {x | ∃ i j : Idx, i ≠ j ∧ ∃ a : R, x = single i j a}

abbrev G := (sl k R) ⧸ LieAlgebra.center k (sl k R)

def π : sl k R →ₗ⁅k⁆ G k R := LieIdeal.quotientMkLieHom _

theorem onto : Function.Surjective (π k R) := LieIdeal.quotientMkLieHom_surjective _

variable {R} {i j l : Idx}

def elem (h : i ≠ j) : R →ₗ[k] sl k R :=
  (singleLinearMap k i j).codRestrict (sl k R).toSubmodule
    (fun a => subset_lieSpan ⟨i,j,h,a,rfl⟩)

def root (h : i ≠ j) : R →ₗ[k] G k R := (π k R).toLinearMap.comp (elem k h)

theorem elem_chain (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b : R) :
    ⁅elem k hij a, elem k hjl b⁆ = elem k hil (a*b) :=
  Subtype.ext (chain hil a b)

theorem root_chain (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b : R) :
    ⁅root k hij a, root k hjl b⁆ = root k hil (a*b) := by
  change ⁅π k R (elem k hij a), π k R (elem k hjl b)⁆ = π k R _
  rw [← LieHom.map_lie, elem_chain k hij hjl hil]

theorem root_injective (hij : i ≠ j) : Function.Injective (root k hij (R := R)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hc : elem k hij a ∈ LieAlgebra.center k (sl k R) :=
    (Submodule.Quotient.mk_eq_zero _).mp ha
  obtain ⟨l,li,lj,_,_⟩ := fresh i j i j
  have he := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hc (elem k li 1)
  rw [elem_chain k li hij lj, one_mul] at he
  have he' : single l j a = (0 : Mat R) := congrArg Subtype.val he
  simpa using congrArg (fun X : Mat R => X l j) he'

theorem sl_le (T : LieSubalgebra k (sl k R))
    (h : ∀ i j (hij : i ≠ j) (a : R), elem k hij a ∈ T) : T = ⊤ := by
  have ht : sl k R ≤ T.map (sl k R).incl := by
    apply lieSpan_le.mpr
    rintro _ ⟨i,j,hij,a,rfl⟩
    exact ⟨_, h i j hij a, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := ht x.property
  exact (show y = x from Subtype.ext he) ▸ hy

theorem roots_generate (T : LieSubalgebra k (G k R))
    (h : ∀ i j (hij : i ≠ j) (a : R), root k hij a ∈ T) : T = ⊤ := by
  have ht := sl_le k (T.comap (π k R)) h
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := onto k R x
  exact (show y ∈ T.comap (π k R) by rw [ht]; trivial)

variable {k}

theorem isSimple [Nontrivial R] (hf : Full k R) : LieAlgebra.IsSimple k (G k R) := by
  constructor
  · intro I
    let J := (I.toSubmodule.comap (π k R).toLinearMap).map (sl k R).incl.toLinearMap
    have hj : Stable J := by
      rintro i j hij a _ ⟨y,hy,rfl⟩
      refine ⟨⁅elem k hij a,y⁆, ?_, rfl⟩
      change π k R ⁅_,_⁆ ∈ I
      rw [LieHom.map_lie]
      exact I.lie_mem hy
    by_cases hz : ∀ Y ∈ J, ∀ i j, i ≠ j → Y i j = 0
    · left
      apply bot_unique
      intro x hx
      obtain ⟨y,rfl⟩ := onto k R x
      have hy : y.val ∈ J := ⟨y,hx,rfl⟩
      have hc : y ∈ LieAlgebra.center k (sl k R) := by
        apply (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr
        intro z
        apply Subtype.ext
        change ⁅z.val,y.val⁆ = (0 : Mat R)
        have h := z.property
        generalize z.val = Z at h ⊢
        induction h using lieSpan_induction with
        | mem x hx =>
          obtain ⟨i,j,hij,a,rfl⟩ := hx
          exact hj.commutes hz hy hij a
        | zero => rw [zero_lie]
        | add a b _ _ ha hb => rw [add_lie, ha, hb, zero_add]
        | smul t a _ ha => rw [smul_lie, ha, smul_zero]
        | lie a b _ _ ha hb =>
          have he := leibniz_lie a b y.val
          rw [ha,hb,lie_zero,lie_zero,add_zero] at he
          exact he.symm
      exact (Submodule.Quotient.mk_eq_zero _).mpr hc
    · right
      push Not at hz
      obtain ⟨Y,hy,i,j,hij,hne⟩ := hz
      have ht : I.toLieSubalgebra = ⊤ := by
        apply roots_generate
        intro p q hpq b
        obtain ⟨z,hz,he⟩ := hj.all hf hij hy hne hpq b
        have hze : z = elem k hpq b := Subtype.ext he
        subst z
        exact hz
      apply top_unique
      intro x _
      change x ∈ I.toLieSubalgebra
      rw [ht]
      trivial
  · intro ha
    have he := ha.trivial (root k (R := R) (show (0 : Idx) ≠ 1 by decide) 1)
      (root k (show (1 : Idx) ≠ 2 by decide) 1)
    have h02 : (0 : Idx) ≠ 2 := by decide
    rw [root_chain k _ _ h02, one_mul] at he
    exact one_ne_zero (root_injective k h02 (he.trans (map_zero _).symm))

end
end ExtensiveAmenability.MatrixLie
