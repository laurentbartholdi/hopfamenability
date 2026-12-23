/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Boxes
public import ExtensiveAmenability.PolynomialAction
public import Mathlib.Tactic.TFAE

/-! # Theorem F for permutation modules -/

@[expose] public section

open Module TensorProduct

namespace ExtensiveAmenability.PolynomialAction

noncomputable section

variable (k : Type*) [Field k] {X G : Type*} [Group G] [MulAction G X]

local notation "SymX" => SymmetricAlgebra k (MonoidAlgebra k X)
local notation "N" => (X →₀ ℕ)
local notation "op" => smashAction (induced k G X)

def generator : X ⊕ G → Module.End k SymX
  | .inl x => op (test k (Finsupp.single x 1, (1 : G)))
  | .inr g => op (test k (0, g))

theorem generator_apply (i : X ⊕ G) (d : N) :
    generator k i (mon k X d) = mon k X (move i d) := by
  cases i with
  | inl x =>
    simp only [generator, act_test, move, step, one_smul]
    rw [show d.mapDomain (fun x => x) = d from Finsupp.mapDomain_id]
  | inr g => simp only [generator, act_test, move, zero_add]

theorem op_comp (a b : N) (g : G) :
    op (test k (a+b,g)) = op (test k (a,1)) * op (test k (b,g)) := by
  apply (mon k X).ext
  intro d
  rw [Module.End.mul_apply, act_test, act_test, act_test]
  simp only [one_smul, add_assoc]
  rw [show (b + d.mapDomain (g • ·)).mapDomain (fun x => x) = _ from
    Finsupp.mapDomain_id]

theorem generated (a : SymX ⊗[k] MonoidAlgebra k G) :
    op a ∈ Algebra.adjoin k (Set.range (generator k (G := G) (X := X))) := by
  let B := Algebra.adjoin k (Set.range (generator k (G := G) (X := X)))
  have hg (i : X ⊕ G) : generator k i ∈ B := Algebra.subset_adjoin ⟨_, rfl⟩
  have hm (d : N) : op (test k (d,1)) ∈ B := by
    induction d using Finsupp.induction_linear with
    | zero => exact hg (Sum.inr 1)
    | add a b ha hb => rw [op_comp]; exact B.mul_mem ha hb
    | single x n =>
      induction n with
      | zero => rw [Finsupp.single_zero]; exact hg (Sum.inr 1)
      | succ n ih =>
        rw [Finsupp.single_add, op_comp]
        exact B.mul_mem ih (hg (.inl x))
  have hall : Submodule.span k (Set.range (test k (G := G) (X := X))) ≤
      B.toSubmodule.comap op := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,g⟩,rfl⟩
    change op (test k (d,g)) ∈ B
    simpa only [← op_comp, add_zero] using B.mul_mem (hm d)
      (show op (test k (0,g)) ∈ B from hg (.inr g))
  rw [span_test] at hall
  exact hall (Submodule.mem_top : a ∈ ⊤)

def space (L : Finset N) : Submodule k SymX := Submodule.span k (mon k X '' (L : Set N))

instance space_finite (L : Finset N) : FiniteDimensional k (space k L) :=
  FiniteDimensional.span_of_finite _ (L.finite_toSet.image _)

theorem dim_space (L : Finset N) : finrank k (space k L) = L.card := by
  unfold space
  rw [Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (mon k X).linearIndependent.comp _ Subtype.val_injective

theorem extensive_of_action (h : ExtAmenableAction G X) :
    ExtAmenableAct (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap := by
  classical
  apply folner_of_generator_expansion op (generated k)
  intro S hs ε hε
  have ht (s : S) : ∃ i : X ⊕ G, generator k i = s.val := hs s.property
  choose f hf using ht
  let I := Finset.univ.image f
  obtain ⟨L,D,hL,hLD,hd,hm⟩ := monomial_sets h I ε hε
  refine ⟨space k L,space k D,inferInstance,inferInstance,
    Submodule.span_mono (Set.image_mono hLD),?_,?_⟩
  · rwa [dim_space,dim_space]
  intro s hS
  let t : S := ⟨s,hS⟩
  change (space k L).map t.val ≤ _
  rw [← hf t, space, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  rw [generator_apply]
  exact Submodule.subset_span ⟨_,hm _ (Finset.mem_image_of_mem f
    (Finset.mem_univ t)) y hy,rfl⟩

theorem equivalences (G X : Type*) [Group G] [MulAction G X] : List.TFAE
    [ExtAmenableAct (Representation.ofMulAction k G X).asAlgebraHom.toLinearMap,
     ExtAmenableAction G X, AffineLampAmenable G X] := by
  tfae_have 1 → 3 := affine_of_extensive k
  tfae_have 3 → 2 := AffineLampAmenable.extAmenableAction
  tfae_have 2 → 1 := extensive_of_action k
  tfae_finish

end

end ExtensiveAmenability.PolynomialAction
