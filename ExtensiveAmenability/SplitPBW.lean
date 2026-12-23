/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import Amenability.UniversalEnvelopingExtension

/-! # Relative PBW decomposition for a Lie subalgebra

Adapt the ordered bases of UniversalEnvelopingExtension to a vector-space
complement. No compatibility of the complement bracket with L is needed.
-/

@[expose] public section
open HopfAmenability Module TensorProduct
namespace ExtensiveAmenability
noncomputable section

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable [LieRing V] [LieAlgebra k V] {K : LieSubalgebra k L}

structure Split (K : LieSubalgebra k L) (V : Type*) [LieRing V] [LieAlgebra k V] where
  quotientProdEquiv : (V × K) ≃ₗ[k] L
  right : ∀ x : K, quotientProdEquiv (0, x) = x

def Split.left (I : Split K V) : V →ₗ[k] L :=
  I.quotientProdEquiv.toLinearMap.comp (LinearMap.inl k V K)

noncomputable def Split.extensionBasis {α β : Type*}
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) : Basis (β ⊕ α) k L :=
  (bQ.prod bI).map (Split.quotientProdEquiv I)

@[simp]
theorem Split.extensionBasis_apply_inl {α β : Type*}
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) (j : β) :
    Split.extensionBasis I bQ bI (Sum.inl j) =
      Split.left I (bQ j) := by
  simp [Split.extensionBasis, Split.left]

@[simp]
theorem Split.extensionBasis_apply_inr {α β : Type*}
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) (j : α) :
    Split.extensionBasis I bQ bI (Sum.inr j) = (bI j : L) := by
  simp [Split.extensionBasis, Split.right]

/-- The split extension basis, ordered with complement indices before subalgebra
indices. -/
noncomputable def Split.extensionBasisLex {α β : Type*}
    [LinearOrder α] [LinearOrder β] (I : Split K V)
    (bQ : Basis β k V) (bI : Basis α k K) :
    Basis (β ⊕ₗ α) k L :=
  (Split.extensionBasis I bQ bI).reindex toLex

@[simp]
theorem Split.extensionBasisLex_apply_inl {α β : Type*}
    [LinearOrder α] [LinearOrder β] (I : Split K V)
    (bQ : Basis β k V) (bI : Basis α k K) (j : β) :
    Split.extensionBasisLex I bQ bI (toLex (Sum.inl j : β ⊕ α)) =
      Split.left I (bQ j) := by
  rw [Split.extensionBasisLex, Module.Basis.reindex_apply]
  exact Split.extensionBasis_apply_inl I bQ bI j

@[simp]
theorem Split.extensionBasisLex_apply_inr {α β : Type*}
    [LinearOrder α] [LinearOrder β] (I : Split K V)
    (bQ : Basis β k V) (bI : Basis α k K) (j : α) :
    Split.extensionBasisLex I bQ bI (toLex (Sum.inr j : β ⊕ α)) =
      (bI j : L) := by
  rw [Split.extensionBasisLex, Module.Basis.reindex_apply]
  exact Split.extensionBasis_apply_inr I bQ bI j

/-- The ordered product of chosen lifts of a quotient PBW word. -/
noncomputable def Split.liftedQuotientMonomial {α β : Type*}
    [LinearOrder α] [LinearOrder β] (I : Split K V)
    (bQ : Basis β k V) (bI : Basis α k K)
    (word : UniversalEnvelopingAlgebra.PBWWord β) :
    UniversalEnvelopingAlgebra k L :=
  UniversalEnvelopingAlgebra.pbwMonomial
    (Split.extensionBasisLex I bQ bI)
    (word.1.map fun j => toLex (Sum.inl j : β ⊕ α))

/-- The PBW linear section `U(V) → U(L)` attached to the split basis. -/
noncomputable def Split.ueaLinearSection
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    UniversalEnvelopingAlgebra k V →ₗ[k]
      UniversalEnvelopingAlgebra k L :=
  (UniversalEnvelopingAlgebra.orderedMonomialBasis bQ).constr k
    (Split.liftedQuotientMonomial I bQ bI)

@[simp]
theorem Split.ueaLinearSection_orderedMonomial
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K)
    (word : UniversalEnvelopingAlgebra.PBWWord β) :
    Split.ueaLinearSection I bQ bI
        (UniversalEnvelopingAlgebra.orderedMonomial bQ word) =
      Split.liftedQuotientMonomial I bQ bI word := by
  rw [← UniversalEnvelopingAlgebra.orderedMonomialBasis_apply bQ word]
  exact Module.Basis.constr_basis
    (UniversalEnvelopingAlgebra.orderedMonomialBasis bQ) k
    (Split.liftedQuotientMonomial I bQ bI) word
noncomputable def Split.extensionPBWMap
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    (UniversalEnvelopingAlgebra k V ⊗[k]
      UniversalEnvelopingAlgebra k K) →ₗ[k]
        UniversalEnvelopingAlgebra k L :=
  (LinearMap.mul' k (UniversalEnvelopingAlgebra k L)).comp
    (TensorProduct.map (Split.ueaLinearSection I bQ bI)
      (UniversalEnvelopingAlgebra.pbwMap
        K.incl).toLinearMap)

@[simp]
theorem Split.extensionPBWMap_tmul
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K)
    (q : UniversalEnvelopingAlgebra k V)
    (a : UniversalEnvelopingAlgebra k K) :
    Split.extensionPBWMap I bQ bI (q ⊗ₜ[k] a) =
      Split.ueaLinearSection I bQ bI q *
        UniversalEnvelopingAlgebra.pbwMap
          K.incl a := by
  rfl

theorem Split.pbwMap_ideal_pbwMonomial
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) (word : List α) :
    UniversalEnvelopingAlgebra.pbwMap
        K.incl
        (UniversalEnvelopingAlgebra.pbwMonomial bI word) =
      UniversalEnvelopingAlgebra.pbwMonomial
        (Split.extensionBasisLex I bQ bI)
        (word.map fun j => toLex (Sum.inr j : β ⊕ α)) := by
  induction word with
  | nil => simp
  | cons j js ih =>
      rw [UniversalEnvelopingAlgebra.pbwMonomial_cons, map_mul,
        UniversalEnvelopingAlgebra.pbwMap_iota, ih, List.map_cons,
        UniversalEnvelopingAlgebra.pbwMonomial_cons,
        Split.extensionBasisLex_apply_inr]
      rfl

/-- On PBW basis tensors, extension multiplication is the corresponding
ordered monomial in the split basis. -/
theorem Split.extensionPBWMap_basis_tmul
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K)
    (qword : UniversalEnvelopingAlgebra.PBWWord β)
    (iword : UniversalEnvelopingAlgebra.PBWWord α) :
    Split.extensionPBWMap I bQ bI
        (UniversalEnvelopingAlgebra.orderedMonomial bQ qword ⊗ₜ[k]
          UniversalEnvelopingAlgebra.orderedMonomial bI iword) =
      UniversalEnvelopingAlgebra.orderedMonomial
        (Split.extensionBasisLex I bQ bI)
        (UniversalEnvelopingAlgebra.combinePBWWords (qword, iword)) := by
  rw [Split.extensionPBWMap_tmul,
    Split.ueaLinearSection_orderedMonomial]
  change Split.liftedQuotientMonomial I bQ bI qword *
      UniversalEnvelopingAlgebra.pbwMap
        K.incl
        (UniversalEnvelopingAlgebra.pbwMonomial bI iword.1) = _
  rw [Split.pbwMap_ideal_pbwMonomial
    (α := α) (β := β) I bQ bI]
  exact (UniversalEnvelopingAlgebra.pbwMonomial_append
    (Split.extensionBasisLex I bQ bI)
    (qword.1.map fun j => toLex (Sum.inl j : β ⊕ α))
    (iword.1.map fun j => toLex (Sum.inr j : β ⊕ α))).symm

/-- PBW multiplication gives the vector-space tensor decomposition
`U(V) ⊗ U(K) ≃ U(L)`. -/
noncomputable def Split.extensionPBWEquiv
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    (UniversalEnvelopingAlgebra k V ⊗[k]
      UniversalEnvelopingAlgebra k K) ≃ₗ[k]
        UniversalEnvelopingAlgebra k L := by
  let qBasis := UniversalEnvelopingAlgebra.orderedMonomialBasis bQ
  let iBasis := UniversalEnvelopingAlgebra.orderedMonomialBasis bI
  let tensorBasis := qBasis.tensorProduct iBasis
  let lBasis0 := UniversalEnvelopingAlgebra.orderedMonomialBasis
    (Split.extensionBasisLex I bQ bI)
  let lBasis := lBasis0.reindex
    UniversalEnvelopingAlgebra.pbwWordSumLexEquiv
  let e := tensorBasis.equiv lBasis (Equiv.refl _)
  apply LinearEquiv.ofBijective (Split.extensionPBWMap I bQ bI)
  have heq : Split.extensionPBWMap I bQ bI = e.toLinearMap := by
    apply tensorBasis.ext
    rintro ⟨qword, iword⟩
    change Split.extensionPBWMap I bQ bI
        (tensorBasis (qword, iword)) = e (tensorBasis (qword, iword))
    rw [Module.Basis.equiv_apply]
    dsimp only [tensorBasis, qBasis, iBasis, lBasis, lBasis0]
    rw [Module.Basis.tensorProduct_apply, Module.Basis.reindex_apply,
      UniversalEnvelopingAlgebra.orderedMonomialBasis_apply,
      UniversalEnvelopingAlgebra.orderedMonomialBasis_apply,
      UniversalEnvelopingAlgebra.orderedMonomialBasis_apply]
    exact Split.extensionPBWMap_basis_tmul I bQ bI qword iword
  rw [heq]
  exact e.bijective

@[simp]
theorem Split.extensionPBWEquiv_apply
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K)
    (x : UniversalEnvelopingAlgebra k V ⊗[k]
      UniversalEnvelopingAlgebra k K) :
    Split.extensionPBWEquiv I bQ bI x =
      Split.extensionPBWMap I bQ bI x :=
  rfl
theorem Split.comul_ueaLinearSection
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    (Coalgebra.comul (R := k)).comp
        (Split.ueaLinearSection I bQ bI) =
      (TensorProduct.map (Split.ueaLinearSection I bQ bI)
        (Split.ueaLinearSection I bQ bI)).comp
          (Coalgebra.comul (R := k)) := by
  apply (UniversalEnvelopingAlgebra.orderedMonomialBasis bQ).ext
  intro word
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    UniversalEnvelopingAlgebra.orderedMonomialBasis_apply,
    Split.ueaLinearSection_orderedMonomial]
  change Coalgebra.comul (R := k)
      (UniversalEnvelopingAlgebra.pbwMonomial
        (Split.extensionBasisLex I bQ bI)
        (word.1.map fun j => toLex (Sum.inl j : β ⊕ α))) = _
  rw [UniversalEnvelopingAlgebra.comul_pbwMonomial_wordSplittings,
    UniversalEnvelopingAlgebra.wordSplittings_map]
  change _ = (TensorProduct.map (Split.ueaLinearSection I bQ bI)
    (Split.ueaLinearSection I bQ bI))
      (Coalgebra.comul (R := k)
        (UniversalEnvelopingAlgebra.pbwMonomial bQ word.1))
  rw [UniversalEnvelopingAlgebra.comul_pbwMonomial_wordSplittings,
    map_list_sum]
  rw [List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hpl, hpr⟩ :=
    UniversalEnvelopingAlgebra.wordSplittings_pairwise word.2 hp
  change _ = (TensorProduct.map (Split.ueaLinearSection I bQ bI)
    (Split.ueaLinearSection I bQ bI))
      (UniversalEnvelopingAlgebra.pbwMonomial bQ p.1 ⊗ₜ[k]
        UniversalEnvelopingAlgebra.pbwMonomial bQ p.2)
  rw [TensorProduct.map_tmul]
  rw [show Split.ueaLinearSection I bQ bI
        (UniversalEnvelopingAlgebra.pbwMonomial bQ p.1) =
      Split.liftedQuotientMonomial I bQ bI ⟨p.1, hpl⟩ by
        exact Split.ueaLinearSection_orderedMonomial
          I bQ bI ⟨p.1, hpl⟩]
  rw [show Split.ueaLinearSection I bQ bI
        (UniversalEnvelopingAlgebra.pbwMonomial bQ p.2) =
      Split.liftedQuotientMonomial I bQ bI ⟨p.2, hpr⟩ by
        exact Split.ueaLinearSection_orderedMonomial
          I bQ bI ⟨p.2, hpr⟩]
  rfl

/-- The PBW complement section also preserves the counit. -/
theorem Split.counit_ueaLinearSection
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    (Coalgebra.counit (R := k)).comp
        (Split.ueaLinearSection I bQ bI) =
      Coalgebra.counit (R := k) := by
  apply (UniversalEnvelopingAlgebra.orderedMonomialBasis bQ).ext
  intro word
  rw [LinearMap.comp_apply,
    UniversalEnvelopingAlgebra.orderedMonomialBasis_apply,
    Split.ueaLinearSection_orderedMonomial]
  change Coalgebra.eps
      (UniversalEnvelopingAlgebra.pbwMonomial
        (Split.extensionBasisLex I bQ bI)
        (word.1.map fun j => toLex (Sum.inl j : β ⊕ α))) =
    Coalgebra.eps
      (UniversalEnvelopingAlgebra.pbwMonomial bQ word.1)
  induction word.1 with
  | nil => simp
  | cons j js ih =>
      rw [List.map_cons,
        UniversalEnvelopingAlgebra.pbwMonomial_cons,
        UniversalEnvelopingAlgebra.pbwMonomial_cons,
        map_mul, map_mul, Coalgebra.eps_iota, Coalgebra.eps_iota,
        zero_mul, zero_mul]

/-- The PBW complement section as a coalgebra morphism. -/
noncomputable def Split.ueaLinearSectionCoalgHom
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K) :
    UniversalEnvelopingAlgebra k V →ₗc[k]
      UniversalEnvelopingAlgebra k L where
  toLinearMap := Split.ueaLinearSection I bQ bI
  counit_comp := Split.counit_ueaLinearSection I bQ bI
  map_comp_comul := (Split.comul_ueaLinearSection I bQ bI).symm

@[simp]
theorem Split.ueaLinearSectionCoalgHom_apply
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (I : Split K V) (bQ : Basis β k V)
    (bI : Basis α k K)
    (q : UniversalEnvelopingAlgebra k V) :
    Split.ueaLinearSectionCoalgHom I bQ bI q =
      Split.ueaLinearSection I bQ bI q :=
  rfl

end
end ExtensiveAmenability
