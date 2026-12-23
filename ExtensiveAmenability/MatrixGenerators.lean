/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.MatrixLie
public import ExtensiveAmenability.LocalSimplicity
public import Amenability.TensorProductMap

/-! # Finite generators for projective elementary Lie algebras -/

@[expose] public section

namespace ExtensiveAmenability.MatrixLie
noncomputable section

open Words Local LieSubalgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k R : Type*) [Field k] [Ring R] [Algebra k R]

def roots (S : Set R) : Set (G k R) :=
  ⋃ i : Idx, ⋃ j : Idx, ⋃ h : i ≠ j, (root k h '' S)

def genSpace (S : Set R) := Submodule.span k (roots k R S)

variable {R} {S : Set R} {i j : Idx}

theorem finite_genSpace (hs : S.Finite) : FiniteDimensional k (genSpace k R S) := by
  apply FiniteDimensional.span_of_finite
  exact Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun h => hs.image (root k h)

theorem gen_mem (h : i ≠ j) {x : R} (hx : x ∈ S) : root k h x ∈ genSpace k R S :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
    ⟨j,Set.mem_iUnion.mpr ⟨h,x,hx,rfl⟩⟩⟩)

theorem generates (hone : (1 : R) ∈ S) (ht : Algebra.adjoin k S = ⊤) :
    lieSpan k (G k R) (genSpace k R S : Set (G k R)) = ⊤ := by
  apply roots_generate
  intro i j hij a
  have ha : a ∈ Algebra.adjoin k S := by rw [ht]; trivial
  induction ha using Algebra.adjoin_induction generalizing i j with
  | mem a ha => exact subset_lieSpan (gen_mem k hij ha)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact SMulMemClass.smul_mem c (subset_lieSpan (gen_mem k hij hone))
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem (ha i j hij) (hb i j hij)
  | mul a b _ _ ha hb =>
    obtain ⟨l,li,lj,_,_⟩ := fresh i j i j
    rw [← root_chain k li.symm lj hij]
    exact LieSubalgebra.lie_mem _ (ha i l li.symm) (hb l j lj)

theorem mul_ball {x y : R} {n : ℕ} (hx : x ∈ S)
    (hy : ∀ i j (h : i ≠ j), root k h y ∈ lieBall k (genSpace k R S) n)
    (hij : i ≠ j) : root k hij (x*y) ∈ lieBall k (genSpace k R S) (n+1) := by
  obtain ⟨l,li,lj,_,_⟩ := fresh i j i j
  rw [← root_chain k li.symm lj hij, lieBall]
  exact Submodule.mem_sup_right (Submodule.mem_map₂ _ _ _ (gen_mem k li.symm hx) (hy l j lj))

variable (w : Word)
local notation "A" => ringOf k w

def letters : Set A := Subtype.val ⁻¹' generators k w

theorem letters_finite : (letters k w).Finite := by
  apply Set.Finite.preimage Subtype.val_injective.injOn
  simp [generators]

theorem letters_top : Algebra.adjoin k (letters k w) = ⊤ := by
  have he : (ringOf k w).val '' letters k w = generators k w := by
    ext a
    exact ⟨fun ⟨x,hx,eq⟩ => eq ▸ (show x.val ∈ generators k w from hx),
      fun ha => ⟨⟨a,Algebra.subset_adjoin ha⟩,ha,rfl⟩⟩
  have hmap : (Algebra.adjoin k (letters k w)).map (ringOf k w).val = ringOf k w := by
    rw [AlgHom.map_adjoin, he]; rfl
  apply top_unique
  intro a _
  obtain ⟨b,hb,he'⟩ := (show a.val ∈ (Algebra.adjoin k (letters k w)).map (ringOf k w).val
    by rw [hmap]; exact a.property)
  exact (show b = a from Subtype.ext he') ▸ hb

abbrev model := G k A

def F := genSpace k A (letters k w)

theorem finite_F : FiniteDimensional k (F k w) := finite_genSpace k (letters_finite k w)

theorem generates_F : lieSpan k (model k w) (F k w : Set (model k w)) = ⊤ :=
  generates k (by change (1 : Op k) ∈ generators k w; simp [generators]) (letters_top k w)

theorem model_simple (hw : Toeplitz w) (hn : Aperiodic w) :
    LieAlgebra.IsSimple k (model k w) := isSimple (ring_full hw hn)

end
end ExtensiveAmenability.MatrixLie
