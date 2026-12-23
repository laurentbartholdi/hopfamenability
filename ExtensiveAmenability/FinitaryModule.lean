/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.FinitaryEntries

/-! # The extensively amenable Lie module of finitary matrices -/

@[expose] public section

namespace ExtensiveAmenability.Finitary
noncomputable section

open Local MatrixLie Words
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k : Type*) [Field k] (w : Word)
local notation "X" => Mat (Op k)
local notation "B" => Mat (ringOf k w)

scoped instance matAction : LieRingModule B X :=
  LieRingModule.compLieHom X (embed k w).toLieHom

scoped instance matModule : LieModule k B X :=
  LieModule.compLieHom X (embed k w).toLieHom

theorem bracket (a : B) (m : X) :
    ⁅a,m⁆ = embed k w a * m - m * embed k w a := rfl

theorem finite_span {m : X} (n : ℕ) (h : ∀ x, n < weight x → read x m = 0) :
    m ∈ Submodule.span k (Set.range (cell k)) := by
  rw [decompose h]
  apply Submodule.sum_mem
  exact fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)

def space : LieSubmodule k B X where
  toSubmodule := Submodule.span k (Set.range (cell k))
  lie_mem := by
    intro a m hm
    change m ∈ Submodule.span k (Set.range (cell k)) at hm
    change ⁅a,m⁆ ∈ Submodule.span k (Set.range (cell k))
    induction hm using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h g => rw [lie_add]; exact Submodule.add_mem _ h g
    | smul c _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h
    | mem m hm =>
      obtain ⟨x,rfl⟩ := hm
      obtain ⟨r,hr⟩ := radius a
      exact finite_span k (weight x+r) (comm_bound hr x)

local notation "M" => space k w

def unitVec (x : Cell) : M := ⟨_,Submodule.subset_span ⟨x,rfl⟩⟩

theorem pull_span {m : M} {s : Set Cell} (h : m.val ∈ Submodule.span k (cell k '' s)) :
    m ∈ Submodule.span k (unitVec k w '' s) := by
  let f := (space k w).toSubmodule.subtype
  have hm : m.val ∈ (Submodule.span k (unitVec k w '' s)).map f := by
    rw [Submodule.map_span, Set.image_image]
    exact h
  obtain ⟨y,hy,he⟩ := hm
  exact (show y = m from Subtype.ext he) ▸ hy

theorem units_span : Submodule.span k (Set.range (unitVec k w)) = ⊤ := by
  apply top_unique
  intro m _
  rw [← Set.image_univ]
  apply pull_span
  rw [Set.image_univ]
  exact m.property

theorem unit_shift (a : B) :
    ∃ r, ∀ x, ⁅a,unitVec k w x⁆ ∈ Weighted.letters k (unitVec k w) weight (weight x + r) := by
  obtain ⟨r,hr⟩ := radius a
  refine ⟨r,fun x => ?_⟩
  apply pull_span
  change embed k w a * cell k x - cell k x * embed k w a ∈ _
  rw [decompose (comm_bound hr x)]
  apply Submodule.sum_mem
  intro y hy
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,(Finset.mem_filter.mp hy).2,rfl⟩)

theorem extensive : LieExtAmenable k B M :=
  Weighted.extensive k (unitVec k w) weight (units_span k w)
    weight_pos weight_finite weight_count (unit_shift k w)

end
end ExtensiveAmenability.Finitary
