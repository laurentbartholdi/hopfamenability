/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.OrbitLeading
public import Amenability.WeightedPBWGrowth
public import ExtensiveAmenability.GeneratorTest

/-! # Weighted growth of symmetric algebras -/

@[expose] public section

namespace ExtensiveAmenability.Weighted
noncomputable section

open UniversalEnvelopingAlgebra Module HopfAmenability

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
variable (k) (v : ι → M) (d : ι → ℕ)
local notation "S" => SymmetricAlgebra k M

def prod (l : List ι) : S := Orbit.word k (l.map v)

def layer (n : ℕ) : Submodule k S :=
  Submodule.span k {s | ∃ l, pbwListWeight d l ≤ n ∧ prod k v l = s}

theorem mono : Monotone (layer k v d) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,hl.trans h,rfl⟩

theorem one : (1 : S) ∈ layer k v d 0 :=
  Submodule.subset_span ⟨[],by simp [pbwListWeight],rfl⟩

theorem gen (i : ι) : SymmetricAlgebra.ι k M (v i) ∈ layer k v d (d i) :=
  Submodule.subset_span ⟨[i],by simp [pbwListWeight],by simp [prod]⟩

theorem prod_mem (l : List ι) : prod k v l ∈ layer k v d (pbwListWeight d l) :=
  Submodule.subset_span ⟨l,le_rfl,rfl⟩

theorem mul {m n : ℕ} {x y : S} (hx : x ∈ layer k v d m) (hy : y ∈ layer k v d n) :
    x*y ∈ layer k v d (m+n) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | mem x h =>
    obtain ⟨l,hl,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
    | mem y h =>
      obtain ⟨t,ht,rfl⟩ := h
      apply Submodule.subset_span
      refine ⟨l ++ t,?_,by simp [prod,Orbit.word]⟩
      simpa [pbwListWeight] using Nat.add_le_add hl ht

variable [LinearOrder ι]

def eval (n : ℕ) (l : BoundedWeightPBWWord d n) := prod k v l.val.val

theorem span_ordered (n : ℕ) :
    layer k v d n = Submodule.span k (Set.range (eval k v d n)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    have hp := List.mergeSort_perm l (· ≤ ·)
    have he : pbwListWeight d (l.mergeSort (· ≤ ·)) = pbwListWeight d l :=
      (hp.map d).sum_eq
    apply Submodule.subset_span
    refine ⟨⟨⟨l.mergeSort (· ≤ ·),?_⟩,he.le.trans hl⟩,?_⟩
    · exact List.pairwise_mergeSort' _ _
    · exact ((hp.map v).map (SymmetricAlgebra.ι k M)).prod_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact Submodule.subset_span ⟨l.val.val,l.property,rfl⟩

variable (hp : ∀ i, 0 < d i) (hf : ∀ n, Finite (WeightSublevel d n))

include hp hf in
theorem finite (n : ℕ) : FiniteDimensional k (layer k v d n) := by
  let := hf n
  let := Fintype.ofFinite (WeightSublevel d n)
  let := fintypeBoundedWeightPBWWord d hp n
  rw [span_ordered]
  exact FiniteDimensional.span_of_finite k (Set.finite_range _)

include hp hf in
theorem growth [Nonempty ι]
    (hc : IsSubexponentialSequence (fun n => Nat.card (WeightSublevel d n))) :
    IsSubexponentialSequence (fun n => finrank k (layer k v d n)) := by
  intro q hq
  obtain ⟨C,hC,h⟩ := boundedWeightPBWWord_subexponential d hp hf hc q hq
  refine ⟨C,hC,fun n => ?_⟩
  let := hf n
  let := Fintype.ofFinite (WeightSublevel d n)
  let := fintypeBoundedWeightPBWWord d hp n
  apply le_trans _ (h n)
  dsimp only
  rw [Nat.card_eq_fintype_card, Nat.cast_le, span_ordered]
  exact finrank_range_le_card _

end
end ExtensiveAmenability.Weighted
