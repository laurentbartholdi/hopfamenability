/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.UpperGrowth
public import ExtensiveAmenability.WeightedAction

/-! # Weighted supports of finite matrices -/

@[expose] public section

namespace ExtensiveAmenability.Finitary
noncomputable section

open Local MatrixLie Words UniversalEnvelopingAlgebra HopfAmenability

abbrev Cell := Idx × Idx × ℤ × ℤ

def weight (x : Cell) : ℕ := 1 + x.2.2.1.natAbs + x.2.2.2.natAbs
def box (n : ℕ) : Finset Cell :=
  Finset.univ ×ˢ Finset.univ ×ˢ offsets n ×ˢ offsets n

theorem weight_pos (x : Cell) : 0 < weight x := by unfold weight; omega

theorem in_box {x : Cell} {n : ℕ} (h : weight x ≤ n) : x ∈ box n := by
  simp only [box, Finset.mem_product, Finset.mem_univ, mem_offsets, true_and]
  unfold weight at h
  omega

theorem weight_finite (n : ℕ) : Finite (WeightSublevel weight n) :=
  Finite.of_injective (fun x => (⟨x.val, in_box x.property⟩ : ↥(box n)))
    (fun _ _ h => Subtype.ext (congrArg (fun t : ↥(box n) => t.val) h))

theorem weight_count : IsSubexponentialSequence (fun n => Nat.card (WeightSublevel weight n)) := by
  intro q hq
  obtain ⟨C,hC⟩ := quadratic q hq
  have hpos : 0 < C := by
    have := hC 0
    norm_num at this
    linarith
  refine ⟨100*C, by positivity,fun n => ?_⟩
  let f : WeightSublevel weight n → ↥(box n) := fun x => ⟨x.val,in_box x.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun t : ↥(box n) => t.val) h)
  have hc : (offsets n).card = 2*n+1 := by rw [offsets, Int.card_Icc]; omega
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥(box n)), Fintype.card_coe] at h
  simp only [box, Finset.card_product, Finset.card_univ, Idx, Fintype.card_fin, hc] at h
  have hn : Nat.card (WeightSublevel weight n) ≤ 100*(n+1)^2 := by nlinarith
  apply (Nat.cast_le (α := ℚ)).mpr hn |>.trans
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (by norm_num)

variable {k : Type*} [Field k] {w : Word}
local notation "X" => Mat (Op k)
local notation "B" => Mat (ringOf k w)

def cell (k : Type*) [Field k] (x : Cell) : Mat (Op k) :=
  Matrix.single x.1 x.2.1 (Finsupp.linearCombination k
    (fun j => if j = x.2.2.2 then vec k x.2.2.1 else 0))

def read (x : Cell) : X →ₗ[k] k where
  toFun a := entry (a x.1 x.2.1) x.2.2.1 x.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_cell (x y : Cell) :
    read x (cell k y) = if x = y then 1 else 0 := by
  obtain ⟨p,q,i,j⟩ := x
  obtain ⟨u,v,l,m⟩ := y
  change entry (Matrix.single u v _ p q) i j = _
  simp only [Matrix.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all [entry, vec]; grind

theorem read_ext {a b : X} (h : ∀ x, read x a = read x b) : a = b :=
  Matrix.ext fun i j => entry_ext fun u v => h (i,j,u,v)

theorem decompose {a : X} {n : ℕ} (ha : ∀ x, n < weight x → read x a = 0) :
    a = ∑ x ∈ (box n).filter (fun x => weight x ≤ n), read x a • cell k x := by
  apply read_ext
  intro y
  rw [map_sum]
  by_cases hy : weight y ≤ n
  · rw [Finset.sum_eq_single_of_mem y (Finset.mem_filter.mpr ⟨in_box hy,hy⟩)]
    · simp [read_cell]
    · intro x _ hx
      simp [read_cell, Ne.symm hx]
  · rw [ha y (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have he : y ≠ x := by rintro rfl; exact hy (Finset.mem_filter.mp hx).2
    simp [read_cell, he]

def embed (k : Type*) [Field k] (w : Word) : Mat (ringOf k w) →ₐ[k] Mat (Op k) :=
  (ringOf k w).val.mapMatrix

theorem nonzero_mul {a b : X} {p q : Idx} {i j : ℤ}
    (h : read (p, q, i, j) (a * b) ≠ 0) :
    ∃ t : Idx, ∃ l : ℤ, read (p,t,i,l) a ≠ 0 ∧ read (t,q,l,j) b ≠ 0 := by
  change entry ((a*b) p q) i j ≠ 0 at h
  rw [Matrix.mul_apply, entry_sum] at h
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [entry_mul] at ht
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ⟨t,l, (mul_ne_zero_iff.mp hl)⟩

theorem comm_bound {a : B} {r : ℕ} (ha : LocalMat w r a) (x y : Cell)
    (hy : weight x + r < weight y) :
    read y (embed k w a * cell k x - cell k x * embed k w a) = 0 := by
  obtain ⟨p,q,i,j⟩ := y
  rw [map_sub, sub_eq_zero]
  suffices read (p,q,i,j) (embed k w a * cell k x) = 0 ∧
      read (p,q,i,j) (cell k x * embed k w a) = 0 from this.1.trans this.2.symm
  constructor
  · by_contra hn
    obtain ⟨t,l,h1,h2⟩ := nonzero_mul hn
    have he : (t,q,l,j) = x := by by_contra e; simp [read_cell,e] at h2
    subst x
    simp only [weight] at hy
    exact h1 ((ha p t).band i l (by omega))
  · by_contra hn
    obtain ⟨t,l,h1,h2⟩ := nonzero_mul hn
    have he : (p,t,i,l) = x := by by_contra e; simp [read_cell,e] at h1
    subst x
    simp only [weight] at hy
    exact h2 ((ha t q).band l j (by omega))

end
end ExtensiveAmenability.Finitary
