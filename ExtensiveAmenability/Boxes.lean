/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.PermutationModules
public import Mathlib.Data.Finsupp.Interval

/-! # Finite boxes for the permutation module -/

@[expose] public section

open Finset

namespace ExtensiveAmenability.PolynomialAction

noncomputable section

section

variable {X G : Type*} [DecidableEq X] [Group G] [MulAction G X]

local notation "N" => (X →₀ ℕ)

def mask (B : Finset X) (q : ℕ) : N := Finsupp.indicator B fun _ _ => q

theorem mask_apply (B : Finset X) (q : ℕ) (x : X) :
    mask B q x = if x ∈ B then q else 0 := by
  by_cases hx : x ∈ B
  · rw [ite_eq_left hx, mask, Finsupp.indicator_of_mem hx]
  · rw [ite_eq_right hx, mask, Finsupp.indicator_of_notMem hx]

omit [DecidableEq X] in
theorem mask_support (B : Finset X) {q : ℕ} (hq : 0 < q) : (mask B q).support = B := by
  classical
  ext x
  simp [Finsupp.mem_support_iff, mask_apply, hq.ne']

def box (q : ℕ) (B : Finset X) : Finset N := Icc (mask B 1) (mask B q)

theorem mem_box {q : ℕ} {B : Finset X} {y : N} :
    y ∈ box q B ↔ y.support = B ∧ ∀ x, y x ≤ q := by
  rw [box, mem_Icc]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · ext x
      have h1 := hl x
      have h2 := hu x
      rw [mask_apply] at h1 h2
      rw [Finsupp.mem_support_iff]
      by_cases hx : x ∈ B <;> simp [hx] at h1 h2 ⊢ <;> omega
    · intro x
      exact (hu x).trans (by rw [mask_apply]; split <;> omega)
  · rintro ⟨rfl, h⟩
    constructor <;> intro x <;> rw [mask_apply] <;>
      simp only [Finsupp.mem_support_iff] <;> specialize h x <;> split <;> omega

theorem card_box {q : ℕ} (hq : 0 < q) (B : Finset X) : (box q B).card = q ^ B.card := by
  rw [box, Finsupp.card_Icc, mask_support B (by decide), mask_support B hq, union_idempotent]
  rw [← prod_const]
  apply prod_congr rfl
  intro x hx
  simp [mask_apply, hx, Nat.card_Icc]

theorem face {q : ℕ} (hq : 0 < q) {B : Finset X} {x : X} (hx : x ∈ B) :
    ((box q B).filter fun y => y x = q).card * q ≤ q ^ B.card := by
  have h : ((box q B).filter fun y => y x = q).card ≤ (box q (B.erase x)).card := by
    apply card_le_card_of_injOn (fun y => y.erase x)
    · intro y hy
      obtain ⟨hs,hu⟩ := mem_box.mp (mem_filter.mp hy).1
      apply mem_box.mpr
      refine ⟨by rw [Finsupp.support_erase, hs], fun i => ?_⟩
      by_cases hi : i = x
      · simp [hi]
      · simpa [Finsupp.erase_ne hi] using hu i
    · intro y hy z hz he
      ext i
      by_cases hi : i = x
      · rw [hi, (mem_filter.mp hy).2, (mem_filter.mp hz).2]
      · simpa [Finsupp.erase_ne hi] using DFunLike.congr_fun he i
  apply (Nat.mul_le_mul_right q h).trans
  rw [card_box hq, ← pow_succ, card_erase_add_one hx]

/-- Label copies so all boxes have equal total weight, regardless of dimension. -/
def block (q m : ℕ) (B : Finset X) := box q B ×ˢ range (q ^ (m - B.card))

theorem card_block {q m : ℕ} (hq : 0 < q) {B : Finset X} (hb : B.card ≤ m) :
    (block q m B).card = q ^ m := by
  rw [block, card_product, card_range, card_box hq, ← pow_add, Nat.add_sub_of_le hb]

def family (q m : ℕ) (C : Finset (Finset X)) := C.biUnion (block q m)

theorem card_family {q m : ℕ} (hq : 0 < q) (C : Finset (Finset X))
    (hm : ∀ B ∈ C, B.card ≤ m) :
    (family q m C).card = C.card * q ^ m := by
  unfold family
  rw [card_biUnion, ← sum_const_nat (m := q ^ m)]
  · exact fun B hB => card_block hq (hm B hB)
  · intro B hB D hD hne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact hne ((mem_box.mp (mem_product.mp hy).1).1.symm.trans
      (mem_box.mp (mem_product.mp hz).1).1)

def liftMap (f : N → N) (y : N × ℕ) : N × ℕ := (f y.1, y.2)

omit [DecidableEq X] in
theorem liftMap_inj {f : N → N} (h : Function.Injective f) :
    Function.Injective (liftMap f) := by
  intro a b he
  exact Prod.ext (h (congrArg Prod.fst he))
    (show (liftMap f a).2 = (liftMap f b).2 from congrArg Prod.snd he)

theorem group_boundary {q m : ℕ} (hq : 0 < q) (C : Finset (Finset X))
    (hm : ∀ B ∈ C, B.card ≤ m) (g : G) :
    (((family q m C).image (liftMap (Finsupp.mapDomain (g • ·)))) \ family q m C).card ≤
      ((C.image fun B => B.image (g • ·)) \ C).card * q ^ m := by
  let f := fun x : X => g • x
  have hi : Function.Injective f := MulAction.injective g
  let D := (C.image fun B => B.image f) \ C
  have hD (B) (hB : B ∈ D) : B.card ≤ m := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (mem_sdiff.mp hB).1
    exact card_image_le.trans (hm A hA)
  apply le_trans _ (card_family hq D hD).le
  apply card_le_card
  intro z hz
  obtain ⟨hi',ho⟩ := mem_sdiff.mp hz
  obtain ⟨⟨y,i⟩,hy,rfl⟩ := mem_image.mp hi'
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hy
  obtain ⟨h1,h2⟩ := mem_product.mp hb
  obtain ⟨hs,hu⟩ := mem_box.mp h1
  have hn : liftMap (Finsupp.mapDomain f) (y,i) ∈ block q m (B.image f) := by
    apply mem_product.mpr
    refine ⟨mem_box.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (Finsupp.mapDomain_support_of_injective hi y).trans (congrArg (image f) hs)
    · intro x
      obtain ⟨a,rfl⟩ := (MulAction.toPerm g : Equiv.Perm X).surjective x
      change Finsupp.mapDomain f y (f a) ≤ q
      rw [Finsupp.mapDomain_apply_of_injective hi]
      exact hu a
    · rw [card_image_of_injective B hi]
      exact h2
  exact mem_biUnion.mpr ⟨_, mem_sdiff.mpr ⟨mem_image_of_mem _ hB,
    fun h => ho (mem_biUnion.mpr ⟨_,h,hn⟩)⟩,hn⟩

def step (x : X) (y : N) := Finsupp.single x 1 + y

omit [DecidableEq X] in
theorem step_inj (x : X) : Function.Injective (step x) :=
  fun _ _ h => add_left_cancel h

theorem step_mem {x : X} {q : ℕ} {B : Finset X} {y : N} (hx : x ∈ B)
    (hy : y ∈ box q B) (hlt : y x ≠ q) : step x y ∈ box q B := by
  obtain ⟨hs,hu⟩ := mem_box.mp hy
  apply mem_box.mpr
  constructor
  · ext i
    by_cases hi : i = x
    · simp [hi, hx, Finsupp.mem_support_iff, step]
    · rw [← hs]
      simp [Finsupp.mem_support_iff, step, Finsupp.single_eq_of_ne hi]
  · intro i
    by_cases hi : i = x
    · have := hu x
      simp [step,hi]
      omega
    · simpa [step, Finsupp.single_eq_of_ne hi] using hu i

theorem shift_boundary {q m : ℕ} (hq : 0 < q) (C : Finset (Finset X))
    (hm : ∀ B ∈ C, B.card ≤ m) {T : Finset X} {x : X} (hx : x ∈ T) :
    (((family q m C).image (liftMap (step x))) \ family q m C).card * q ≤
      C.card * q ^ m + (C.filter fun B => ¬ T ⊆ B).card * q ^ m * q := by
  let D := C.filter fun B => ¬ T ⊆ B
  let H := fun B : Finset X =>
    ((box q B).filter fun y => y x = q) ×ˢ range (q ^ (m - B.card))
  let E := C.filter fun B => T ⊆ B
  have he : (E.biUnion H).card * q ≤ C.card * q ^ m := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply le_trans _ (Nat.mul_le_mul_right (q^m) (card_filter_le C (fun B => T ⊆ B)))
    rw [← sum_const_nat (m := q^m) (f := fun B => q^m) (s := E) (by simp)]
    refine sum_le_sum fun B hB => ?_
    obtain ⟨hb,ht⟩ := mem_filter.mp hB
    unfold H
    rw [card_product, card_range, mul_right_comm]
    apply (Nat.mul_le_mul_right _ (face hq (ht hx))).trans
    rw [← pow_add, Nat.add_sub_of_le (hm B hb)]
  have hsub : ((family q m C).image (liftMap (step x))) \ family q m C ⊆
      (E.biUnion H ∪ family q m D).image (liftMap (step x)) := by
    intro z hz
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hz
    obtain ⟨⟨y,i⟩,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hy
    apply mem_image_of_mem
    by_cases ht : T ⊆ B
    · obtain ⟨h1,h2⟩ := mem_product.mp hb
      have heq : y x = q := by
        by_contra hn
        exact ho (mem_biUnion.mpr ⟨B,hB,mem_product.mpr ⟨step_mem (ht hx) h1 hn,h2⟩⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,ht⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨h1,heq⟩,h2⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,ht⟩,hb⟩)
  apply (Nat.mul_le_mul_right q (((card_le_card hsub).trans card_image_le).trans
    (card_union_le _ _))).trans
  rw [add_mul, card_family hq D (fun B h => hm B (mem_filter.mp h).1)]
  exact Nat.add_le_add_right he _

def move : X ⊕ G → N → N
  | .inl x => step x
  | .inr g => Finsupp.mapDomain (g • ·)

omit [DecidableEq X] in
theorem move_inj (i : X ⊕ G) : Function.Injective (move i) := by
  cases i with
  | inl x => exact step_inj x
  | inr g => exact Finsupp.mapDomain_injective (MulAction.injective g)

end

variable {X G : Type*} [Group G] [MulAction G X]
local notation "N" => (X →₀ ℕ)

open scoped Classical in
theorem exists_boxes (h : ExtAmenableAction G X) (I : Finset (X ⊕ G))
    (δ : ℚ) (hd : 0 < δ) :
    ∃ Y : Finset (N × ℕ), Y.Nonempty ∧ ∀ i ∈ I,
      (((Y.image (liftMap (move i))) \ Y).card : ℚ) ≤ 2 * δ * Y.card := by
  obtain ⟨C,hC,hg,ht⟩ := h I.toRight I.toLeft δ hd
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / δ)
  have hp : 0 < (q : ℚ) := (by positivity : (0 : ℚ) < 1 / δ).trans hq
  have hq' : 0 < q := by exact_mod_cast hp
  let m := C.sup Finset.card
  have hm (B) (hB : B ∈ C) : B.card ≤ m := le_sup hB
  let Y := family q m C
  have he : Y.card = C.card * q^m := card_family hq' C hm
  have hy : Y.Nonempty := card_pos.mp (by
    rw [he]
    exact Nat.mul_pos (card_pos.mpr hC) (pow_pos hq' _))
  refine ⟨Y, hy, ?_⟩
  intro i hi
  rw [he, Nat.cast_mul, Nat.cast_pow]
  cases i with
  | inl x =>
    have hs := shift_boundary hq' C hm (mem_toLeft.mpr hi)
    apply le_of_mul_le_mul_right _ hp
    apply le_trans (b := ((C.card * q ^ m +
      (C.filter fun B => ¬ I.toLeft ⊆ B).card * q ^ m * q : ℕ) : ℚ))
    · exact_mod_cast hs
    push_cast
    have h1 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hq).le
      (show (0 : ℚ) ≤ C.card * (q : ℚ)^m by positivity)
    have h2 := mul_le_mul_of_nonneg_right ht (show (0 : ℚ) ≤ (q : ℚ)^m * q by positivity)
    linarith
  | inr g =>
    apply (Nat.cast_le.mpr (group_boundary hq' C hm g)).trans
    rw [Nat.cast_mul, Nat.cast_pow]
    have h1 := mul_le_mul_of_nonneg_right (hg g (mem_toRight.mpr hi))
      (show (0 : ℚ) ≤ (q : ℚ)^m by positivity)
    linarith [show 0 ≤ δ * C.card * (q : ℚ)^m by positivity]

open scoped Classical in
theorem monomial_sets (h : ExtAmenableAction G X) (I : Finset (X ⊕ G))
    (ε : ℚ) (he : 0 < ε) :
    ∃ L D : Finset N, L.Nonempty ∧ L ⊆ D ∧ (D.card : ℚ) < (1+ε) * L.card ∧
      ∀ i ∈ I, ∀ y ∈ L, move i y ∈ D := by
  let δ := ε / (2 * (I.card + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hy,hY⟩ := exists_boxes h I δ hd
  let n := counts Y Prod.fst
  have hn : ∑ y ∈ n.support, n y = Y.card := counts_total Y Prod.fst
  have hp : 0 < ∑ y ∈ n.support, n y := by rw [hn]; exact card_pos.mpr hy
  let loss (i : X ⊕ G) := ∑ y ∈ n.support, (n y - n (move i y))
  have hl (i) (hi : i ∈ I) : (loss i : ℚ) ≤ 2 * δ * Y.card :=
    (Nat.cast_le.mpr (counts_loss Y Prod.fst (liftMap (move i)) (move i)
      (liftMap_inj (move_inj i)) (fun _ => rfl))).trans (hY i hi)
  let η := (I.card : ℚ) * (2 * δ)
  obtain ⟨j,hj,hb⟩ := exists_level n hp I move Set.univ η (by
    rw [hn]
    have hs := sum_le_card_nsmul I (fun i => (loss i : ℚ)) _ hl
    simpa [loss,η,nsmul_eq_mul,mul_assoc] using hs)
  let L := level n j
  let bad := fun i : X ⊕ G => L.filter fun y => n (move i y) ≤ j
  have hc : ((∑ i ∈ I, (bad i).card : ℕ) : ℚ) ≤ η * L.card := by
    simpa [bad,L,not_lt] using hb
  let U := I.biUnion fun i => (bad i).image (move i)
  refine ⟨L,L ∪ U,hj,subset_union_left,?_,?_⟩
  · have hu : U.card ≤ ∑ i ∈ I, (bad i).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    have heta : η < ε := by
      have heq : δ * (2 * (I.card + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      unfold η
      linarith
    have hlt := mul_lt_mul_of_pos_right heta (show (0 : ℚ) < L.card by
      exact_mod_cast card_pos.mpr hj)
    have hu' := (Nat.cast_le (α := ℚ)).mpr (card_union_le L U)
    rw [Nat.cast_add] at hu'
    linarith [(Nat.cast_le (α := ℚ)).mpr hu]
  · intro i hi y hy
    by_cases h : move i y ∈ L
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _
        (mem_filter.mpr ⟨hy, by simpa [L] using h⟩)⟩)

end

end ExtensiveAmenability.PolynomialAction
