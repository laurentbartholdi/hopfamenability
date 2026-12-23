/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Passing from finitely supported multiplicities to finite sets -/

@[expose] public section

open Finset

namespace ExtensiveAmenability

variable {Y I : Type*}

/-- A point of multiplicity n contributes to exactly the first n levels. -/
def level (n : Y →₀ ℕ) (j : ℕ) : Finset Y := n.support.filter fun y => j < n y

@[simp] theorem mem_level {n : Y →₀ ℕ} {j : ℕ} {y : Y} :
    y ∈ level n j ↔ j < n y := by
  simp only [level, mem_filter, Finsupp.mem_support_iff]
  omega

/-- Count lost levels pointwise. The comparison multiplicities can have infinite support. -/
theorem sum_level_loss (n : Y →₀ ℕ) (b : Y → ℕ) :
    ∑ j ∈ range (n.support.sup n), ((level n j).filter fun y => b y ≤ j).card =
      ∑ y ∈ n.support, (n y - b y) := by
  simp only [level, filter_filter, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_boole]
  have he : (range (n.support.sup n)).filter (fun j => j < n y ∧ b y ≤ j) =
      Ico (b y) (n y) := by
    ext j
    have h : n y ≤ n.support.sup n := le_sup hy
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, Nat.card_Ico, Nat.cast_id]

/-- Summation over levels recovers the total mass. -/
theorem sum_level_card (n : Y →₀ ℕ) :
    ∑ j ∈ range (n.support.sup n), (level n j).card = ∑ y ∈ n.support, n y := by
  simpa using sum_level_loss n (fun _ => 0)

open scoped Classical in
/-- Coarea for a finite family of maps and one exceptional set (PROOFS 4.1).
The bound uses the total loss, so separate estimates can be added with different tolerances. -/
theorem exists_level (n : Y →₀ ℕ) (hn : 0 < ∑ y ∈ n.support, n y)
    (S : Finset I) (τ : I → Y → Y) (P : Set Y) (δ : ℚ)
    (h : (((∑ i ∈ S, ∑ y ∈ n.support, (n y - n (τ i y))) +
        ∑ y ∈ n.support with y ∉ P, n y : ℕ) : ℚ) ≤ δ * ↑(∑ y ∈ n.support, n y)) :
    ∃ j, (level n j).Nonempty ∧
      (((∑ i ∈ S, ((level n j).filter fun y => τ i y ∉ level n j).card) +
        ((level n j).filter fun y => y ∉ P).card : ℕ) : ℚ) ≤ δ * (level n j).card := by
  let J := range (n.support.sup n)
  let cost (j : ℕ) := (∑ i ∈ S, ((level n j).filter fun y => τ i y ∉ level n j).card) +
    ((level n j).filter fun y => y ∉ P).card
  have hc : ∑ j ∈ J, cost j = (∑ i ∈ S, ∑ y ∈ n.support, (n y - n (τ i y))) +
      ∑ y ∈ n.support with y ∉ P, n y := by
    unfold cost J
    rw [sum_add_distrib, sum_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simpa only [mem_level, not_lt] using sum_level_loss n (fun y => n (τ i y))
    · rw [sum_filter, ← show (∑ j ∈ range (n.support.sup n),
          ((level n j).filter fun y => (if y ∉ P then 0 else n y) ≤ j).card) =
          ∑ y ∈ n.support, if y ∉ P then n y else 0 from by
            rw [sum_level_loss n (fun y => if y ∉ P then 0 else n y)]
            exact sum_congr rfl fun y _ => by split <;> simp]
      refine sum_congr rfl fun j _ => congrArg Finset.card ?_
      apply filter_congr
      intro y hy
      have := mem_level.mp hy
      split <;> simp_all
  rw [← hc, ← sum_level_card, Nat.cast_sum, Nat.cast_sum, mul_sum] at h
  by_contra! bad
  have hx : ∃ j ∈ J, (level n j).Nonempty := by
    by_contra! he
    rw [← sum_level_card, sum_eq_zero (fun j hj => card_eq_zero.mpr
      (he j hj))] at hn
    exact lt_irrefl _ hn
  obtain ⟨j, hj, hj'⟩ := hx
  apply (not_lt_of_ge h)
  apply sum_lt_sum _ ⟨j, hj, bad j hj'⟩
  intro i _
  by_cases hi : (level n i).Nonempty
  · exact (bad i hi).le
  · rw [not_nonempty_iff_eq_empty.mp hi, card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

end ExtensiveAmenability

/-! # Affine lamp amenability implies extensive amenability of the action -/

@[expose] public section

open Finset

namespace ExtensiveAmenability

noncomputable section

variable {X Y Z : Type*} [DecidableEq Z]

open scoped Classical in
/-- Push counting measure through a map. -/
def counts (Y₀ : Finset Y) (p : Y → Z) : Z →₀ ℕ :=
  ⟨Y₀.image p, fun z => (Y₀.filter fun y => p y = z).card,
    fun z => (fiber_card_ne_zero_iff_mem_image Y₀ p z).symm⟩

open scoped Classical in
theorem counts_sum (Y₀ : Finset Y) (p : Y → Z) (P : Z → Prop) [DecidablePred P] :
    ∑ z ∈ (counts Y₀ p).support with P z, counts Y₀ p z =
      (Y₀.filter fun y => P (p y)).card := by
  change ∑ z ∈ (Y₀.image p).filter P, (Y₀.filter fun y => p y = z).card = _
  rw [sum_card_fiberwise_eq_card_filter _ _ p]
  apply congrArg Finset.card
  exact filter_congr fun y hy => by simp [mem_image_of_mem p hy]

theorem counts_total (Y₀ : Finset Y) (p : Y → Z) :
    ∑ z ∈ (counts Y₀ p).support, counts Y₀ p z = Y₀.card := by
  classical
  simpa using counts_sum Y₀ p (fun _ => True)

open scoped Classical in
theorem counts_loss [DecidableEq Y] (Y₀ : Finset Y) (p : Y → Z) (f : Y → Y) (g : Z → Z)
    (hf : Function.Injective f) (hp : ∀ y, p (f y) = g (p y)) :
    ∑ z ∈ (counts Y₀ p).support, (counts Y₀ p z - counts Y₀ p (g z)) ≤
      (Y₀.image f \ Y₀).card := by
  let D := Y₀.filter fun y => f y ∉ Y₀
  calc
    _ ≤ ∑ z ∈ (counts Y₀ p).support, (D.filter fun y => p y = z).card := by
      refine sum_le_sum fun z _ => ?_
      let B := Y₀.filter fun y => p y = z
      have h : (B.filter fun y => f y ∈ Y₀).card ≤ counts Y₀ p (g z) := by
        change _ ≤ (Y₀.filter fun y => p y = g z).card
        apply card_le_card_of_injOn f _ hf.injOn
        intro y hy
        obtain ⟨h1, h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨h2, (hp y).trans (congrArg g (mem_filter.mp h1).2)⟩
      have he : D.filter (fun y => p y = z) = B.filter (fun y => f y ∉ Y₀) := by
        ext; simp [D, B, and_comm, and_assoc]
      rw [he]
      have := card_filter_add_card_filter_not (s := B) (fun y => f y ∈ Y₀)
      change B.card - _ ≤ _
      omega
    _ ≤ D.card := by rw [sum_card_fiberwise_eq_card_filter _ _ p]; exact card_filter_le _ _
    _ ≤ _ := by
      apply card_le_card_of_injOn f _ hf.injOn
      intro y hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ h1,h2⟩

open scoped Classical in
theorem zero_slice (Y₀ : Finset (X →₀ ℤ)) (x : X) (J : Finset ℤ) (δ : ℚ)
    (hδ : 0 < δ) (hJ : 1 ≤ (J.card : ℚ) * δ)
    (h : ∀ j ∈ J, (((Y₀.image fun y => Finsupp.single x j + y) \ Y₀).card : ℚ) ≤
      δ * Y₀.card) :
    ((Y₀.filter fun y => y x = 0).card : ℚ) ≤ 2 * δ * Y₀.card := by
  let p := fun y : X →₀ ℤ => y x
  let n := counts Y₀ p
  have hpos : 0 < (J.card : ℚ) := by
    by_contra! he
    have := mul_nonpos_of_nonpos_of_nonneg he hδ.le
    linarith
  have small : ∃ j ∈ J, (n j : ℚ) ≤ δ * Y₀.card := by
    apply exists_le_of_sum_le (card_pos.mp (by exact_mod_cast hpos))
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_sum]
    have hsum : ∑ j ∈ J, n j ≤ Y₀.card := by
      change ∑ j ∈ J, (Y₀.filter fun y => p y = j).card ≤ _
      rw [sum_card_fiberwise_eq_card_filter _ _ p]
      exact card_filter_le _ _
    exact (Nat.cast_le.mpr hsum).trans (le_mul_of_one_le_left (by positivity) hJ)
  obtain ⟨j,hj,hsmall⟩ := small
  have hstep : n 0 - n j ≤ ((Y₀.image fun y => Finsupp.single x j + y) \ Y₀).card := by
    by_cases hn : 0 ∈ n.support
    · have hl := counts_loss Y₀ p (fun y => Finsupp.single x j + y) (fun a => j+a)
        (fun _ _ he => add_left_cancel he) (by intro y; simp [p])
      simpa only [add_zero] using (single_le_sum (f := fun a => n a - n (j+a))
        (fun _ _ => Nat.zero_le _) hn).trans hl
    · simp [Finsupp.notMem_support_iff.mp hn]
  have hcast : (n 0 : ℚ) ≤ n j + δ * Y₀.card := by
    apply le_trans _ (add_le_add_right (h j hj) (n j : ℚ))
    exact_mod_cast (show n 0 ≤ n j + _ from by omega)
  change (n 0 : ℚ) ≤ _
  linarith

/-- Section 4.3. Test many translations at once and choose a small fiber
for each coordinate before passing to the level sets of support counts. -/
theorem AffineLampAmenable.extAmenableAction {G : Type*} [Group G] [MulAction G X]
    (h : AffineLampAmenable G X) : ExtAmenableAction G X := by
  classical
  intro S T ε hε
  let c : ℚ := S.card + 2 * (T.card : ℚ) + 1
  have hc : 0 < c := by unfold c; positivity
  let δ := ε / c
  have hd : 0 < δ := div_pos hε hc
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / δ)
  let J := (range q).image (fun j : ℕ => (j : ℤ))
  have hJ : 1 ≤ (J.card : ℚ) * δ := by
    rw [show J.card = q by
      unfold J
      rw [card_image_of_injective _ (by exact_mod_cast Int.ofNat_injective), card_range]]
    exact ((div_lt_iff₀ hd).mp hq).le
  let lamp := fun z : X × ℤ => (Finsupp.single z.1 z.2, (1 : G))
  let shift := fun g : G => ((0 : X →₀ ℤ), g)
  obtain ⟨Y₀,hY,hy⟩ := h ((S.image shift) ∪ ((T ×ˢ J).image lamp)) δ hd
  let p := fun y : X →₀ ℤ => y.support
  let n := counts Y₀ p
  let τ := fun (g : G) (B : Finset X) => B.image (g • ·)
  have hz (x : X) (hx : x ∈ T) :
      ((Y₀.filter fun y => y x = 0).card : ℚ) ≤ 2 * δ * Y₀.card := by
    apply zero_slice Y₀ x J δ hd hJ
    intro j hj
    have hh := hy (lamp (x,j)) (mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hj⟩)))
    have he : (fun y : X →₀ ℤ => y.mapDomain ((1 : G) • ·)) = id := by
      funext y
      simp only [one_smul]
      exact Finsupp.mapDomain_id
    simpa only [lamp, he, id_eq] using hh
  have hg (g : G) (hgs : g ∈ S) :
      ((∑ B ∈ n.support, (n B - n (τ g B)) : ℕ) : ℚ) ≤ δ * Y₀.card := by
    have hi : Function.Injective (fun x : X => g • x) := MulAction.injective g
    have hl := counts_loss Y₀ p (Finsupp.mapDomain (g • ·)) (τ g)
      (Finsupp.mapDomain_injective hi) (Finsupp.mapDomain_support_of_injective hi)
    apply (Nat.cast_le.mpr hl).trans
    simpa only [shift, zero_add] using hy (shift g) (mem_union_left _ (mem_image_of_mem _ hgs))
  let P : Set (Finset X) := {B | T ⊆ B}
  have ht : ((∑ B ∈ n.support with B ∉ P, n B : ℕ) : ℚ) ≤
      T.card * (2 * δ * Y₀.card) := by
    unfold n
    rw [counts_sum Y₀ p (fun B => B ∉ P)]
    let Z := fun x => Y₀.filter fun y => y x = 0
    have he : (Y₀.filter fun y => p y ∉ P) ⊆ T.biUnion Z := by
      intro y hy
      obtain ⟨hy,hbad⟩ := mem_filter.mp hy
      change ¬ T ⊆ y.support at hbad
      obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hbad
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,Finsupp.notMem_support_iff.mp hx'⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (fun x => ((Z x).card : ℚ)) _ hz
  have hn : ∑ B ∈ n.support, n B = Y₀.card := counts_total Y₀ p
  have hpos : 0 < ∑ B ∈ n.support, n B := hn.symm ▸ card_pos.mpr hY
  obtain ⟨j, hj, hb⟩ := exists_level n hpos S τ P ε (by
    rw [hn, Nat.cast_add, Nat.cast_sum]
    have hh := sum_le_card_nsmul S
      (fun g => ((∑ B ∈ n.support, (n B - n (τ g B)) : ℕ) : ℚ)) _ hg
    rw [nsmul_eq_mul] at hh
    refine le_trans ?_ (le_trans (add_le_add hh ht) ?_)
    · apply le_of_eq
      congr 5
    have he : δ * c = ε := div_mul_cancel₀ ε hc.ne'
    rw [← he]
    unfold c
    nlinarith [show 0 ≤ δ * Y₀.card by positivity])
  simp only [mem_level, not_lt] at hb
  let C := level n j
  refine ⟨C, hj, ?_, ?_⟩
  · intro g hgs
    apply le_trans _ hb
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (single_le_sum (f := fun g => (C.filter fun B => n (τ g B) ≤ j).card)
      (fun _ _ => Nat.zero_le _) hgs)
    apply le_trans _ (card_image_le (f := τ g))
    apply card_le_card
    intro B hB
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,by simpa only [C, mem_level, not_lt] using ho⟩)
  · apply le_trans _ hb
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_add_left _ _)
    apply card_le_card
    intro B hB
    simp only [mem_filter] at hB ⊢
    exact hB

end

end ExtensiveAmenability
