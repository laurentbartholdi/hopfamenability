/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

module

public import ExtensiveAmenability.Defs
public import Mathlib.Order.Interval.Finset.Nat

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
