/-
Copyright (c) 2026 Laurent Bartholdi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laurent Bartholdi, based on code by ChatGPT 5.6 Sol
-/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite coarea for maxima of finitely many affine score lines -/

open scoped BigOperators

namespace FiniteAffineCoarea

noncomputable section

def score (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 - t * p.2

def crossing (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) / (p.2 - q.2)

/-- Endpoints and all crossings in the unit interval. -/
def breakpoints (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact ({0, 1} ∪ ((P.product P).filter (fun pq => pq.1.2 ≠ pq.2.2)).image
    (fun pq => crossing pq.1 pq.2)).filter (fun t => 0 ≤ t ∧ t ≤ 1)

@[simp] theorem zero_mem_breakpoints (P : Finset (ℝ × ℝ)) : 0 ∈ breakpoints P := by
  classical
  simp [breakpoints]

@[simp] theorem one_mem_breakpoints (P : Finset (ℝ × ℝ)) : 1 ∈ breakpoints P := by
  classical
  simp [breakpoints]

theorem mem_breakpoints_bounds (P : Finset (ℝ × ℝ)) {t : ℝ} (ht : t ∈ breakpoints P) :
    0 ≤ t ∧ t ≤ 1 := by
  classical
  exact (Finset.mem_filter.mp ht).2

theorem crossing_mem_breakpoints (P : Finset (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p.2 ≠ q.2)
    (h0 : 0 ≤ crossing p q) (h1 : crossing p q ≤ 1) : crossing p q ∈ breakpoints P := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ?_), h0, h1⟩
  exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩, rfl⟩

/-- A maximizing line at an interior point maximizes at both chamber
endpoints. Otherwise it crosses a competitor inside the chamber. -/
theorem maximizes_endpoints (P : Finset (ℝ × ℝ)) {u v m : ℝ} (hum : u < m) (hmv : m < v)
    (hnocross : ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 → ¬ (u < crossing p q ∧ crossing p q < v))
    {p : ℝ × ℝ} (hp : p ∈ P) (hmax : ∀ q ∈ P, score q m ≤ score p m) :
    (∀ q ∈ P, score q u ≤ score p u) ∧ (∀ q ∈ P, score q v ≤ score p v) := by
  constructor
  · intro q hq
    by_contra h
    have hs : score p u < score q u := lt_of_not_ge h
    have hm := hmax q hq
    have hd : 0 < q.2 - p.2 := by unfold score at hs hm; nlinarith
    have heq : crossing q p * (q.2 - p.2) = q.1 - p.1 :=
      div_mul_cancel₀ _ hd.ne'
    have hc0 : u < crossing q p := by unfold score at hs; nlinarith
    have hc1 : crossing q p ≤ m := by unfold score at hm; nlinarith
    exact hnocross q hq p hp (sub_ne_zero.mp hd.ne') ⟨hc0, hc1.trans_lt hmv⟩
  · intro q hq
    by_contra h
    have hs : score p v < score q v := lt_of_not_ge h
    have hm := hmax q hq
    have hd : 0 < p.2 - q.2 := by unfold score at hs hm; nlinarith
    have heq : crossing p q * (p.2 - q.2) = p.1 - q.1 :=
      div_mul_cancel₀ _ hd.ne'
    have hc0 : m ≤ crossing p q := by unfold score at hm; nlinarith
    have hc1 : crossing p q < v := by unfold score at hs; nlinarith
    exact hnocross p hp q hq (sub_ne_zero.mp hd.ne') ⟨hum.trans_le hc0, hc1⟩

/-- The mass on a chamber is the drop of the maximal score. The chosen
profile is evaluated at the midpoint, so no endpoint convention is assumed. -/
theorem chamber_identity (P : Finset (ℝ × ℝ)) (select : ℝ → ℝ × ℝ)
    (hselect : ∀ t, select t ∈ P) (hmax : ∀ t q, q ∈ P → score q t ≤ score (select t) t)
    {u v : ℝ} (huv : u < v)
    (hnocross : ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 → ¬ (u < crossing p q ∧ crossing p q < v)) :
    (v - u) * (select ((u + v) / 2)).2 =
      score (select u) u - score (select v) v := by
  have hp := maximizes_endpoints P (by linarith : u < (u + v) / 2)
    (by linarith : (u + v) / 2 < v) hnocross (hselect ((u + v) / 2))
      (hmax ((u + v) / 2))
  have hlu : score (select ((u + v) / 2)) u = score (select u) u :=
    le_antisymm (hmax u _ (hselect _)) (hp.1 _ (hselect _))
  have hlv : score (select ((u + v) / 2)) v = score (select v) v :=
    le_antisymm (hmax v _ (hselect _)) (hp.2 _ (hselect _))
  rw [← hlu, ← hlv]
  unfold score
  ring

/-- A finite coarea formula on any common crossing-free partition. -/
theorem coarea_on_partition (P : Finset (ℝ × ℝ)) (select : ℝ → ℝ × ℝ)
    (hselect : ∀ t, select t ∈ P) (hmax : ∀ t q, q ∈ P → score q t ≤ score (select t) t)
    (N : ℕ) (t : ℕ → ℝ) (hstep : ∀ i < N, t i < t (i + 1))
    (hnocross : ∀ i < N, ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 →
      ¬ (t i < crossing p q ∧ crossing p q < t (i + 1))) :
    ∑ i ∈ Finset.range N, (t (i + 1) - t i) * (select ((t i + t (i + 1)) / 2)).2 =
      score (select (t 0)) (t 0) - score (select (t N)) (t N) := by
  calc
    _ = ∑ i ∈ Finset.range N,
        (score (select (t i)) (t i) - score (select (t (i + 1))) (t (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact chamber_identity P select hselect hmax (hstep i (Finset.mem_range.mp hi))
        (hnocross i (Finset.mem_range.mp hi))
    _ = _ := by
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih (fun i hi => hstep i (by omega))
            (fun i hi => hnocross i (by omega))]
          ring

/-- Construct a finite partition by enumerating the actual crossing set.
The same construction applied to a union of profile sets gives a common
partition for both coarea formulas. -/
theorem exists_partition (P : Finset (ℝ × ℝ)) :
    ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧
      (∀ i < N, t i < t (i + 1)) ∧
      ∀ i < N, ∀ p ∈ P, ∀ q ∈ P, p.2 ≠ q.2 →
        ¬ (t i < crossing p q ∧ crossing p q < t (i + 1)) := by
  classical
  let B := breakpoints P
  have hc : 2 ≤ B.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact zero_mem_breakpoints P
      · exact one_mem_breakpoints P
    simpa using Finset.card_le_card hsub
  let N := B.card - 1
  let e : Fin B.card ↪o ℝ := B.orderEmbOfFin rfl
  let t : ℕ → ℝ := fun i => if hi : i < B.card then e ⟨i, hi⟩ else 0
  have hemem (i : Fin B.card) : e i ∈ breakpoints P := Finset.orderEmbOfFin_mem B rfl i
  have hrange : Set.range e = (B : Set ℝ) := Finset.range_orderEmbOfFin B rfl
  have hfirst : e ⟨0, by omega⟩ = 0 := by
    have hlo := (mem_breakpoints_bounds P (hemem ⟨0, by omega⟩)).1
    have hz : (0 : ℝ) ∈ Set.range e := by rw [hrange]; exact zero_mem_breakpoints P
    obtain ⟨j, hj⟩ := hz
    have hle := e.monotone (show (⟨0, by omega⟩ : Fin B.card) ≤ j by change 0 ≤ j.1; omega)
    rw [hj] at hle
    exact le_antisymm hle hlo
  have hlast : e ⟨N, by dsimp [N]; omega⟩ = 1 := by
    have hhi := (mem_breakpoints_bounds P (hemem ⟨N, by dsimp [N]; omega⟩)).2
    have ho : (1 : ℝ) ∈ Set.range e := by rw [hrange]; exact one_mem_breakpoints P
    obtain ⟨j, hj⟩ := ho
    have hjle : j ≤ (⟨N, by dsimp [N]; omega⟩ : Fin B.card) := by
      change j.1 ≤ N
      have hjlt := j.2
      dsimp [N]
      omega
    have hle := e.monotone hjle
    rw [hj] at hle
    exact le_antisymm hhi hle
  refine ⟨N, t, ?_, ?_, ?_, ?_⟩
  · simpa only [t, dite_eq_left (show 0 < B.card by omega)] using hfirst
  · simpa only [t, dite_eq_left (show N < B.card by dsimp [N]; omega)] using hlast
  · intro i hi
    have hi0 : i < B.card := by dsimp [N] at hi; omega
    have hi1 : i + 1 < B.card := by dsimp [N] at hi; omega
    simp only [t, dite_eq_left hi0, dite_eq_left hi1]
    exact e.strictMono (by change i < i + 1; omega)
  · intro i hi p hp q hq hpq hbetween
    have hi0 : i < B.card := by dsimp [N] at hi; omega
    have hi1 : i + 1 < B.card := by dsimp [N] at hi; omega
    simp only [t, dite_eq_left hi0, dite_eq_left hi1] at hbetween
    have hm : crossing p q ∈ B := crossing_mem_breakpoints P hp hq hpq
      ((mem_breakpoints_bounds P (hemem ⟨i, hi0⟩)).1.trans hbetween.1.le)
      (hbetween.2.le.trans (mem_breakpoints_bounds P (hemem ⟨i + 1, hi1⟩)).2)
    have hmrange : crossing p q ∈ Set.range e := by rw [hrange]; exact hm
    obtain ⟨j, hj⟩ := hmrange
    rw [← hj] at hbetween
    have hj0 := e.lt_iff_lt.mp hbetween.1
    have hj1 := e.lt_iff_lt.mp hbetween.2
    change i < j.1 at hj0
    change j.1 < i + 1 at hj1
    omega

theorem partition_bounds (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (htN : t N = 1)
    (hstep : ∀ i < N, t i < t (i + 1)) {i : ℕ} (hi : i ≤ N) : 0 ≤ t i ∧ t i ≤ 1 := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ N → t a ≤ t b := by
    intro a b hab hb
    induction b generalizing a with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      exact le_rfl
    | succ b ih =>
      by_cases ha : a = b + 1
      · subst a; exact le_rfl
      · exact (ih a (by omega) (by omega)).trans (hstep b (by omega)).le
  constructor
  · rw [← ht0]; exact hmono 0 i (Nat.zero_le i) hi
  · rw [← htN]; exact hmono i N hi le_rfl

end

end FiniteAffineCoarea
